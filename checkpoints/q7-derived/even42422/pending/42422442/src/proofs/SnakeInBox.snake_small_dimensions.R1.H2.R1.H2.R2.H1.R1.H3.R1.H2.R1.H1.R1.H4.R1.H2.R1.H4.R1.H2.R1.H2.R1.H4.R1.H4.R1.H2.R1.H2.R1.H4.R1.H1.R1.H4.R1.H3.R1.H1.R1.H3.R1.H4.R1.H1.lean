import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s34016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 855780147877691534) (lf 7896107275837910876200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 1062927584633421838) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1138699) (lf 13691543628) (lf 1138699) (lf 1138699)) (node (lf 12953510069) (lf 9371846805035894243374) (lf 12953510069) (lf 12953510069)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 1153030366324899862) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5972877321) (lf 918844280247222339) (lf 5972877321) (lf 5972877321)) (node (lf 17114325167) (lf 698134917183275016) (lf 17114325167) (lf 17114325167)) (node (lf 1941733) (lf 666607514862911496) (lf 1941733) (lf 1941733)) (node (lf 115457101795695841518534718) (lf 1044926379994775590) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786647049) (lf 112162266251316) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 1130512367651176462) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1153052355618258952) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 1098997064119550032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 91882494649641645491191848) (lf 8855220876281263800364) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804116066455) (lf 91269867634726) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 8707601874500905631764) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758734477) (lf 810740302842593320) (lf 13758734477) (lf 13758734477)) (node (lf 499755) (lf 9371765743541136310324) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 1044953871208480856) (lf 1843423) (lf 1843423)) (node (lf 66528440295513) (lf 1153055655092715542) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1351843) (lf 1117010366271782998) (lf 1351843) (lf 1351843)) (node (lf 13758963845) (lf 1130522262853320712) (lf 13758963845) (lf 13758963845)) (node (lf 16040927463) (lf 738665111048454152) (lf 16040927463) (lf 16040927463)) (node (lf 141304358904033) (lf 1153040263003439142) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 128104447385737) (lf 109964048269376) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 140754333843470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900154029) (lf 747674509326467084) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457325) (lf 8781713156148537688168) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764785700) (lf 7896107278036934131756) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564384969) (lf 108862053597232) (lf 14564384969) (lf 14564384969)) (node (lf 136905641320629) (lf 1098959680724140052) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171593) (lf 918828892922937388) (lf 1171593) (lf 1171593)) (node (lf 1400987) (lf 8265060179407863906358) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 1130538761970434152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16712114409) (lf 1062939679261065252) (lf 16712114409) (lf 16712114409))) (node (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512007) (lf 738675560435449868) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 972852292208689160) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 17180524592) (lf 3195139) (lf 3195139))) (node (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1130538756333289492) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 8707836057283482812428) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 136350381572163) (lf 11208351879) (lf 11208351879)) (node (lf 11437260579116744491030) (lf 9372026947921477763116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 138005219033136) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 747680006884605974) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 12147925139) (lf 918833290969448500) (lf 12147925139) (lf 12147925139)) (node (lf 16980123837) (lf 9298276015816687157320) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 1098968476817162276) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 1071941932861472780) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899561) (lf 1071931485487497224) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 1071965570347958342) (lf 3244301) (lf 3244301))) (node (node (lf 1062944631225090188) (lf 139654083887216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2007251) (lf 1130533258909286422) (lf 2007251) (lf 2007251)) (node (lf 140203773485231) (lf 8560027918612425900046) (lf 140203773485231) (lf 140203773485231)) (lf 3391821)))) (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 1071961176664227982) (lf 9371846801737359360040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1071946881670430756) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488242360368) (lf 1153040261392826382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 16711688375) (lf 9150548926545760272430) (lf 16711688375) (lf 16711688375)) (node (lf 1024093) (lf 138003205521488) (lf 1024093) (lf 1024093)) (node (lf 140204310323415) (lf 1071939182068891670) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153937533648904) (lf 1080973869248479299) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 1130485978969063432) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876133) (lf 8707529810309797806088) (lf 1876133) (lf 1876133)) (node (lf 9445881521099734106334) (lf 891803991053746214) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920688686960707141640) (lf 136351522422836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1679437) (lf 1130522263255973902) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 639588118269378572) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 1071984262045827152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1044926383417786406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 81369229557780) (lf 16577880243) (lf 16577880243))) (node (node (lf 148435076464646) (lf 918826693899681832) (lf 148435076464646) (lf 148435076464646)) (node (lf 11585104751533025017898) (lf 9298059832039456702516) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2089183) (lf 1071975468972752984) (lf 2089183) (lf 2089183)) (node (lf 1693419988264484952) (lf 747687703466000420) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 1679493) (lf 1130533257969762312) (lf 1679493) (lf 1679493)) (node (lf 16577847527) (lf 8781388844198808289288) (lf 16577847527) (lf 16577847527)) (node (lf 141304224751809) (lf 1153051258119880742) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154485291) (lf 131954281152576) (lf 3154485291) (lf 3154485291)) (node (lf 16040845511) (lf 1130494775867523092) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091597) (lf 1044912086343614476) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211569) (lf 9076870070726705397868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 12148170901) (lf 7896125292435443646508) (lf 12148170901) (lf 12148170901)) (node (lf 136903762043081) (lf 16844980272) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028069) (lf 8707908119275567382548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 1080958476085649452) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 9371909859828724056118) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1130534364192292972) (lf 876647) (lf 876647)) (node (lf 17249018073) (lf 140748494602276) (lf 17249018073) (lf 17249018073))) (node (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 85221546786828) (lf 14430036103) (lf 14430036103)) (node (lf 108807751488355205487820840) (lf 140746615554056) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326211) (lf 140751984590896) (lf 3326211) (lf 3326211))) (node (node (lf 90673421238059478307651620) (lf 139651667968076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513271053890756684) (lf 1130493676490096662) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 110621361578709332567834670) (lf 6051198666989325418510) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503480342) (lf 8855247898978539700270) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827027) (lf 138001997496390) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 1153012774138593302) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838659603) (lf 900819985864613942) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 8855446073854818779212) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 141304224719037) (lf 8707836070477622345764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6715398561535624495238) (lf 105564793733166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 1107970729880502284) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 8560262102494514708488) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260687) (lf 8560262136579375169606) (lf 3260687) (lf 3260687))) (node (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 14832836757) (lf 140747891458070) (lf 14832836757) (lf 14832836757)) (node (lf 16040911023) (lf 9076536752677232869390) (lf 16040911023) (lf 16040911023)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 35737416622121) (lf 9298122875837170237480) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881943) (lf 1107975678689460260) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419347177) (lf 1153052356020912142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5167489035) (lf 16644333688) (lf 5167489035) (lf 5167489035)) (node (lf 16711590057) (lf 9298167915131978907694) (lf 16711590057) (lf 16711590057)) (node (lf 1810637) (lf 138004547862608) (lf 1810637) (lf 1810637)) (node (lf 9372063017957968363702) (lf 8560262110191096102934) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 156134677839884) (lf 963882481382768716) (lf 156134677839884) (lf 156134677839884)) (node (lf 1581247) (lf 1130494775062216712) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 7305586267904576503816) (lf 7047274567) (lf 7047274567)) (node (lf 9408965512754617893054) (lf 972868784883367974) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766245) (lf 109963377180726) (lf 11342766245) (lf 11342766245)) (node (lf 12249052440094493458444) (lf 1130533258372415502) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722466349) (lf 6125057699778824273932) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260711) (lf 1099008059235991632) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 9371756731943835041836) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1071947981182058534) (lf 6510288983) (lf 6510288983)) (node (lf 68727597867123) (lf 891794095449096212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171595) (lf 1144006675268616232) (lf 1171595) (lf 1171595)) (node (lf 1548443) (lf 9298077846437966217268) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 140751984877656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300009) (lf 8781397866791225835556) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88255274378863047984037892) (lf 1144050653250650179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47833655336967) (lf 1130537656016338952) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 747672310303211528) (lf 16577781927) (lf 16577781927)) (node (lf 141303956250817) (lf 1062958370958917680) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15772000427) (lf 112163608428616) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528134) (lf 1130512368053829652) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (node (lf 12148056213) (lf 8855401020266358947884) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930377) (lf 138004279394352) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114357) (lf 738672805482364950) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 8855401031261475225664) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 8707755005684329529380) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 100067101294636) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 85221547048972) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 8707754990291166740488) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3514795) (lf 1071986461069115440) (lf 3514795) (lf 3514795))) (node (node (lf 95119232770189) (lf 138552827412566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 137998776008726) (lf 1761491) (lf 1761491)) (node (lf 132507192090799) (lf 675618012652552206) (lf 132507192090799) (lf 132507192090799)) (lf 3547567))) (node (node (node (lf 4899282953) (lf 12215148598) (lf 4899282953) (lf 4899282953)) (node (lf 12819292311) (lf 7896026214343152943150) (lf 12819292311) (lf 12819292311)) (node (lf 1728715) (lf 1130531063107223622) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 1044917583901753366) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145159) (lf 900825483422752832) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 9002641686692668473352) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345000124) (lf 8781695104366632828964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322024707295297670) (lf 123156980039726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 8707908112678497615880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424537) (lf 9003056051943247773766) (lf 3424537) (lf 3424537))) (node (node (lf 61026049810471) (lf 8855211866882985787432) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007261) (lf 90170355744804) (lf 2007261) (lf 2007261)) (node (lf 62129856946281) (lf 1153012773601722382) (lf 62129856946281) (lf 62129856946281)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 62125695672361) (lf 9150666016837537234984) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 91269867372582) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663541484) (lf 738671705970737172) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11610988683) (lf 17046986878) (lf 11610988683) (lf 11610988683)) (node (lf 136351657132200) (lf 9298276001523035996206) (lf 136351657132200) (lf 136351657132200)) (node (lf 6510338135) (lf 138005084799056) (lf 6510338135) (lf 6510338135)) (node (lf 9372058511608756486326) (lf 8781713111068560949270) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1835200) (lf 1117004868713644108) (lf 1835200) (lf 1835200)) (node (lf 581699) (lf 1130512367248523272) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 8707538817509052563464) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002305) (lf 1107976775717748774) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15637749927) (lf 131953610063926) (lf 15637749927) (lf 15637749927)) (node (lf 13758980237) (lf 1130537656418992142) (lf 13758980237) (lf 13758980237)) (node (lf 132507057873101) (lf 7969732107153134878732) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457321) (lf 140753998102608) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 7896071249239915102252) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1107976778201088038) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316468) (lf 972858889278717972) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 819749694678155308) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 7896071254737473241142) (lf 2056383) (lf 2056383)) (node (lf 17248821471) (lf 1071984265065775208) (lf 17248821471) (lf 17248821471)) (node (lf 16712130777) (lf 891802890870849572) (lf 16712130777) (lf 16712130777))) (node (node (lf 95119098552453) (lf 100066832859176) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 8781397851398063046664) (lf 62129454227529) (lf 62129454227529)) (node (lf 9482770506747171569856) (lf 127550328799280) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 130856783495310) (lf 1062934734143586324) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167084) (lf 1062926485121794060) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 138004682096688) (lf 1007709) (lf 1007709)) (node (lf 16443547829) (lf 8560027923010472411158) (lf 16443547829) (lf 16443547829))) (node (node (lf 3556941843) (lf 1116988376039227438) (lf 3556941843) (lf 3556941843)) (node (lf 499757) (lf 9150548940839411433544) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 972867685371740196) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120682653817520134) (lf 117659287601196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 1044920335097200652) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1153030365385375752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227913) (lf 140753998102576) (lf 3227913) (lf 3227913))) (node (node (lf 130304812884133) (lf 138553498501216) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 82471627128854) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 738668407435853838) (lf 17114734831) (lf 17114734831)) (lf 3260743))) (node (node (node (lf 11342520453) (lf 13422362659) (lf 11342520453) (lf 11342520453)) (node (lf 16577388695) (lf 7896107279136445759534) (lf 16577388695) (lf 16577388695)) (node (lf 1663131) (lf 1130534361642156102) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 891795194960723990) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 963870385950048390) (lf 1080969474624847936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 9150666047623862812768) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 7969633025762309292040) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 9076870031144286797860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 139649654702126) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 1130494775464869902) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8781713103371979554824) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 1153056757825585222) (lf 3440925) (lf 3440925))) (node (node (lf 96218744414351) (lf 8264952085320225423400) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 90170356006948) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 891790796914212878) (lf 62129856913457) (lf 62129856913457)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1071961176664260774) (lf 8855337967672552390696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 1130531060825522212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 1098956382189256718) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 13690830915) (lf 1006739467) (lf 1006739467)) (node (lf 12282405033) (lf 8265060175009817395246) (lf 12282405033) (lf 12282405033)) (node (lf 794717) (lf 140750777180230) (lf 794717) (lf 794717)) (node (lf 136905775308983) (lf 972859988790345750) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5972860937) (lf 963880282359513160) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 141304358953199) (lf 1062940778772693030) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727649128485) (lf 117659824472116) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925323) (lf 85221681266702) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 1153055654153191432) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 1108004263508508752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126824) (lf 9150368781461153497132) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798002144061571270) (lf 137999850012710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 9076536755975767752724) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 819747502097350696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516147) (lf 7379562419573154644020) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 1130531064315183192) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077785) (lf 1153056754604359702) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 1876169) (lf 1044920334828765192) (lf 1876169) (lf 1876169)) (node (lf 16577798375) (lf 7969732104954111623176) (lf 16577798375) (lf 16577798375)) (node (lf 141304358904001) (lf 8707908129171172032550) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637749897) (lf 112163071557696) (lf 15637749897) (lf 15637749897)) (node (lf 16040681671) (lf 698140415546802196) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091621) (lf 891789696731316236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 9003074085033454960744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950764785684) (lf 8855337969871575646252) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711885015) (lf 138001997414448) (lf 16711885015) (lf 16711885015)) (node (lf 16980549875) (lf 140747421122580) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155209) (lf 963864889196724268) (lf 1155209) (lf 1155209)) (node (lf 2056363) (lf 8265105215404137693238) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 140753058881640) (lf 843877) (lf 843877)) (node (lf 16712114393) (lf 1071946878650023972) (lf 16712114393) (lf 16712114393))) (node (node (lf 8412526040113757855906) (lf 123156577386536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 1130493675819008012) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 1044909887320358920) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 1044953867785797680) (lf 3219847) (lf 3219847))) (node (node (lf 59926672416805) (lf 131955086458956) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 140747891441684) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1153040261258608652) (lf 1957999) (lf 1957999)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578662) (lf 9372062976718496792620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 17181138992) (lf 1810635) (lf 1810635)) (node (lf 69827109511271) (lf 7969741119849947774998) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12147925125) (lf 918833285130903604) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 9372062992111659581512) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 140753864188020) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 1107975676206120996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875314855) (lf 139649520484396) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593321030) (lf 1130534357749841932) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108474212521) (lf 1098953083654373384) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 1098987168514834502) (lf 3162383) (lf 3162383))) (node (node (lf 1062952877763674252) (lf 138555109113976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728661) (lf 1071941933532561430) (lf 1728661) (lf 1728661)) (node (lf 16040943791) (lf 8707601871202370748430) (lf 16040943791) (lf 16040943791)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 8265105207707556298792) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415315) (lf 1130534359360454692) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 8707908115977032499214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711606441) (lf 9298122879135705120814) (lf 16711606441) (lf 16711606441)) (node (lf 1843421) (lf 127553751547984) (lf 1843421) (lf 1843421)) (node (lf 140204310323383) (lf 1098960780235767830) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153937533632520) (lf 1117002669690388552) (lf 153937533632520) (lf 153937533632520)) (node (lf 1441187619047702576) (lf 738675560167014408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 6051207670890045292552) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106302) (lf 7969885243834116915238) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940892388331929636) (lf 138550545711156) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551710733) (lf 1044920335231418382) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930667) (lf 666609716033650700) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 1099005860212703312) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 7896017206044386557996) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 1130531060959739942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 972858889278455828) (lf 16309182643) (lf 16309182643))) (node (node (lf 1215997189164187654) (lf 1008898686447255592) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564861) (lf 9371846808334429126708) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130534362850115672) (lf 1843297) (lf 1843297)) (node (lf 141303956300021) (lf 7969741127546529169444) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 29140078370853) (lf 1135039058432458864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1876101) (lf 1071941932593037320) (lf 1876101) (lf 1876101)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047)) (node (lf 141304224686305) (lf 1153052357631524902) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 7181033515) (lf 136352327729216) (lf 7181033515) (lf 7181033515)) (node (lf 14966907023) (lf 85222083657748) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091565) (lf 1062926485121531916) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 12685058213) (lf 8265060173910305767468) (lf 12685058213) (lf 12685058213)) (node (lf 15101272265) (lf 118757658394672) (lf 15101272265) (lf 15101272265)) (node (lf 16980582645) (lf 1153049057888632852) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 1116987276527599660) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1099008061853302892) (lf 843843) (lf 843843)) (node (lf 16712016089) (lf 891802891542118436) (lf 16712016089) (lf 16712016089))) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 137998104920076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807456308923179341512744) (lf 891787498379329544) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3416479) (lf 1062977062656868400) (lf 3416479) (lf 3416479))) (node (node (lf 90673421184014633310388236) (lf 123159664394326) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1513271053890756680) (lf 747682760361295894) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 666610815545278478) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388647) (lf 9150395804158429397038) (lf 12282388647) (lf 12282388647)) (node (lf 1827019) (lf 972886381565771846) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 891795194289455126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 918834384642531382) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 9298167931624653324364) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 6051162634893771505672) (lf 7315726437) (lf 7315726437)) (node (lf 141304224653501) (lf 8781623046772594769956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486322024707362447522) (lf 109962840309806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512009) (lf 1130538755796418572) (lf 13490512009) (lf 13490512009)) (node (lf 136904835670185) (lf 8707836055084459556872) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293455) (lf 8707836089169320017990) (lf 3293455) (lf 3293455))) (node (node (lf 26941189316623) (lf 7379472340983537303592) (lf 26941189316623) (lf 26941189316623)) (node (lf 2007257) (lf 140754333909014) (lf 2007257) (lf 2007257)) (node (lf 17114718383) (lf 1153011674090078222) (lf 17114718383) (lf 17114718383)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 62125695688745) (lf 9371909852132142661672) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 1130538757407031332) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731837160) (lf 675621311187435540) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42334217674763) (lf 16643981379) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711688361) (lf 9371954891426951331886) (lf 16711688361) (lf 16711688361)) (node (lf 2072797) (lf 130852286480464) (lf 2072797) (lf 2072797)) (node (lf 9372063017957968232630) (lf 8707836062781040951318) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 156136825651220) (lf 1008918477656555596) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581245) (lf 85221278351368) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 675614716265152520) (lf 7047274535) (lf 7047274535)) (node (lf 141304359002361) (lf 1044926379995037734) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 92919941079177) (lf 112162400469046) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1071941932995690510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 738667307924226060) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309863) (lf 1108015258624950352) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3309943) (lf 1122437) (lf 1122437)) (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 5973401673) (lf 1130534359494672422) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 8560181044298291658772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222791) (lf 783720904101576748) (lf 11745222791) (lf 11745222791)) (node (lf 2056381) (lf 9371909858729212428340) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 140754334449752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249018103) (lf 9002758795676143108132) (lf 17249018103) (lf 17249018103))) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 1130538755527983112) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959)) (node (lf 141303419248833) (lf 1107994367903711280) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 85222083919892) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307497500845) (lf 1153030365653811212) (lf 130307497500845) (lf 130307497500845)) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 16443154597) (lf 9150548925446248644652) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867454570696) (lf 129752774836272) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549861) (lf 7305649325995941199894) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 900815593925050414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 9150548936441364922432) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 140753327317100) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 9002902910864219226148) (lf 1040507) (lf 1040507))) (node (node (lf 88858040197222780681601030) (lf 105564659515436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 137998105182220) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803303) (lf 8781541966586139164680) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 1108015258624950320) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125925) (lf 139652339056726) (lf 130303739125925) (lf 130303739125925)) (node (lf 1990867) (lf 891797948437413910) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 675618014800035854) (lf 140203907735783) (lf 140203907735783)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 12214362166) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16577454263) (lf 9150404811357684154414) (lf 16577454263) (lf 16577454263)) (node (lf 2056403) (lf 1062958374113345606) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1062931982679670806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100065692762246) (lf 918839888039215168) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 9298276023513268551766) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 1152998479547695112) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513899808129212) (lf 9076843009546522525732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384489) (lf 131953073193006) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 738675560569667598) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 9003056017858387312648) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490073) (lf 1153049061244076102) (lf 3490073) (lf 3490073))) (node (node (lf 61026049777679) (lf 6715398561528040243240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810581) (lf 137999715532836) (lf 1810581) (lf 1810581)) (node (lf 62129856946257) (lf 78070694674446) (lf 62129856946257) (lf 62129856946257)) (lf 3277145)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 6641611587432091074604) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116164759) (lf 137999849750566) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663541480) (lf 7305649324896429572116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13758472331) (lf 17046683715) (lf 13758472331) (lf 13758472331)) (node (lf 136352328237224) (lf 9372062977818008420398) (lf 136352328237224) (lf 136352328237224)) (node (lf 8523620447) (lf 138005219033168) (lf 8523620447) (lf 8523620447)) (node (lf 2039929) (lf 9076861016248450646038) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 1135019267223158860) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 85221278613512) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1153003977105915912) (lf 7986798663) (lf 7986798663)) (node (lf 141304358969585) (lf 140748629082150) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 128104447402121) (lf 136351656640566) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 1107970730014720014) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873069) (lf 8560027917512914272268) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506473) (lf 8707908156658962727000) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 8265006130714777223212) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 1130538757541249062) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798452) (lf 1044916484390387732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 864785697394393132) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 8855337975369133785142) (lf 1466539) (lf 1466539)) (node (lf 15101305049) (lf 1130534363923857512) (lf 15101305049) (lf 15101305049)) (node (lf 141303956283625) (lf 90165322580004) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905424130181) (lf 105564391079976) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504384708614) (lf 698139315498287116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738633) (lf 1153012773199069192) (lf 66527500738633) (lf 66527500738633)) (node (lf 9482770504547611443392) (lf 129749620490288) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 26941055131685) (lf 138551887888456) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770662473870) (lf 1130533258775068692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8855504637150434525356) (lf 1098955282677628940) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 9298167914032467279916) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 134150821412912) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 8707601875600417259542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3556941843) (lf 1135002774548742190) (lf 3556941843) (lf 3556941843)) (node (lf 8389107757) (lf 9150666034429723279432) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1108016360619688046) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 1044925280483409956) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 1130531059214909452) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608430249) (lf 972852292208951304) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293449) (lf 972886377069412422) (lf 3293449) (lf 3293449))) (node (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 1044920335768289302) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 7305649321597894688782) (lf 140203907735727) (lf 140203907735727)) (lf 3293511))) (node (node (node (lf 13490004101) (lf 13423108168) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418967) (lf 8855337970971087274030) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 1098987171132375110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672231) (lf 7969885235038023893014) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959222406) (lf 1116998271643877440) (lf 117659959222406) (lf 117659959222406)) (node (lf 17114341567) (lf 9298240000213807661152) (lf 17114341567) (lf 17114341567)) (node (lf 1908965) (lf 8707502788712033533960) (lf 1908965) (lf 1908965)) (node (lf 14093884496544902529086) (lf 891803990382477350) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 26940786663433) (lf 100067638165556) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 85221681004558) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 9076861008551869251592) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 1044953867785797712) (lf 3473693) (lf 3473693))) (node (node (lf 131403384971431) (lf 7896026211044618059816) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 137999715794980) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856716849) (lf 1153030365788028942) (lf 62129856716849) (lf 62129856716849)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 286725) (lf 286725)) (node (lf 1071952929991475342) (lf 9150485872852442087464) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 1062939682415673380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992464) (lf 140747018469390) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (node (lf 16711606453) (lf 8265105211006091182126) (lf 16711606453) (lf 16711606453)) (node (lf 8389369933) (lf 140754334302278) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 1044917583902015510) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 153933104447496) (lf 1008916278633300040) (lf 153933104447496) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 698136016694919176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007269) (lf 666607517010395144) (lf 2007269) (lf 2007269)) (node (lf 141304358953151) (lf 1098969576328527910) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112224777) (lf 123157382692916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 137998239399950) (lf 1663115) (lf 1663115)) (node (lf 15772246187) (lf 1153056753664835592) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 140751984590928) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678120) (lf 9297942734051098345516) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8191327264458147414166) (lf 972868789379727398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 747678905225494548) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 900812295390167080) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 7527172400960118521908) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 1062968269717995608) (lf 1827031) (lf 1827031)) (node (lf 1693419988264583272) (lf 747687701318516772) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 1646725) (lf 1130531058946473992) (lf 1646725) (lf 1646725)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751857) (lf 1153049059096592422) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1044928033423917192) (lf 117660629778496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13624729743) (lf 738675560972320788) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 76971183046668) (lf 132507057823949) (lf 132507057823949)) (node (lf 3457327) (lf 9076861061328427384936) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 9298059827641410191404) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 123709622509769) (lf 10402529328) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 8560262109091584475156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9530605704) (lf 1008900885470511148) (lf 9530605704) (lf 9530605704)) (node (lf 2056347) (lf 9150548930943806783542) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 140754334580840) (lf 876645) (lf 876645)) (node (lf 141303956185305) (lf 1098968476816900132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8412490009117514285188) (lf 131952670539816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 747682759690207244) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500509225) (lf 1062924286098276360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227907) (lf 1062968266563715120) (lf 3227907) (lf 3227907))) (node (node (lf 59926672416781) (lf 136353133035596) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791060552) (lf 140754333892628) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826572574767) (lf 1153049057351761932) (lf 69826572574767) (lf 69826572574767)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503578646) (lf 7379508373079091216430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 17181925424) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 8707610882799672016918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 98966046916740) (lf 963869287243235380) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 140754334679156) (lf 1990819) (lf 1990819)) (node (lf 114852565098911132447113276) (lf 140748494864420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593320968) (lf 1098963530625744908) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136905372803273) (lf 1107960283043332104) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211535) (lf 1107994367903793222) (lf 3211535) (lf 3211535))) (node (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1810649) (lf 1130534358420930582) (lf 1810649) (lf 1810649)) (node (lf 17114718439) (lf 8781388847497343172622) (lf 17114718439) (lf 17114718439)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 8855401018067335692328) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748119) (lf 1098968479434702884) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363565) (lf 1153049057485979662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (node (lf 12953493673) (lf 9371909855430677545006) (lf 12953493673) (lf 12953493673)) (node (lf 15101305037) (lf 138004279394384) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 1107967979624726550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1135017065582231619) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 1130493675550572552) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449944167) (lf 6124994647185017716744) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099733975230) (lf 9002902911963730853926) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920940888539839889416) (lf 139650057355316) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162573) (lf 1130531059349127182) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 6051207673089068548108) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211559) (lf 140753058463824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1062940781927301158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 1098959680723877908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 148437156880390) (lf 1116985077504344104) (lf 148437156880390) (lf 148437156880390)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1130537661385048152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554793) (lf 8560036937906308562980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88253503491431971867082756) (lf 1135043456478969976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358017413252) (lf 1130534357481406472) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015)) (node (lf 141304224686273) (lf 108857020432432) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11745468587) (lf 138551351017536) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 137998641790996) (lf 16040648847) (lf 16040648847)) (node (lf 132507057627309) (lf 891789697402585100) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375413) (lf 1153056760375722092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 12685058197) (lf 8855355984270085161004) (lf 12685058197) (lf 12685058197)) (node (lf 16711950553) (lf 138003205521456) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 9076861015148939018260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 8855337980866691924032) (lf 4362575917) (lf 4362575917)) (node (lf 843811) (lf 1130537662727225452) (lf 843811) (lf 843811)) (node (lf 9445854497302812360920) (lf 7969885242734605287460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 891797947766325260) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 7969885227341442498568) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3449251) (lf 1071984262045827120) (lf 3449251) (lf 3449251))) (node (node (lf 90673421238059478307651596) (lf 131955757547606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716473473078755400) (lf 1130494776001740822) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 6051207674188580175886) (lf 140203907735787) (lf 140203907735787)) (lf 3506497))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 16577388723) (lf 9297969756748374245422) (lf 16577388723) (lf 16577388723)) (node (lf 2056415) (lf 1130522267014070342) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 82468741185558) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832446984211) (lf 1116992774085738550) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 9372062994310682837068) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 630578719991365640) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345131228) (lf 9076770951952484466724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486285992611741450374) (lf 112161863598126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 140754333827084) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 8781623031379431981064) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326223) (lf 8781623065464292442182) (lf 3326223) (lf 3326223))) (node (node (lf 61026184060967) (lf 7527046293573482151976) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777813) (lf 747687708499165220) (lf 1777813) (lf 1777813)) (node (lf 9372026984762366017710) (lf 747675608838094862) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 9150593959243499175976) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 140748495478820) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837160) (lf 675621313334919188) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5167751181) (lf 16912769148) (lf 5167751181) (lf 5167751181)) (node (lf 105565331554472) (lf 9150666020136072118318) (lf 105565331554472) (lf 105565331554472)) (node (lf 16980353229) (lf 138004682096720) (lf 16980353229) (lf 16980353229)) (node (lf 9150697582724241866934) (lf 1153040261929697302) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 156136825651212) (lf 1080976071694614604) (lf 156136825651212) (lf 156136825651212)) (node (lf 17248559293) (lf 137997836484616) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 7969669054559328321544) (lf 7986864231) (lf 7986864231)) (node (lf 141304359002353) (lf 1062940778772955174) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128104447402149) (lf 117659958689846) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153036) (lf 1130534357884059662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 7305649320498383061004) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 140753326932048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 8120901719) (lf 1098969578946330662) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867109) (lf 8707754996888236507156) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171591) (lf 810742501865848876) (lf 1171591) (lf 1171591)) (node (lf 1564843) (lf 9150593965840568942644) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 1062977065811017832) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456473) (lf 9076545771971115532324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414894044026257412) (lf 95668786282536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 140747891343368) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171700960) (lf 140750776483888) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15772016811) (lf 123158724870216) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 1044920335634071572) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 972854491232206860) (lf 139104127393965) (lf 139104127393965)) (lf 3506485))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 16443154581) (lf 9298122878036193493036) (lf 16443154581) (lf 16443154581)) (node (lf 778333) (lf 138004547862576) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 738672807629848598) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 499765) (lf 9150666030031676768320) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 140754334613612) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 9076689887159191650340) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952419553314) (lf 109962706092076) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 972862741059141644) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 9002902895471056437256) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 140753326932016) (lf 3178761) (lf 3178761))) (node (node (lf 130303739125901) (lf 131956428636256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 1130512368188047382) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 8781325797102559870990) (lf 16175194343) (lf 16175194343)) (lf 3211591))) (node (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (node (lf 12282290327) (lf 9371765740242601426990) (lf 12282290327) (lf 12282290327)) (node (lf 1728667) (lf 1130533262130511942) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 1071939182068629526) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117657878806662) (lf 963875884313002048) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341871) (lf 9372062999808240975958) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 7305550239107557474312) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 1153049058962374692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663461) (lf 136351119769646) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 1130493675953225742) (lf 14564270217) (lf 14564270217)) (node (lf 9150666052579047833768) (lf 9076842994153359736840) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375389) (lf 9076861042636729712710) (lf 3375389) (lf 3375389))) (node (node (lf 91277957943850287122169894) (lf 7379481348182792060968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2007189) (lf 891802896575283236) (lf 2007189) (lf 2007189)) (node (lf 62129856946225) (lf 972855590743572494) (lf 62129856946225) (lf 62129856946225)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 7895990184446622285868) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663525096) (lf 738671708118220820) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11610988677) (lf 774711505823563816) (lf 11610988677) (lf 11610988677)) (node (lf 136352328220840) (lf 7896026217641687826484) (lf 136352328220840) (lf 136352328220840)) (node (lf 8523604055) (lf 17181139024) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 1153051257046138902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 1144026466477916236) (lf 303139) (lf 303139)) (node (lf 680003) (lf 137997836746760) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 738665108900970504) (lf 7986798631) (lf 7986798631)) (node (lf 141304358969569) (lf 8707836071577133973542) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342749833) (lf 138550679928886) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 1130538755930636302) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639757) (lf 8781388846397831544844) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391789) (lf 1153049062452035672) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 64324987297813) (lf 8855301941074556616748) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987498056) (lf 140748629696550) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104933028083) (lf 1062930883168305172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722761) (lf 900814494413422636) (lf 9597722761) (lf 9597722761)) (node (lf 1466523) (lf 9150485880549023481910) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 1099005862830047336) (lf 17248821469) (lf 17248821469)) (node (lf 17249018101) (lf 972867685371478052) (lf 17249018101) (lf 17249018101))) (node (node (lf 99517413499013) (lf 109962437656616) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 1130484879725854732) (lf 14430052551) (lf 14430052551)) (node (lf 57731139051561) (lf 891787497708060680) (lf 57731139051561) (lf 57731139051561)) (node (lf 9482761497348356702400) (lf 130849266335792) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 24741897609229) (lf 139651399532616) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1071941933398343700) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 140746884251660) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 65425170161703) (lf 9371954890327439704108) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844770111562) (lf 138005084799024) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023543) (lf 8781388851895389683734) (lf 2023543) (lf 2023543))) (node (node (lf 172037) (lf 864790095440904244) (lf 172037) (lf 172037)) (node (lf 1024061) (lf 9298239987019668127816) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 1130538762373087342) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 1062939679261327396) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 131952938975276) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 1062934733606715404) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803301) (lf 1044909887320621064) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 1044943972181082182) (lf 3326217) (lf 3326217))) (node (node (lf 846771849111306380) (lf 136355548954736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777875) (lf 1130531059885998102) (lf 1777875) (lf 1777875)) (node (lf 16175194287) (lf 738668409583337486) (lf 16175194287) (lf 16175194287)) (lf 3342663))) (node (node (node (lf 13490266249) (lf 13422362691) (lf 13490266249) (lf 13490266249)) (node (lf 135801968320663) (lf 9150485876150976970798) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (node (lf 140204444672215) (lf 8560181045397803286550) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1543675913) (lf 1135012670153392192) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 9298276029010826690656) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 1152999579059339272) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 91264834207782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128487) (lf 105565196386356) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679563) (lf 137998239137806) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 1153051256106614792) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 1062968266563715152) (lf 3490077) (lf 3490077))) (node (node (lf 131404458746023) (lf 8264961092519480180776) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 972867689868099620) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 972855590743834638) (lf 62129722695761) (lf 62129722695761)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 1071961176664260750) (lf 9298059825442386935848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 1130533259848810532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992432) (lf 8781623034677966864398) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (node (lf 12953510057) (lf 8855401021365870575662) (lf 12953510057) (lf 12953510057)) (node (lf 761933) (lf 118757658394704) (lf 761933) (lf 761933)) (node (lf 140204310421687) (lf 1062931982679932950) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 153937533648916) (lf 1080973872671359048) (lf 153937533648916) (lf 153937533648916)) (node (lf 1441187619047702576) (lf 1130481580922486792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 8559955857719852957704) (lf 16443547813) (lf 16443547813)) (node (lf 141304358887647) (lf 140748628820006) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 57727649128457) (lf 131953475846196) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 972862741193359374) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 6051171644292049518604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 1062977062656868432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333661736) (lf 7379508371979579588652) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002144061571222) (lf 1130522264866586662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 747678907372978196) (lf 16577880275) (lf 16577880275))) (node (node (lf 1215997189164187654) (lf 900812289283219496) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 417835) (lf 8855337974269622157364) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 1130533263338471512) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583256) (lf 7305658340891777351716) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 1876173) (lf 1062934733338279944) (lf 1876173) (lf 1876173)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751841) (lf 9076861025044543668262) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 16040681615) (lf 747682760227078164) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 972854491231944716) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178801) (lf 1153051262549065832) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 12148170917) (lf 9371846803936382615596) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930391) (lf 8255045680) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443662517) (lf 8707836061681529323540) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 1080958479508570156) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 9298122883533751631926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 1071986464089030764) (lf 942181) (lf 942181)) (node (lf 17249018089) (lf 1107975676205858852) (lf 17249018089) (lf 17249018089))) (node (node (lf 8412526037914533249156) (lf 136350717116456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 1130494775330652172) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487820872) (lf 1098953083654111240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 1071975465952673840) (lf 3293443) (lf 3293443))) (node (node (lf 59926403915789) (lf 138552156323916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052884082760) (lf 738675561106538518) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438324271) (lf 9076861010750892507148) (lf 69826438324271) (lf 69826438324271)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 13355901063) (lf 13355901063)) (node (lf 11437512780695877238806) (lf 8264952088618760306734) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810587) (lf 108862053679174) (lf 1810587) (lf 1810587)) (node (lf 69827109511223) (lf 8781397859094644441110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237015) (lf 1135006070465912884) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9150548943038434689100) (lf 16980091053) (lf 16980091053)) (node (lf 1089999768121016482) (lf 140754334695542) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 141304224719085) (lf 8560262117887677497380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 1130537656284774412) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 140746615816200) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244303) (lf 140750776565830) (lf 3244303) (lf 3244303))) (node (node (lf 1062952877763625100) (lf 139654889193596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482329) (lf 1130538756467507222) (lf 16443482329) (lf 16443482329)) (node (lf 140203773452463) (lf 9002749776382260445198) (lf 140203773452463) (lf 140203773452463)) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 9150548923247225389096) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 1130537657895387172) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 9076861011850404134926) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3020005387) (lf 16107044931) (lf 3020005387) (lf 3020005387)) (node (lf 16711688373) (lf 9150593962542034059310) (lf 16711688373) (lf 16711688373)) (node (lf 16980386013) (lf 129752774836304) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363734) (lf 140747555340310) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 1144024267454660680) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 747682759421771784) (lf 175926223011888) (lf 175926223011888)) (node (lf 7986815079) (lf 675614714117668872) (lf 7986815079) (lf 7986815079)) (node (lf 9445881521099197104318) (lf 1153030367398641702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10920940892388331913224) (lf 105565330604086) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124504285802504266) (lf 1062934733740933134) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 675616915288408076) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227943) (lf 1071986461069115472) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 9297969755648862617644) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1130533259983028262) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 140747420860436) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1134999476013858856) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 8855355988668131672116) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 1130538760896692312) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16712130805) (lf 8707610890496253411364) (lf 16712130805) (lf 16712130805))) (node (node (lf 88255274414894044227608610) (lf 1144050655733727352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1098963530357309448) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (node (lf 141303956250849) (lf 972886377069330480) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11611234443) (lf 139650862661696) (lf 11611234443) (lf 11611234443)) (node (lf 16040845455) (lf 891797948303196180) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590605) (lf 7969885229540465754124) (lf 139104127590605) (lf 139104127590605)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 16443220149) (lf 9150503889449974857772) (lf 16443220149) (lf 16443220149)) (node (lf 16711885001) (lf 127553751547952) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 6125057705276382412822) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 9371846814931498893376) (lf 532541) (lf 532541)) (node (lf 876579) (lf 1108015261108060268) (lf 876579) (lf 876579)) (node (lf 2056315) (lf 8560181053094384680996) (lf 2056315) (lf 2056315))) (node (node (lf 30239724199943) (lf 98967589650476) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852103) (lf 1130512367516958732) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487591464) (lf 8560181037701221892104) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3482023) (lf 140753058463792) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307602444) (lf 136353804124246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 85222217875478) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 6124994650483552600078) (lf 16175194347) (lf 16175194347)) (lf 3522881))) (node (node (node (lf 4899020807) (lf 12080144436) (lf 4899020807) (lf 4899020807)) (node (lf 12819292327) (lf 7379517380278345973806) (lf 12819292327) (lf 12819292327)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 972859988790083606) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145171) (lf 1135007169977540662) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523358271) (lf 9150666042126304673878) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 7969624018563054534664) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 8707908128071660404772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125705) (lf 698140415144149006) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 1153040260990173192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408153) (lf 1153040265150922822) (lf 3408153) (lf 3408153))) (node (node (lf 61026184060943) (lf 7895981175048344272936) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443449493) (lf 1130494776941264932) (lf 16443449493) (lf 16443449493)) (node (lf 1974385) (lf 7969741115451901263886) (lf 1974385) (lf 1974385)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 9371954888128416448552) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415255) (lf 140754334023716) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 6125057704176870785044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887797121270128132100) (lf 16912449603) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136352328237236) (lf 9372026949020989390894) (lf 136352328237236) (lf 136352328237236)) (node (lf 1826911) (lf 134150821412944) (lf 1826911) (lf 1826911)) (node (lf 9372063017957162926262) (lf 1153049058022850582) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843393) (lf 1080976068271767619) (lf 1843393) (lf 1843393)) (node (lf 2105537) (lf 891797947497889800) (lf 2105537) (lf 2105537)) (node (lf 7449927751) (lf 8559964864919107715080) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002337) (lf 1098969576328790054) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11342766217) (lf 123157516910646) (lf 11342766217) (lf 11342766217)) (node (lf 15906480331) (lf 1098963530759962638) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 738667310071709708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424553) (lf 140753461166160) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 9150404810258172526636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 1130537658029604902) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 1153030366190682132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1433743) (lf 819749701120606252) (lf 1433743) (lf 1433743)) (node (lf 1564827) (lf 9298239976024551850036) (lf 1564827) (lf 1564827)) (node (lf 15101321433) (lf 1130533264412213352) (lf 15101321433) (lf 15101321433)) (node (lf 16712130793) (lf 1153012775078117412) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 140754333794312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 8707610875103090622472) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700928) (lf 118753162035248) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8633859947400709554314) (lf 131954818023496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 1130531059751780372) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167116) (lf 1044912086343876620) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 130852286480432) (lf 761939) (lf 761939)) (node (lf 16980549813) (lf 7969732112650693017622) (lf 16980549813) (lf 16980549813))) (node (node (lf 172051) (lf 1008901984982138926) (lf 172051) (lf 172051)) (node (lf 8389107765) (lf 9298077857433082495048) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1099009161364930670) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 1153030367264423972) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 1130522263121756172) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 9076689871766028861448) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211529) (lf 140753461166128) (lf 3211529) (lf 3211529))) (node (node (lf 103915460010125) (lf 136354475212896) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309215443) (lf 85222218137622) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 6125057700878335901710) (lf 132507192058031) (lf 132507192058031)) (lf 3227975))) (node (node (node (lf 13490004103) (lf 12885450816) (lf 13490004103) (lf 13490004103)) (node (lf 16577388711) (lf 8855301942174068244526) (lf 16577388711) (lf 16577388711)) (node (lf 2056395) (lf 1071965573368102982) (lf 2056395) (lf 2056395)) (node (lf 140204444672243) (lf 140747555078166) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117659959222418) (lf 1008911880586788928) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575607) (lf 9372081014206750490710) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 639585919246123016) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 9076861023945032040484) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 138550143057966) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 747682759824424974) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052578913616040) (lf 1153049057083326472) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391773) (lf 1153051260267364422) (lf 3391773) (lf 3391773))) (node (node (lf 91277957943850287122169870) (lf 8855220874082240544808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269854691476) (lf 1130512369127571492) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856913489) (lf 140747018207246) (lf 62129856913489) (lf 62129856913489)) (lf 3391835)))) (node (node (node (node (lf 729663413244969092) (lf 3162479) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11215908654132681343016) (lf 8264925065921484406828) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804653068439) (lf 1130512369261789222) (lf 135804653068439) (lf 135804653068439)) (node (lf 1990771) (lf 8560027921910960783380) (lf 1990771) (lf 1990771))) (node (node (lf 13758472325) (lf 783718705078321192) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 8264961099116549947444) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 17181925456) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393817) (lf 1153052356557783062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 319523) (lf 1080981565829988419) (lf 319523) (lf 319523)) (node (lf 1679561) (lf 972862740790706184) (lf 1679561) (lf 1679561)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969537) (lf 8781623047872106397734) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15637749925) (lf 139650191573046) (lf 15637749925) (lf 15637749925)) (node (lf 15906480269) (lf 140747891392526) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639725) (lf 9076536751577721241612) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440941) (lf 9076861052532334362712) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 11363464594523139899412) (lf 7527172396562072010796) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15101272279) (lf 140754334040102) (lf 15101272279) (lf 15101272279)) (node (lf 16712114419) (lf 1071938082557263892) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171597) (lf 900814488306475052) (lf 1171597) (lf 1171597)) (node (lf 2056371) (lf 9371846809433940754486) (lf 2056371) (lf 2056371)) (node (lf 17248821465) (lf 1108013062084804712) (lf 17248821465) (lf 17248821465)) (node (lf 136905641238745) (lf 1044925280483147812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229502117) (lf 112161460944936) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 698140415009931276) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 74772159791112) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162371) (lf 134148203872304) (lf 3162371) (lf 3162371))) (node (node (lf 33538393350181) (lf 117661435084876) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 1130534358286712852) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 8560262104693537964044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 98966985793588) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 9150666019036560490540) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 135250333057072) (lf 1827037) (lf 1827037)) (node (lf 69827109511283) (lf 747680004737122326) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 434197) (lf 900818886352986164) (lf 434197) (lf 434197)) (node (lf 12953559213) (lf 9372026963314640552008) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 140754334629998) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 1071946878650286116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 96218610196615) (lf 136350985551916) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 1130533258238197772) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 1062924286098538504) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195149) (lf 1062958370958999622) (lf 3195149) (lf 3195149))) (node (node (lf 1062952877763674276) (lf 138554572243056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449555) (lf 1062934734277804054) (lf 16443449555) (lf 16443449555)) (node (lf 17114718443) (lf 7969732108252646506510) (lf 17114718443) (lf 17114718443)) (lf 3457353))) (node (node (node (lf 900812293645844612) (lf 13690830883) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653868811560468630) (lf 9298059828740921819182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1107994370387132486) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 8781541974282720559126) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972877333) (lf 1144019869408149568) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 129752774959212) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 6051198663690790535176) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 972868784883105830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 109963242962996) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9003083039456151584776) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 1071975465952673872) (lf 3522845) (lf 3522845))) (node (node (lf 131403384938639) (lf 8855256902879259574312) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 1130522264732368932) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695729) (lf 1044913185855504398) (lf 62129722695729) (lf 62129722695729)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p34016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40da878d0f11dbd05c689881711dc60cd628d907882e3447c7548049226201cc3ae87c3104a1f7435a82770a4e048c18c817103d23aec77291330a2e3b7c381869307f20cd2899c31906720fe434986f70e063b7c2bc85f50b91447e0249131223e01ca898c025225944be07e912d87da3872895c02520f144a63078ee4a24f07ac0ab511d9db2446476c911d1d52449413c91238206448a892cecb0a3e047c76c80491dc6445c3ed87fd0f26056412c825f02063954891d0031c39448613c9118a23f1d743e187dd2121447676c8527223740dc88cc1011ca9445e18c851b07f60ce288ad0e902ad444e25f8452a1d343a43ca511187d63b82887c69b082e44168828452a21b040c70e510b81d60ce2884c7fd0f25441e3648ee4a20b12fc7725103823e0564875815704b23b8c0f491018a521c0c85090ff89c217b2208c4eb0a991036208840d08f543f6003854ca1f7423c003d061102100160328ea900ce3b2c28f805f1bba0004002800703d6055c3ca87c30fba0ce41fc83fb01ee09e477150f984f203ca267c4cf099243de0f68156a1eb1d74879c7c30fba423a878c7031dc910ae18c8334885310a4234842aa1df0f4421350ed8c46141427350eb84be432a874c7c310361522873c0270046365a872c51b08020ce2871c7fd0eb5438602c807ea1bf14bc86ec05d0695436e27c86c10ae5436602580830015432e08f90caa1af00c402e807ea1ab1e3c869c82f0ecd434620a834aa19f003c00680f2a19b003407a50cb8a2601440ac46958c461abc34a50c98cfa19fc07b50c7894a0cf42114ff980d23fe27ffc4a90bb21c2207dc3011ffd03de07d801501ed431633f9030a1870df41d945c1819603922dec5c109aa16f2860c84b0f4320a43d050bf8a22153285ec509029142ee1f1847aa173188c32d42738a0a196a136c27304da0b1a85bc0cb01e942d626984d50bd942ce3e1881a9fd714047f550b1907e1f4c84750af8a22144c7844131823a00ac0e381309e7b188c85046978dae1b5439c46938d26137434b45f19e763cf42f88f38a15b048c855c53102e142a617c9000a14f3cfc79c86a31e6d429613290a390ae1eee41d87baa14314a43818690a13f1a44347827d084942761e9862ca137210441550998492039284bc125035e007a84ac7030bd941e60249078a127005c27350918a3e423e18c83368f0f0c6402a8338826b13d409a863b0f0e20b6411882ca11b048c29684e6a1171f3c3aa506f86a641ba844c4a10765421e0cb852d00b605b2842c0730f071e0c4208756a10720543d5c82f0f5542062a5907f82ae41f63e78810a0eb20fc3d3506fa0de41d4039507ba0c21fa283cc319066e41de03987d320eb20fc3aa507386be0d4458c5071835a0802313c4e70db2189c23d506f8632047c3c587d302b219a419c506d86e615b2835c5210add41a615487c510a61ef2422c2ed060d1d2e422874b20cf20042575065859e0c2241cc8490d4e1d363a68838a0c70c641995061907e1f4a82fc11d02611b7e36886dea0bb1d843c247078e0e0f8423d505b8cae1bc2827d04f095d416636b84a70d1a1c3282bc5650c3940961769024a0ab194c32184e68df31b4c33286f8a0a70b6c2c986e2a0a312c4827c30b209b201c40487cca0970bec38746f3892a1bca824c3830db612a42ef870f056a161a823c6d50de21bcc31184ff09cd411609080310a0e094c0ce8146a087002c3a1c7430e81410636b86770e1a11a4316503f89621bfc81ec8510ffd1dc641d8770a0770c04388503989fa06542b85037824609d40cc816ea06b17e4286854ea06713bc098503185fe1c2a817c413069540b61f083f108f540ae33a84c70a9940a611982c6a04f12441d0502585a20c2a811c01901e9408641f8810a03f032c07c47118dae1c4280ec121007e007a80dc3d108f54066248847a903f20fc40f4b93972a2e4c23d5017a026204a80ac509007e0cb2809c8410f05404611c82968117043c04547f390461fca807c5c3040d403618b8e76a0171b5c0b8852d0a621c42804c53102dd401e0918170a00b033c0795003819603ca800c1ad040d3fd67fa84b09fff1b5c25485eb0e1d3ff6091853302e11d864178760903b20bc40e4a3b8e3216d451d4ffb8daa1bca7fcc53302dd1fbe42987ee9fef1ddc400479d908e1e727facfb310011fc640487f09fe70b7c7ef4ff18f6220ec3bc470b8dae1c2a7f7c63705ae1b827f6c54102563afa7f5c57b0b713fa63d8883b10913f9e0d682028aef148c2b645758aea134c2bb4fe5861e21327f1c08d0b123f7a413c5290d211d3e3a788269f930b647e44fd985aa3f627f0c125024e0b1a7efc1ad03c53f761c0847a9fb71b5417385b50de918262a086089f771b447dd4fd98da2122431b86e09faf3f041844fd58f8e1dde42387769fa704dc7e8c2e303b91ebe42387ae9f9f091c7e24fcd81aa18bc1fb4fcb8b1e07327e4c4890b1e1b8a7e3c22b1f8b06b417182c69f8712240894fc19f661f1a7dfc2ed05d629ba7dec22904c93eee24486e09f731e043e7c83f0f151d4e3a987ce8f4b20a43d247a390a61e8a7dbc0cb003d3ed61e883f69f67211c422485190a621427d8c2e303bd1df6185875190a2214c3e2430f8ea21df2186c30f053e0c3225ac483059e044a259c4b508aa12ca7d7c3830761) (ReplayFast.packedGroup 6 0x40fc8864767875611ea1f4c40d226a450408f8047205e3b8c28e81590f2a1f0c4128005069a3b6c20685250ada17bc5fd8bf90696434425284091caa03f470e83e908f60e941d18ddd1dbe07ac3b3502f800a0d3476d840d0a4a462472a84cfa05e133a8c4c06708420d2a817cedb081a40bc89ac067226945067548edb2272103476d8199227544a624883f6a1cf07b48a0503f807a0cb41f991b08edb126c81f47678ece172a206cedb1d960c648738041081a1a6c3b68d2100b2016c72a8ea90a3e1b2c35b86c11db23b8c77083fd04be188433a91af10611db62068ecb000a3b6c1ab86cb1db1103687380411d960c6476d840d1a42016402d80571caa3aa46ee811f0a3e1db429085231dbe3b8c0f9840104be46a23b6cebb081a348476d80051d96068c1a6857309ee3b742ba90e700ae377402d8ea9008244a40f5851f231220943e1876d015946262bc85f50b951d9e772860f0c224692206d0e7008200347658005069a3b6c5fd8bf906ae3b6427d83ed065a387424883dd2312142c29385211d523b7c08f8ebb02f607b407e81571caa1e3c02f882f1bba1d9c05580831b2e0e6420651899d9600141ab8ed921ce003476d84fb069a0f74196849107da38740208bfb17f215cc2b681730bde066475d8ea90a3e03f472a805f1bba07ac893878b107e1e9c111840d07320e5c8c48d96a1cf3b2c002834d1db6439c365918ea35346a40ad51b186fa11ea1dcc033033601fa1dac3b508d60ee2873cecb000a0d3476d90e7231f3b641ab918f1a4146be41187d906751d8e41f8762904320bc41050e7800a0d3476d918f000a0d3475d8d211db613ec8d885271d52148476f83ed1c3a05ec07e8e55235e003c2858049023e07b40ab87950f861f7487351b19a4244d476d8005069a13ec2b9819902e601248d7800f1d52147c18c90cf01ea09641fc91a9226546be5fd8bf9065a12441ee837d081946b683a8222881b10348ab847aa35703f472a51a98f2a1f0c3ee833aa2ef047c8bb51a3805e01fa8c3c5cb0f2a1f0c412514783d6055c3c7882f0ece02ac04191a2a1cf0c6407a83f906751ef605b816c82e3214c3de82a8800b05c4002805d1a42019c87351458a4a4512002c17100823b6c765800500b2016c72a8ea9230e147c34d86cb0d6e1b0476c8ee31dc20ff488b862104be451a8c3c05b1d52015c6ee8ebb03d6010402c8e550a3e047c0d18319230e3b641fe83390fb61ff43c9815b04be3b8c2919124a347030c6cb518780b63aa402b8ddd1d76016472a80c31b2e461c896519d862e3b928c3c0c90052461a002c1711d964674754851f1a42468c0028ebaa34f188434f8674a2630b8c12b400580be3774020817b224e1e2c41f875500e644c40028ed8a34b3b7c2bc8edca24f047c0bd9126a347348472a81011db244c48ce8ecb1d52010488d80730a3e0c643ae875b0f861ff43ee8793067203ac89951a1894213028cfc6230d1d467669080651caa133c0329134a33713dc2bd860b0b75466607f8e54a32f048c7fc5195a1aa02aa8a4c67522921e528c9c1a32275464616f81dc82e305c46908edb06ee463e0d1918d806601fa8c5c3f901ed46260e28edca30f015408f8319010607ac86c874110821d9405351858156460e86987d6a303148c2b7517f88e211ac211517d857608028bdc56f09ce06d42e88206a2f303046ee517782ae089483ad0750f1545d61578200a25344a476f512586ee44928b9c27901f145c62388422a2b700e48ad51478fb6451c33a516f849a0a728b6c41722d709e407b516984f20a6a124c24d04920b1a8b3c37d076d45962bc8594a2c70fe434950d18a4a0db4868516189be007a8afc31904be43948999109a2121f6a8aec4f700720da48adc39f06590e761ce839908f5451627d9144a2b3129423d5157896e114a817c52306da40ba8aac517211d43ce8798794a2a719dc27351518092445a8a7c4a90e21453626190788e7b12fc39e503780e6040408180211caa387412a85c082e33b6c81b8170a2970da42b851498f8620d2406c841101a13428a3c7fd106544f6091816ea27714941b4912589f615ca890c003015540de81b8ea9223705ec75d50378a4e40dc873ce55225e133e0808ed882e33b6c0b89121224a3b6426786b71dc6446c87344cfa24a3b6429284cf1dc644ec873cea9023e011c28e90e70eb61ff43c98157227a3aea8a0cedf075a3772267d1251db2149427b91411d52011c873875d0eb61f0c3fe88250f260da42b685ef0c163b7c75d8519099e07b42e5514586d215b28a0c5250246066489bc27702dd4496292836d0d9613dc89b5121a2823aa4765913f004a44c470e8ed9224a448408090031ca9450e1fc825901f1450676d852722821b2c81b91191db1450676d852702e244ee27b913aa26f44dc2b6513f8a3e41e289dc1990ade44de3088ee482e33b6c0b891371db244ec754804721ce1d6c3fe879306d2011c08f852506963aec89f8ee30a3a055c89ed13d03da3b7a89fc4212231439e2928bfb17f201cc08081030042439c72a8e1d06d213ec196834b07a20fcc1cc841d08f544f61d68ddd03d63aea89dd1371db2446e292911aa2731b1c77251378a4a0db41a58415226b44bc72a511d823e147412f815882e33b7476d8ecb223a05c476d5133823e147c0ac511f8a4e)) (q (ReplayFast.packedGroup 6 0x3b948da82790c46172475447079d76036400287070e851e562bd85b68e0f40dc20880d90d3600147658511103646d420b82791d521a4c0be908121e1104606c869b000a3b2c2888319103639542088e1d019203fc76c8707069a15141f58ee10d3a3b8c77291b51d52047c06080c31bba365c01490d90e8e3aec3fe8793237d1c1e75d8e550822387407f8ed9206e0364002881b0e0e3aa48da87439dc61a7488844119d763b2c002841106aa44da208ce55000a1044754916b0e0f3b2c002817d01b21a6c288831914021f0c3ca913301d60ce43ed87fd1032440c772441181b21a6c40d8197236a44e4771416f8a22450c81090be81b3001476580d91db20d540b7851117f62fe475d817d20fe3b7c3a1883f102215342a7841121ce3b9427485ef1dba3b8437383170af61af42db873707360e5c383474381b23b640b780051d7605f43a18e551d960d5408f8511063246ca3a1c0051d96036476c835502de03fc3c5916b1c39036675d83ed01b238723a0c50122b5036640d80051d961d0c0b7817d07d63b8481b811f0a220c6406180c11b2e3774014808303d6055c3c6916d10823b8c3a0862100160364415474382de00140be811f1d96144418c881b1caa032406080c31bba365c0f5802902ae43643a1878c8f17047c2888319217e204441f878b0fa6442c0ac482585fa3f1a0b7c81b1d52016c0b7834d0e7b00cc18ac19700fd05be40d8ea9000a3b2c288816f1c3a46d48968ee30fb61ff440c883307da3b641fd83151d76206c8da8ee3032e016c09180051dca1af477084ed0c42151c33a85f904b2470c76f43159036065c5fd8bf91dca0c54375881b01820ed2375c19700b6048c843852d03f607f44124315862a45ba0b7c81b1d52016c09180051d9614440cb912d0fb61ff440c86eb1db246640b7852d1dbe3b9418b829b0d7a3b8475d84ed0bf2151a375cea9000a40dc2a38ebb1dca1b242f7881b032e016c091800517f62fe42ff85f91dba3b7c843852d03f607f40b7826b058e0c54375873ca25b206c8da8ee3000a3b2c2888319067243941fc912ca06f40dc002482b905618e28dfc005219609648df51b580b6065c8915103800a14440be90810a963b7c2f791b52205471e3e18794a38b1c0c3495143823e0c643c587d302b2450c19c51c38a5a05ba8e0c17d1d7520960b786f784d60b1a2e4c00521423b7c75d811f0a220c640be85f903da42040ab84c50f2a1f0c3ee882506721bdc2e4507f82fa047c81a81ed20fd1bde1fc86f6a37f206c019811f000a055c0f681eb1dbe377488190a10c1a135c19680bd07ca46f61be83a0a377030440d4edb8a523b6a840c11f03da17e4840507da0fa152a8dcc03306ea43828dbc57b1f5d46d600290f38a2243ca8d9c78b0fa6056419c91af84b2462a8ccc275233146ae18b829aa01341f42a6427d824609f480451a9800e152a8d2c1e90155467633a84c70a8d463e13b86b9053544d609182770a6205aa897c37d0761448e091912ea2271b2488943059faa0c12883c319220d42ee1f990baa233047c0f98156a157047c0ac503789da444219bc31904b20cdc899502b8a2243d219bc7950f860cda40dc81b1d753b6e381868e8def1bdc34943378fba0cda690c065024609f48554a018fba001441ac511211d206e6908005030e3b6c1b08a0107f240dc7659123226a446475481011caa019c2108ee30d42040c70e881b04b2400a40dc513023e05643ca87c3103620d481551199ff24462891cd211db628041fc90371d96001429b81a500d2040472a827522454436262854aa06f00141b081870632144402483390fb61f4c3fe883f10321d5487390371dc1439e27686a3217d28060028d211db60d840c38a01221a44d40808e5500ce3fe4754851321ce1e543e1881b0206387480f82791dc61a842a6916b89da0fd47704ff982463fe2873c0050a26047c0c3815721a2439a886ca01000a348476d8537034a01a40808e5504ea407c88640b98172007a500c0051a423b6c21785371d960dec8c781a5000a061c1b08a0107f63b8c1fe916b1ca9464e24584c0a31f44340808e5500ca09d480f510787fa0ce276dced9220e3b6a8a0c5330a563aa476f90f7823e43da76dcedb1db2348489b8e1d228210548d551419db23b6c1b39104a26b011c89a81231d5144e6002869d1dc23b9412a8317053944de1f68ed8a26b011c0228ea91caa3fe613a8ff8a1a3144c8934edb9db2348400281871d960d6476d86b90d863b8c770913722713b6e76580051a420d6486881871db6395489a8ee3226e444489cc4ed0d3a42fa89bc049000a0d6487dc51121f544d68ce9168a25f14c489b512da21e3952868c0050a6e069476d8e5504ea434488dc41501ed434600285371db639540d28d2121a23b2a887c27501ed4346024800506b2144418c827501ee0fe419c87d3107e1d548968049000a0d640c390b3804a01ca817d10f1dc51d6e3fe875b00e53b6e8978d20899f1b9c2db440d8eba42cc2a543e9a1661d72002cedb22720014690840d23263b6a002d14122363b6c2068525000a0d345fd8bf907d23954033834b21a2129420c8ed909f640ba1f4c3e92282097c2678ee287d33b6c75d84fb07d140fe03390d087d33b6c2068525000a0d345fd8bf907d23b640808e5500ce0d2c2528419205f) (ReplayFast.packedGroup 6 0x11ea70bce5906a2394a06cc0d91bae416c70e851f0fae1f743f691c7078e084c0ad44cb80b2132c00780f49b0f013c70e87d721a602a4056808303d6364a53ccecf1d4e05f475c44cb80b201fc0d18059000a01fc061906f14f2065c0b984cb1c2e42046c390d509561a6c229904a9c2f3a94848905b1c2e096480f50d5a10210e46c3d0d51bc2180c6c350d581b243548108d871d59424606c83191bb23a946c9811f1c3a416c04180290fba09643a480c701f129e60b9800506962fe477290bd0a16134c8058ef114f2424425f90e78c3626da53cc17320163bc48788a791bbe37848738de8a1e33aac7568eb521cf1a842a788150fda0cb4872c389078d29e60b9900b009a07ac0ab878f01ee434c138828b015608240418a7914fa10d46cc500b9bb23a947618d93009a402a837c05900fe05cc061800520de065c84f909909960d4406c8ead20a6366a837c00500b2030c03f81731dca0d2c285906d09a642f484884b7076e0df4196506da0da41fc837804d03d6055c3c790d30156020c6cd835b1b3142068728de11bb6375c30190811c39439686a83cb0fd21f3c83090e51d9e387475650e5a1b23a9c06c8834a1b301340f5851302ad43567ed86031d5a3f2482d50d18fda0f2a85ec52b0695427e6f083511bb5427634e8548a1333ae41a88ebea123114c14580f6a10f1444301908f210341ec1e5507f9bbe0d6c6f0506f9d560d6c7564ef18c0617ec778506d9d7a0d6c75f505b9c3a41668848edca0a707ac041851f1f75132e6ed8d9501063a9c75c81eb009a132c05580cb21a603e43c7825902a5412e06c8ddf1d7a40847555039809e40827ffcfff1c39361e288854f1022205483087ed211e0f1c02783891b0e0e346f190378a020cb2819c02920851ad630186011ddd15862b086b50d7e18b4273502f88d211c41d944cb9d72376c7538e1b1b2a047c0f5804d0052020c055876521a61e3c0a9815704b2132c07c80c7208540268048ebc9c2f036470c8dc91c2e408670e851f03d63ffa805c08303e63eee05590d502ad3b9e7dd8ecd06a23b9a804c3fb1d8d3ffe3ee91c702ad3ff6296816c9dc3117c7704fefa32a056a7edceb90c063b3a7e5c4a121853f2612c80f69c3f387c1a88e1a9f8f20842e54fbb86b60d3c7674ee58a660d2a771c52506953b8623183b29477147483748538a62427a09ac11d0269211e38b8a3a8b93144c2e448418246402a41fc2db1f9520ee1aa90e69063010c868482f808e449a414c05522bd208e18c90e4901f033484c4809823a40ca403c6d120a51ff636a905a8df3127437c47fb89f641b2372c6d10dc904be08e812e825b04740964133823a04ca0adc11f02b5054e08f815286730c6419c4157823e055a0aac11f02a91bee36986fa8e031b4c38046fd8da61bf23fcc6d11f911f463688fee8dc31b44370433b86320cea371c6d10dc51bfe36986fe8eff1f443bf47c190121f023f2c809100d1f0e40487e48ee720243b947498f861d223aec7c30eb91d1e3fe87468fb71ff43ed476b8ffa1daa3f1c8290fc51f7e41487de8f3320a43cc47b190761ec23cbc83b0f2d1efe42387be8e8b211c3a247e1908e1f823fac8530fe91ede42987b68fef208c41847ed905e1fb23afc8410ebd1cfe41f873e89a3203c268445d8ff611723fac7f508b91f063fc845c8f7f1fdc22e42a98f820aa23a2c7bf0551002e3a2800a8e7f1cfc00547478e8e002a3a4c74900153b7e02791549dbb01548994ed986ae4542765c12121793aee09190869d531b6484e413189e604c272ac6d71ffd387602a90908de71b543794ddd8dae412a6cbc5272071034e08680d28c5b1b6431641b7824a06da384c6d70e111c3636b870c8e1f1b5c387416d824605b20b5c12302d505260908148828f04840a341438242050a0a2c121028905a609181688b0f1b6c2c346f18daa1bc2377c6d50ddd1bb636a86ec846f049c11b41418242050237ac6d50de92fee16e8fba84fb019413e4bf98a5e4622500c065223d1f4e17f90588f7b01a47fe43f1892a3f6a06cc04f00aa375a002c81b000a3b2c06c804f22f10cce288831921fa0cca0f3c3d10845001640d87bd000a1a6c0f38ed906de1f4a002c81b0f7a1a5440d836b1d5200148e091bb0f7a37745008419083a0fc2500cddd009a0014289881b0f7a01641a58a010a563aec2628edf03d617e48c391408fa7105488243f1809a0fc40028513023e3aec0f587d32229280640d87bd00b20d2c2958edf000a144c6ee804d1d7605f42fc90e9228120ce26285ca87e32fe440d800517f613b41f88ee08d2b065c7fc41e78f7a001435086a31dc63b84210852f04f21a520acc513023e40240ac41e183c20abc0f343f18066141419683f107c246c2415c5dd0c2d1f4e40d803317f200145fd85ff0bf23b7476f85010746406419647bd90361f4c02d819710563b643de80d906de46323dec81b0fa6065c02d81231caa014c0258ecb1bba14cc3de482b90363954415804b22f120ae40d87d3032e016c72a80d901fe38741b591a28fa739547548ebb23763774002817d10360144289811f228d1d0e019836b00fd1c1e04180aa8b9305f4840441186de104c86f40d9800a3b2c06c84110b920d341aa8ed907d63b8434e902e8b93104406c869b1d96206c00287071db21a843518ee31dc2))) (q (q (ReplayFast.packedGroup 6 0x7a475d46759b321a846cf45cb9df21a8477544c7809e1444847906110221f643fb87d71042434c8da819700b6151c26284c70b9636742968ebb227a07a412c80ab0106367c6c686749b3b013c84787d721a63674054c0830151031e0278511211e418440887d90fee1f5c869805b1d7a031c8048ec71b26151c04184c7015619d40f4825902d11da630187691b263aec04191a49ca70e242db4deb895e1efc4004de5898a172a6f1c04f1dbe07bc8c247698c0617dc761404b8016012c2178ef0809700146f08ecf1d9a3f6c05680c31b2a020c005834d076a46d476a86a10a1e065c02d852d1d7644f40f4825904ea394c025910301561da43b187f7102246726f0c36b0015375e1198ea894f311a423883b68f3711bc23c83b28b9707bc2e544cf89b616da265c583010e06da063c6a1236a3b1a056c0ad1bae0014005854f06d6376c6ec80c706ee3782085c43914f1031e1a680c702fa387482d906104b220446f585510d3646aa063c6030c0217ec6f08de31bd63794363900a815b002c05680c706ea3aaa063c00b06ee002c1a684cb000a02b41978ead1d6e031c35086a31d6a042c75940c79d4a3ab4063808301863642063c04f0a22180c84787d720c2434c3f6881101560f1c3cd854703de0e2475784e909da3ac475b857b1d66183426740ad80160ddc005834d099638743eb90d3009e031c0f580ac818f002c06383751d79031e005834d09963afc19780c722223f1c35086a31d8e3b140858ec89f8f0ff41a68e1d0fb21fcc21e8ec915df0c5c82540c79c3a1f5408f804f063201640618d93010642dc07a8e19018e40ca265c00b09960dac7534a7988622bba265c0050016153c1b583771d7207ac026834d1d9e29e47ed90811f8e43648bb869b0f9e0c0c408854b09da3bc476986a1053a0a6c265825504f2386c07f9110a09712ac08c500b8a4213dc305856e9f8f29e47e343b982fa0ee27e3ceb907723b3a778c37506d63b3276bce1d20f60f1272ec2ff058d396612a86bd0539393e77091a08f3713ac2fe85468ee7031c07a454f80fa002a085c10b0769133635991c48997013476a90211d8d0ee686c86030f9e43c20c6d08f0bee46a2085c6230d563b6a074c81120c2387206cc57b21d9002e0ad800a81a70384069400b81d237641dc90911bb6132c6e6800b000a41b406c82590a9d03a61dc85370016132c03681a31cb20c640278e5d1c9e24f40618d91010606343cd877301521d9486987d7211e10ac26683fd01d2410c014810a9cbb3964002800b0772068c8488e1d0fae1fb41da852109f63bb42b883890bde0f1a72cc3b921223a9c75c81eb0996394c02580050016068c0618d95010641b405587630fd20f1c2f78ed70d8e15d22a7c9b301d626421dcc00b0772375c6f08dd902fa24f41dc84cb1bae002c6f08dd90a9e001272bc0eb0671153e0be86030a26373403c80750a9e376c70e8d878fae41843f688111cad153e0be851300a2437c85e8de91bca43ac0f685c90f1e13147e343b98016132c1dc854f01864444025893d14f2361c7568d910a22020c8478de78fae434c054454f8772002c26580052222012c0b980790186153c6f3842b0fae41843f688111b0e3ab475285110c06395e1e3854b071244526f3c04b08020ff48258d871d5a3ad475285110d72180c84784530fae12ac868454f9d9e3a9c75c8d950a263eea1dcc05d231a01741a5850b217a002c00281730772030c8058ef12226439a1dcc173000a132c005805d217a0d2c28583b90096134c86f8033065a0e24061900b1de20f1c3f487ed0f9e205439e8eab1d5a3ad4350854e8e7b07ac0ab43b99cb2393c72e804d03e617dc0ab878f0f9e2084408910d0b95002e002800b0e7a375c02d8ee50772427a39ec4cb0016373472b800500a21cf48488ddb0a3e13ec77683891bce1b2c89384530aea37a425585ef08020cec83d83c89bcf132c0058dcd000a395c0d1873da13e378402e90df217a144c01983eb1bd2379403f8de704be1a742fb817309da43a4865400b8016056e02d873c8017395c265800b02b61b2c2298117053a41fc14d4fef8a3e07ac7f7507f84560fac27d83ed224e095c155827ea0db0e24776c0331c3f13ec1964e178bba0ed20adc1a300173bb472b84cb000a385c025907f023e420488480c320da426453c808303d60c6405590d30fae1e3c19d815b01da002c01483ed1c3d442684080050996385c02580c320da42647ddc0831f754206289851f1d9d41fe75383511d5941b66cd83511b293bb602e918d1cae017485e834b09a63bb27ddc1eb1f753bb6019832d06fa0edc25084531dcf0a4c08c4e57800a3b9c72b907f1bbe42441a78dda9dcf00cc02d8ee500fe066c7734e57800a132c8368ee71cae13ec0d1804b018644248408083224e447c1a78eab1dda147c0f584010156460c19d511f89f6449c0258ea703d6447c76a825f1fdd449e29186b70ae5447e285851d0ae61adc76a506d80660174771834b00fe142c0b980c320d94456274832ca223393c0268e531cb239440be9020a217183c2b651099d7a0d3c75c46ad8a461ab48cf51058246007a881c3fd07fe3b5287ec32d0a0a0fda878c8110aa31544261854e9b1b36341fe8d98a1ab14048de509180ba3b8a840cd95069e366272bce57069e394a837cbf517ee) (ReplayFast.packedGroup 6 0x35ec197804920f200840128e4d1f2617dc0c6854f09da40241bd50f787ea3e7c41d8faa9d67040c726418d8a1a0632040c19b1af63acc7ba90811f523acc7ba8f5320a6020433a8f2681033ea47598f750a2e066c6bd808120a6334466780611b9a3bdc01390789b9b00fc6e64eb3833635ec87b8045008e3acc74d50f7a1ee442a899c4f5206543de0408f9300c6066c6bd8cd1199e44b487b802700463bdc6e38369202a3b8c1f983991b3d44b60cd8d7b06ba44361f68f9ea1ef3d4c7d48f930bf6414c0cd8d7b00e61d643f6803d21ee0f1a6e6c1951b9943de1c484fb21311d9e1d28766a1a3146487b40819ea6414c7d4819b1af6383c02181ef228243443e790610ec644b47938527033202ac04080831b8e44cc7ba8069232e05b41378207035a450c01a80a307123e4c2fd910d00e60f1c3f68758a287383c0cd8d7b1f523d4c86887cf225a3c9c50090f0a1a345040cd8d7b0086414c3aa8073033635ec8418f7521ca39341f690d11f3d45060cd8d7b0042009c0128ef71c9a44e60cf84fd226f09440a35133a1063b7a896c519105d447e27c86bb0ad9441e28c8023220d445628b9113804641e2888c37f0b0d44360cd8d7b069a0d4c1ae8f751f3e44ec03484431dc5442e8728e4ca2131464023910783e601cc881d08b02ad427e28b9078a0a7414c84f8fa5033635ec7a9817b03023c9c77b8a01007643c66c38e9aa1d3040c7cf50e78a4a1b2c1b68572a1cb066c6bd80fd02063a6c81f8f9ea1bf42047ba50d186ba3e4a83fc173033635ec6688ccf09fa051c7e38e9b20fe01946e64fc783363f1c6bd509f833635ec0c38f52a1330da419650878a6605b2829c19b1af6414c77b81811ea5420e0cd8d7b21030d4c7c95053833635ec829907f9e4e05ec7a9505382e6066c6bd8f53030e3e9427e8a01028e3a6c7e3c2511b0f03f472641d78496075a0cdc0c3033605cc0cb8f271ea6361c74d805103463e94289819d1dee371c01581c110121e043e7873d1c1e055c0f68fa92026204c7e383ad1eea3e4c7f7c60306a2152a0cdcdc703363fbc829803306ea01fa829cf530082017402d80571eea3c9c8298e0e9fdf3d4c6e3819b00660dd403f804100ba016c02b8f751e4e383c0ba817d01063bdc7d28fef09fa1b2c2ba82590ae60a6c29083170c31361e6e3819b1b0e46e2836c7ed078d361e7a98173033a068c0cb8ef71f4a3c9c27781c10a2640cc3c0878520261f3c3d5881321b2383c7c986030a96088c1a88d869f7701347dd50338056070482f500987de3eaa7edc3f906753f1e0cd84ed07d63eaa779c507028d1bae11190830aa1066e375836b0335290622f842683371bac02e8a4103363bdc75ac03100fd378e1718fde9483066c0ce8ef68dd7066c77b8f9f1eea378c7d2835501861bac0b981931e4e290481c8f528dd73ad40cd8ef700623bcc0a382e30dd53bce0cd85091ded1bae75a8fdf1f3e3dd46f18fa506aa1bac0cd8ef700623d4c77c8f271de6290277cc05b00fd3bce0be81eb13e9378e7ba8f9f1bc60d3c7c94de39482066c77b81a1006213f40a38eb50dd63dd409080c305c63d4c6e381e301060aec0d88de31f5214842b984e70ca23aa275ac6eb1eea066c77b80311f3e3d4c0608e0f1f26013c1a78eb51f4a0684778c4fd02893ad62888603211e1f5c3f690e520291bae3758f749483030470746eb80fa0d340cd8ef700623d4c6688ccf0a120ddc0a381451f4a0b8c28880c11c1e013c84787db1032030c5208dc702fa020c7938de30dd63ea2520c19b1dee3e7c41d90451f5510a680988130a95066e0608f931ea610a474d8eb51c1e3e7c5208ef11eea0d3c81c8f2703360ddc779419b9ea63ad402c803300fe066c779c43108723e9427783329de33e7c0618f5306d610dc21c86951e4e0ee47d28eeb1dd92906520804d009e3c9c34a8f74948329047798ef11f493bce7cf8f5306b6180c84383cb1eea1fa43e790d90d2a3c9a778ceed09220df406183a09b3f0f448ac4429818610a2520cf53069a0dac1bb8f75210e3e92214ce0f02523e7c7a98dc703c207047788d9f1f2610a402e80331f3e3d4c1fa8fab00fe068c0cb8fa51e4e0d6c35183b88853039c7cf8f7508520ff41a78a409de33d4c6e381c1025207840738f9f06d60ddc03e8f7508523e941fe818313dd3bae24891bc9dab015428f90f69d9f03a42a54eb5830605d47d28eb394023c9a756c04d03d6144c8bb4de98c063e4a0ebc1d7028137861fe834f0671377e290910a9b0f07b46c38f749b9b149c27e913d02da051c41281449b9314240a34d9f81fe39326cec5090289366e25291669b1b12942114d87875a3ea2410c51302fe055a3b4c7b904c919d628f805503da3ffa2e5c533016e05b22a7c51106a2361c84741ff83fe14b480344c783fe3ff2056c053220d012e31e84e68017012c056800b069a37846ed84c71b9a014c0cb854f1bbe0ff48da8de910461f643f983b516ea2dcc37580ff1b920934189829d0d36412c21e454f86ea002a263c0ad0a9e378402d83b50a5a031e13a913c8097012c1bb800a809702b4005834d00960cbc02791b50186031c7798d9b0a36020c84787d721a602ac0f48ebb0769031e025800b015a443c1ba8005009e0d34288908f0fae434c0cb80c3236a1da406384c70cea020c6f180ab0b96)) (q (ReplayFast.packedGroup 6 0x3e9602f8f9f819640727a9c51f02ad3bde8429032898f02040a0819b098e35ea759c1410102066c6bd8eb3098f01242634eb3828202042638fa50a22066c6bd83591d660094726908f1f4a1f6c40c905307da43da759c19b1af63e941ac851121ea402274dc69b0aa1383e03081fe9b0f13bc01387570eaa404c3e788090266208416981a903ed0cde0139085222507de2898047104207dc85542a9828202041d6833683ef08a417881f70f4a0aa235dc51309de180c2a54337866e3dd21f9c5210c1e1aec2b74337810205041d48f270a3e361c0cd8d7b066e3bdc01383f29b8f128c3864d87828202041d690831ee90cde0a08081033635ec19b83ad21bd0cde0408141066e131e1d68f74866f066c6bd83371c9a0094040814107523c9c28f83f3a0a641e219bc3370c4a3e9219bc08102820ea4793851f033635ec829833704a2463219bc3f31d3602040a083a91e4e147c0cd8d7b008e414c2848147066e433a1f9c19b1af602040a083a91e4e011c82980fd1c9a00ec0a384e90f161a6c14e83171f590ea603084c68283361c01e8141075244320a0cd8702823c9c0cd8d7b02ee05fc77b91391f490ea66c38f93225a0ea46c3803d033635ec707804300e604040138e9b22823bda1d4c1411e4e066c6bd8e0f0eaa1f3c1d48fa510623d4a1d4c75520c20fcc6e38d87007a0504793808119a2333c27d8f93225a38747ba909907320ea485d43f39b0e05047938e0f033635ec1f98fa502fe144c1fa8fab09da3acc7cf83610d46460c1f4854c9d670fb46c343f3833635ec0118d87007a050479383ed1f3e0fcc7ba851f06ae41e40bb907f1ded0fce27d8d87007a42641be8d8709f600f41f99099011a0e826c3ce4d033635ec6c390e89bd340440994d87833635ec07e8d871f4a066c6bd81411e4e05fc8ad851322563dd40408e9b00ce10541b390bc9b0f066c6bd802502823c9c70780431b0e3bdc0bb90e51eea147c7a9873d0f26438c84080729b0f3d4c0cf84fd010214840cd8d7b004a05047938e0f008605ec87281031eea3e7c28f86cb105e15cc0fec793069a1d6a0a0c19b1af605047d28a011d36361c0a08fa5140207f2312c03b227107f674d819b1af60fb40808f9e836f189411b4141836e020429680c7033635ec87881b7010214b40a080c780ca031a0a0d15b036e066c6bd8e0f1ea6010c74d81fd1bd2050401080271b923bda0a0c19b1af6383c0218f53028206dc8ad8e9b03fa37a40c380730eae404c7598ef7007a444c4048dc70372066c6bd818701ca00647c980a30c060c7c5014eb3a2b6066c6bd8e0f00863d4c0db8e9b03fa37a401d8dc89bd33eac276819b1af6061c11c8fc70eae404c75981331bd13ace0cd8eb31af53f1e0cd8d7b00e63ace0138de99f8e3bda0fec255007a03940db80810a5a33446678015019a05b40fe81fb058e0954189829d0d7a3eb20dbc081036e3dd4034819b1af6383c7a9804319a2333c8b7915b033635ec0c3914300e6438c40c8de91d65450e0cd91551af506de0cd8d7b06b21444707804321ea45620a0c19b1af6383c02185ef028205cc0db915f1eea13548a1518da25639328afc08119a2333c034915f22df3e7c1b38ee507460f946cf515fa2b605cc2f7819b1af6456487188191d6715443518fab07ea3aca8acc173033635ec0399155804e450e0c88ef6a22713bc81941b7836e02020a0ce0f1ea602040a081b79f4a183c7d64141833635ec0c385ef010214b40218cd1199e05040b59197227a07f40fd8f75002a003426a8ef7036e0b1c123823709ae051a0a0c19b1af6061c2f780810bba05027d4c7c70611075e3d58222836f066c6bd804309aa3bdc0eb81b71b8d1356288835909a90506135826f010214b40cd8d7b008605b4009800d00d23dd41ac851102823bdc26ac02709de10320a0ccd1199e05040db8dc703ae450a0dbc511033635ec1ac9112828305040a2824b09aa06dc1634de5804e01ca040cfa920a602047d2915f22aa3bdc6f284ef0a1a45626f2d16f1d36066c6bd881921c63792214c4ef0a1a17e42149032a307008c0218072a2ab460c3aa87cf1f52414c0cd8d7b22aa3c9c02390d11ea545560408fa51f5245548c190e31032457c7d480811f4a1434829854b09d213b401f8fab04a606440a35183a2de3a6c0cd8d7b1bcb3794020804700923c9c7ba918923063e7a8c4c41506ce3b928c1c19b1af6040c7268275200537968af819b1af637946e3802322f3414c039516fa2be066c6bd8de51b8e008c829804500e645bc77b80811f4a37946e38f93007e066c6bd8fa920a6457c022916b09da3eac27487550f9e094c0a381911ea64344793516f833635ec022915f1bca371c7d480811f4a414c2778f9322d7008c28685f7081b1034039515f81023e948adc19b22b635ea204c40f081211ea6f2c0811f4a066c6bd8de522b70d7c7c951598a9645562fb8f92a013414c0cd80731af537968049053033635ec05f8e0f008601cc05f8e0f1f5202047d2850d20a61d54871881f10323d4c2fc8de50a9545460f98820a28f0e941d590baa287074416350099f2602047d28021033635ec0138ef7004a39341fa8fab09da40247ba8fa90a1a414c2fb854b102a1fb41e38389202a0d9c7cf81011d364506065910b84a20392804cfa901023e9428690530336) (q (ReplayFast.packedGroup 6 0x441613a80f2919304ec90e9203243e17d491188c916164414912907517d9489690e922311924414585813b243e17d40109225200e2c2c13a8bc701fa48a601e8ba4a44f0e3400252258a1614cc2938bf5180201242758359081944165858173242e061c0b6852718012326911921d119205cc90b8181030605b42938b22919313cc88292230276487490f85f50af2480c0988785103a16541c68b1b220a04ec90e921f0af2480c2fa84f302621e1440e8595071a1eac3c4822303da308408e92030276008415882c103c611e4237803d17660ec4299816d244a0244464834d06d210a464548c99192290c06b806f0e8d48960cc8616a20b488c09d921d243e17d4901802116822c04279818120be1e043e79105244a2d1402390d0a44b17d45a084f30042060482f9013102648940cc8b58a44b14342a5835906c22d345aa803d2312482659d80fd167d441615882c103c644144f892091689488e019813aa44307bc111521f806600f45958bbd08f20434237810301fa32a45f183b12427105407a52118a4e05b2904c16d0a4e185a882c1ed02f627a283ac1ed0a32011c111907502ad04ee086810f203a04ec15882c103c6043415b810f2412484490991050405484e901810d021e4814909921f198e07b48828c2ca43f481490c810d021e0e3464981ed220a3082909d205021a043c5b081ed220a2d12901d21324062d72909c1c1038a3012907d20f03de07ac618520f88f211bc233847516ee2e4e0f68b92a4130ac416081e308f2119c6299209169104ee15882c103c611e4233813b18a62d2490e920987422fc40e39219071a311209dc10d021e407415b82b10582078c904813b0402484c086810f243e483c00f521f968a2ce45a081eb03864812907d213038a0ac416081e3242604ec904921f113a136423c846f241e0eca90fd20908f2119c91083a1243d48860b992208277484c15882c103c6482423c8467074204ec0b9921f24432d140ba817d16823bc45ac521f821a043c0e29219071a40746108175000904ee1d6810d021e04ec0e29219071a40746108c67003e001428f805509b204c4196878121630d34858413b821a043c5a88601243a2d040e1801f09ca136426f84e3113a231c196807d02754876086810f2039486e8458072a433043408788c1003d485e90b817503022c3a90bcbed02f62c2a90ad215030605f45f65215980205d4614521385620b040f19209021a043c5ae8c2d003e048426c8c05038205d444e920f18e6147c5ae8121180a070444e802b09b24844196834d20f201f4593521188f2119c1d0520f88f2119c90683a1065948361b583690349482e03e81a4a41304340879104a40f144483c5205821a043c459801ea407070c5a047fd89260b943fe520184a6050a2d2c095022904ee2b481a50242007c09d84e68b3316642d284e6a3ff0bac130830923fb1eec3e451fb8db6160423d51f9824a048c10051f7890641fa8fac49b0da6120c3df51f382c606928f8c1b3040d1956322865509cd3ede24d82a1207a12ba150c2f31f6d073e238846b084d072e0e782a1039547be05a8349076945663689158a3cb0b3410691e4a3db349c777817f1d5d47ae18082098cfa129c386420584120ad410251e9816e177410351e780c60d2a8f2c1a90399478e39091e18bb61b7a8acd1590dc51b7e180870e848318dc16d858f0dbe212442587b10f4209028efc7510df947762e1814b05f2080a0b5c53102d5476e24087d0a3b30d2486151d785c23fea8eac06102d1474e8cb83b4a3a3150410c8f4ea39f0b4c0958244a39b140c0a250ff89ba43fa8e5c4850dc53fb610c8feca39309d40329002907320e45fd51c5895237728e1c5030285470633f870c8483086409581c9054e09028dfc5c50df546ee0a185070a061bd23cfc79f04893ede24d8fb6a36715047a151ab8352083c0e64807890a201a3cfc7b10f3d46a62ee80b7076d4696393919f8c9a1bc28cec5890de946661c280b101154656343868b0b37169c2cd84e6a1d31274874518d85de1bf27f4c4891fd110163f88404a21b123c17384a30e2e0bfc7fd870d0e1e167c886509185ce42428afc09d22bd45e60d680b70bd60c04103516f8b8a1bfa8afc099003d44e63259138a2b711ac1d051598f8221328aac30722973f04371514387ee11c41d0513985ce1c9c24786f08f871f0c1c7512d8a821aa2848c48f212144ae296816aa21b14a482350f790a21bfa87ac1771e0143c60b280b3040120f63a9883ca1231cac84850e98cca1bf2872c3d10849437e0a682629c9b018400f44d789ae3932848c5ab1ff5420e05b90a8a103163c3fc90c1039141fe06f81129fd308a416b86370fa2037c7f48242a0a7095c15d81dea0231d3442b43df87be11ea804c6730df93f1e1798fb78cce1bf27d6c52702d53e4e3a68848820b3e4c08247f18fe2216a3e1c7c310993eae28381429f271ddc3b74f7583ba06c42db4f2787ee3ace01e90369c9b13842db4d7b812a2572668c15d0401131e27e814287e713f40188144875f0dc484842a989f6452a0cdc4f907e5050602f8fb681030504040819b1af6334466783af074e0aa401290bb1c990aa6154808102820eb47ba819b1af63e4c1a984c722f10aa60408141075a3dd40cd8d7b1f260d4c75982a90eaa418470e81991e4d) (ReplayFast.packedGroup 6 0x2c6c3018a43118e2e5e190801e965f1d1c09d82c1021a0ac40878b971602140480e81dd1616060c889842920262cac409857b17461a8c5978b350dce18342dc4ba3821e043480e8b0b0306316c2a84b97972e1d1c0c3813b05820434158810f203a07745d18b4109de009c61a8813202604cc11c810102062cfc59d90f9807a170261ac5510c062d425d1c5011746043c086901d030e30d487188190aa2180c0024c35804604340398101008e2f1c8828bec9747008c0c381c122260cdc21487850f12404c00480490ec2438c40980970aa20e242f786030b7645ec2bd8c76972f1d1c0c3810d021e1a8c350901d17362e8c5b28c0d066e10a4023804319ae30d45cb827703fd2e6e0c38b6918220cdc21480490086336c63f83ad17352e8e1fa810d0202040c87c8ba2987348d42968529187148d666d8531186148ce0248338a2f72d446499183075a2e0a62dc60316351e2e2bd908c8e8f45ec3a38c4f021a1e2c079825904ea09e460c8c5f18b6490c91f92330d420564023924098b7317c350810d021e491400f812117e213bc0bc8159008e013458980c116f51e2e086810f246a1e2c00f812318311e2e5e780510e8e313c8bd9235248a0434087901d003e2fc4277817910f6040407f8b1317560dac1fa8c4118b61a8c3c5524586b6311291ad23522f5490e1b0924180662c4a91fc17902fe2fc40188b12a46b2f3c91a802f01fe2eaa91ad235179d48ee28786a10a9948d60808b12a4270434909523389de00fc5f8520d827a07728bdd17b189548060b98185226e2fc28bdcc6322e712fc42fc31702311d1e086810f22f61d1c00f46bf8d7e48ea3a3d17318960ac4160812103ba45ec09d84f7169231140908bf10056458415882bd07da2eac1f58c5b04ae13d411e88b5011e05b442f8123183204845f8811b02e648040998b130f1203045bd80d7009a1d1a8b9cb4902422fc4015812322f6458409d923302e648d41a6920d06ee3104589804922e61d5403952398c961bc291ac12105620b040ee84e309ee119c91a85b9246f15b432586c70de148ce2179233162645ec8b0846708ea44941bb86c123460fda8b9c1231832015428f810d20c202b488b8339179e317c1fc9172a4672d240908bf10056048c60c917b22c204ec0bb8047246e0d34039875520c20da470e8c40a2c304340879160a407136c2df517b827613dc01f8033007a2fc45898bab246645ec1b99239246a480c2b645618c1615ec2b685610ae148069008c410a3e48f61a99078a4771b14378523997562c4c28585270a4a3064620804701fa2f3c91c83f9219e096476e833b8f261f6c19d5239821a03d291bc4f70ae248d63088c62a46705cc0bb8c191402149c5e7816d01fe312a0b6c3730d9615ca09dc13b02da45ec01f803d1692314c5f881c717560ac416081e308f2119c15e83a1188a0e341f58c5b04ae08f451452038d8a318a900d03f01fa2f3a8bdc03d175600cc58981031895332e052879a8ff711bc1d9416d82da1fec09d48c9830e481a3fdc021007e00cc01e9203180a2c9c5dc81810ff6040c65280fd17be232465a88090f021f3c08690cf01ea096420a827518e63b7461648c9804203f45ef903f18e601240398353191d1fee0c087572026417c27a8ccb07d6040c652416d827600cc8bd813b119205b490087faa44b020c04b5201963e071415882c103c611e423383a116360e340628325147e0eb41a78b16a2f70ac416081e3027623240b687fb038a11e4233803307422c6c300838d149a0314912917b147e0eb458b83511646183c59a517b89e60dcc1b38b23162e060c2888fef202e04c23fdc03316011afe27c86bf0ad905b63fd816d169a01b491588c882db1fec464813b004248d464b8b590a4205b48bd835316a145ee010804900e61d5c809921d168213cc919416d96b204ec00882b10582078c15b817302f606045a28b41240205b489e84fd02861384142917aa46b008464b8b5916a20d4c91a817302f60ea45a25235809201cc83c87570986147c8098b4507520654919d20320be2d0264bc0490bfe13ac0c383590a2210323fdc06d1192325c3fd838d245f319c915c3ad01891fee64b847908ce0e843fd806d119204ec15882c103c6031491581c5245a489e1af83ad18dd325e23c846707421fec0e2813b05620b040f18c97244e0d4c916c325147d489e024810d021e322c2ff818709aa40740024c9780920e34645803f0bfe061c26a80048ff70714464813b00420ac416081e308f2119c15e922702520474279818120661e0491683a10ff60c640248ef706a6325c01e8257176608f4514809101ae1cfa3fdd22d0a4201b406283ad0ff6183c64147fba45e1fec3628c82a45f119c23a922ea45b060427990330f0a1d840e28021245a025c0048ef7069a13e403680c5075a48c435f8ddf193a0d4c6415231a462319c1ae8c6aa4630d4c1ab8c86a45b00f41c683eb1766040c643522b875a319a913c8c92456067c0e282b10582078c913922ca45f00f41fb522d88f2119c1d080050c0229343078c14a45748ac0e2806d11920ac416081e3243a485c60a860f13e21804002522b833223241d4806d0189480615e847516822d6427e85272246139c900862c91930b0415b88c9016e081a912c03f00662c2a911c03d174a487e08680fd178e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cae06080da9067036c086810f106622fe0908031003d20ce6108b5101b61d1c16082b1056e077400281c102ea03041008b8303d627a403c92048d7f0cbc06d86b188f211bc2e5c0c107650c86086810f113a007a154c0db006645820ffc32f2209036e1908b1b01b6319c02486bf0e8e2d440ff85cb08f211bc1d883b30d621d7c61083a9032a05cc15480048d63036c1908b1b0e8e07fc2e5813b05820434158810f069a48c4358901d03b91d7e0bd913e8d7f0434087901d165d0c8619083890e8e07fc06d85cb027611e4160810d056211bc087901d03ba20ca190c10d021e0c8435f901d161506560ca83a8812f1d7c04b481f816e031235fc0db08f211bc1d882b1058204a40ee8747027607fc06d85cb09ee15ec3058521233616e418f82b108ce48da358c4f70d7d0c8609d874703fe036c2e584f705820434158810f06420d341a99231203a07743588c770d7f15ec30585210b721afc2b646b188f211bc2e183b086431d1c0ff80db0b96043408786b1169a0c840c0881e864304340878321103f40745a04321809204ec27b874705820ac4094802703ba01cc3aa875920c21fb45808b610af6182c8cd85b9064238745a246b18d621d1c40f818105620b0409481dd117e2cac916921896570ac4160812903ba1d1c09d81ff01b6172c27b810d021e0ca400f812309c622f42b485b9165606040118c1d1906011c3738ef709ea31ea595c1810046012415448bf821a043c44e89ed172e27aa40fc74703fe036c2e5813b08f20b0408682b108de119c23a810f243a0774837881f242e048c90f9229003d207e024802309ee44540398c090eaa15ec305919b20c222fa358c74703fe036c2e581c1103e1d54830921d0d612c062fd83c68d6311e4237846708ea41bc02486b1033228048918bc71046304245fc5b906421ac670e8bec8643148408682b108ce0af423a810f0246423400f83210d6215b2419d19b0761207e3a381ff01b6172c40f8049008e011460e8a0117a5207e3a381c1004607fc06d85cb00e605ec40f8c1d17ea28043128bd301fa2eba40fc747043205ec0e081ff01b6172c09d810d021e0f1c3f49061211e142c28b901d17da207c60445cb96b22c8c6458c6f00920d4c011810d021e407460081810553453477b40db83fe036c1548b23021e0434091801f007a2ed407e8bdb2312040c65042a9821e043406d8123003e04ec16082b1057a11d427b85cb0af6182c84682a9032a07742dd85b90642451477286790c7a18b2154c60b0a660aa240fc123033222fa2e5c0db05820adc0cc90870b96081a06dc747021a043c06d8b0116362c3c5b7922b165607b428c85fb203a2c2c01581c104461ea43d39013103e20cc82f4b6f8e8e0434087901d242d22fe27b82bd08ea15ec80584e70d821adc31640db82762dbc27b874701b605cc0bd92170c4a439c5d381031849036e45f80db168a011c3a3810d021e40749158b2f16c22326039908b21a122fe06d8b5116de0d745aa83ed207e482206dcb6f01b622fc610835d184a0fb481f8ba701fa2f2a45fc0db069a2dbc292922b069622fc649835d19520fb481f88c8917f011c15882c1021e043480e81dd00461d1c15b85c303da146486882030f1a1e3c80987ab117e0d742fd917704460c0c0e08119087e2ff245fc10f021a407400281c1025a481406f803d17651ac631e862d0d621bc206dc74716de149409d82c1021a0ac4087901d06d2077491580db008e22fa06dc10f021a407427b80db117f30846188bed0bf6070452186111879036e01180730eb21fb43aa87cf0eae404c087810d203a047c8688c0903823bdc09688bf117a13d400f8cd7007a1b045de856d01b617bc8218091078e324a5b7c1ff0e8e2d645918c8b18522dbc9158cb896df011c0bd810d021e17ec0f690d10f1e1eac11181c1203a300235fc2b108ce1afa597c02700462d02483c04920ee3b620ffc90703fe2cbc58d835124562c5a597c1ff120e0d7c1ac922e920f0434087901d03fe1d1c4838b0116562c2c58d85f90382060c889835b0f0a2c7c3d582270606046425f8b34920f04340878361030e0d7c1ac8c8716a2324c0028c670bf2070488987850f56088c0f68c210246462400f8bd7007a03f45d948c9977a03f45f141ff8e8e2e8c0c38b2f03fe2d545a88603173507fe086810f203a1d1c5d18b2f119207fc4838b6f170d241e3a38ba3119207fc8bd8187165e14dc086810f17fa00143018367120e280c00f9223034945ee3a38ba3030e2cbc8bd8023246a487490381ff830e11e4237846708ea41bc19b8429008e010c0228c77183a2dfc5e9827503fd48d65d18747165e45ec086810f246a2e1c80e8bfc970f061c19b8429008632a41d68b86a46b04ec3a38b2f174645ec29b923522e6186a91acb6f021a043c306901d18292dbe0c383370852010c022921317c60eb45b7517b8bde061c5aa8b9ba2f648fc5a084ef004e48d487188190a961434287836716c22e6c20990bca46b01cc0229234a47f061c8bd810d021e048400f803b167603f491ad213167d45ee086810f203a45ea464c023119145ee5a08b4d09ab012426a510588f211bc1d84c5b80aa172261ac18322252e8e580874702760b0408682b1021e40740ee8b0b0382060c2148b2b0af62e8c3068b3497471404086810f0b76) (ReplayFast.packedGroup 6 0x2e9c35f8c4f18de2d646148b3f80461d7a35fcb4117562e9c047805f0082054c35f879321c61f6c0398023004a2d3459f8b3b07da14440568b548d7f054c5a08bab0d7e2e9c5dc80a50af6023c02f80610082005c158846717ea144483c908f00461f5c2808b4916a22da43f686030a522f7c8238e53078d2fd60a98b4117562ee4052808f00be018460e8bd321d631fc2948bdf19052ee6059808e974f2e9c645835918cd2da65ac8b3f168a2da41ac88288d7f023c0068bb900461afa5dcc08f16822eac03080a50c1a320c5fa8c4f17721d7c6144c0588de0adc15e84750c5a1b9c3864bf58a220d640a9907897bf15ec381860d0bd9036606c8cbc976b2ed41ac8bb986a6322a5dacc6f06be319a5d5cb410f352e3e28c90d102ae07cc5bd4b4180da023c585c0630189029e5c18b5118422c2c04181eb014d2c2e03991830d7d0eee7fa86e282a702940b98b8f02a62d045858b27011e01a40b98b8f02a62c2c593808f168201841dd4b0b9616313c0c28bf09617061c0c08c008777054c23c846f17560eea0a9cb8f02a605cc4198b1316462c9c0c18b0a97572e3c0b98b410a5a031c5d5818703022f6c6008503164e023c006814704a203f45da4bab971e05cc5e78c4f030a2fc42818b27011e003490080fd17552e3e0b98b8f164e2e1a5d7c28501ed2c9e01b8b26971f054c0b98b5d0a4e2e3c1548b34971f054c5ae8173171e149c60a82a989ee0aa25c7c52709ee05cc0c08c6305531b1c1544b5da42e30645f8817716252ce61cf80a2964f140c0ed814495ff1adc8c043cd86e20de421140db821a043c06d4337821a043c271801e82a7054c112c0c3011d054e23c846f0277015c59c40a7814e1d52076cfb920bd029664780ed014a030c5ae40ed964e0cdc08780a516ba00e4160813b0562077c0518389180a314c0c080ed171e010c0138aff00e61d5c3aa875920261f3c3d587ed175e31cc5dc83cd178e30b439e81eb0986054c1128223026608a416682eb037605c4241877502292f1e086810f024601a400f4bbd86d2377a5dcc5ef0c0632d466986c722892ebe09d8c05004e314c0c080ed171e010c039875520c2408483c8edf085630b428d8cc707f2333c6698277099927d6842905e82770434087901d014a2d7409d8ccb017e2e3a09dc06717be018c5c7805d164e01045d7813b185a0b0415b8bb918a608040f5817b13ea0d9c0808ca497732e3c5d7813b185a02945ae803702e6067c65a8c5303d620c4301878f0f261eac871822300e606e40128ecb04a22ee25d7cbaf164e0cde1ae8bc7194a2f7c1f68336975f48741a680a516ba00dc02e8c7306a232d40d08ef101423bb209dc47908de04ec0308c3c866f03f45dc413b814a2d7401b8121021a043c00f40ed814a02fc5ae40a5811a02945c78c1118f62ebc5938bbd066e2ebc59380a5171e02345fa8cb50276008c02380730eaa41843e78757023e11e4233808d0742018c02f8c7317be0c6428f8edd0672067c076893f0122410a5facbaf164e008c02380730eaa41843e78337014a2e3c086810f0a2642ac80e806300be31cc72b8bde866f2ebc5938023014a2bfc6028bf5196a0d7c0c284ef195230b4023916b00e60cdc6c34ca9814a2e3c046806102752fd60528b8f011a2fd463dcc2d00c2023a5facc0518222ebc593817717e930465d78b27011a30425facbaf164e011c27d802308f2119c04683a100e61d548308c7b17ea0cb263dc3691c3a31ca5ebc17700e52ebe0528b8f011a2eba052c479011a2f5c593846f014a0ecc02e813a97af029423c808d08de2f5c0478c3d80d20eca0b4c06504ea05a25ebcc2d177a02345eb8c1188f2119c1d0835306be31cc65a84fb21322fd6006813a97af020c0218c2d23061d5405381eb18a52f1e1a9835f06ba31cc65a903f19492ef60bd8c52814f1d8c0534baf80ae04ea5d3c353244d2e8e275817f0a952e7e5f1810119512e6e24482dd0dc52e5e0349086970f11e4237808f170e2ce40624b87816a023a5a0cb411832061c6144b4182f605fc6274b3980ba0eca595c0b5018922fe0f589e8913f0d4c88a4833811e20cc05a8b04908f07b48d690d08ac313dc00b82bd08ea14842b04833814a03123b0c1c50bfe088a3a3c25307ed1afe0868025165e442c59d40db89b2007a047c0db011e048c44f4321986a075e0eb8784855318442b7408f96561afc15882c1117e077441980db0e8e04ec15b82010552023c9078b39242a2d0401581c1170e30d43c287610a0200cc190807d065a0e249128b7f0066458444f850106d622f4423860d173d2e1e5c581eb1851211e2bd85b90bda231c30182150786211c6614b4197da07ac5b94b398af611e4158846f08ce13dc30585210b7217b41d98b972289023e3a382a9056e0b0410086bf056222fc0ee813b08f211bc2338b3909b2137c27188b30382023c5fa8bed16e601341db80ab0ed61e4c5cd8bed242a43646004b3981b6227e086810f113d0aa606d810d021e0aa444fc033003d0aa609d846f08f2036c41982b70582080435f8b4d117e2d043a38b4502ea2ce40f583b70af60aa415881dd08ce136444f807d217a234c5c38b591737182c8a285b90bda2e5e32587130de12e1e1ad86031d5a2d54181843f02312dbe2ee82028ff711e419787fa917f036c086810f117d)) (q (ReplayFast.packedGroup 6 0x232616e88c88cf712a433d4bb5891a46f25d5c0551ea52e9e0339188974b05f486c41498a0605221f9c03f1b3906860d083f2973f0ddc7764b8f80d23b925c5c03f1d952e0e23f83c10961169624385a496ff121c1848fd50b492dee24182d5087212bc7fb91f696ef40543a081dc96e712748044b69893a0bbc33291df06192d9625182ff0e192d8679b81011cd92d5e24d84ae96ab19441fb4b518e4637725a6c499090612ba5a4cb5716aa11ea5a2c48d09812d0642886fb04b605c259dc2b50556077a597c3b708c6130258bc21510892c4e1798990961f12bc81e86fc96170bf4668464d8c9a1bba582c203040e021472648c98912045233dc5e50cf61c22419c1150efe213c3714831887e1302417c0612159208e2ef84e69043162430c439b8602176c38542a38cf6454a0a4c03703b60522134c397073611ea133c2690546099a3fdc04710410dc61d784a506e23bb424883d123611d6e248837d1b3d1d6620986928d63143c34e854c8ac308f4099436d80aa063219ac0672425036683e8156814f029c2b080d9162e0db419a883281b303643fd436d8ac2029c1b68833014a1ac41bd87408d63029c2b08b1b16462c4c30180d9160a20cc0a980a5021e1ac45e38b0f03d643643c7839f0f56028c383c1b904451ac601c883281b3029c2b080d886db0db42b0c56100ba08922e4c0a10b6d0db61b683670ac10db6053836d1065158635880a7106220ca23cc057076507fe02a85c881b302fc41940a7814a036405381ff24620d3427b84790c161484365856c88f344140ffc82301b2029423c82c108de0adc5e38561011e018c10081ff076d1586053834d06db1d0405240a786da20c4053436d814e036419ad15d014907fe00b852509ee15ec30585ed09ce0d042b0856c814f2d040a98823066a07fc04780a70e0e010400b80a501b213dc5a6802300e61d543e7879b00c230748688c770af6182c29085b706da139a053c04118ce2f1c03180a68e0f0e24047806d0eb62c2c047804103fe0cd406c8153014a2d34383802300e61d643f6882e8eb70e24047804103fe0cd406c8153014a0da45a6802300e61d543ac87cf0fda20bc290879b00c2017c60e8bd319061d6c88e8c7e905f2c0463b41ff81b207fc0118025105e2cbc3128b3a83ff07fc417c32f10610db61b6857b0562119c6028703208d07fe04780d9065e07fc3cd805f00c201240a980730eaa418419a80490ebe10ac5e583fd06e630920ffc08f065e036405281ff0e0f005c27b857b0c161484273856d06da158623782b7057a11d433b870d223e18b21b6c47908de1c1c2f6433581b2054c052836d188215845a28b4918ae2324047882f06692d260528b4506da31042b08153213d2d160118b45169123261b6883188f211bc05f83b2866b0cd462f482f8a42318c3adc47908de2f7c383c0bb076515861a98c4486db0db42b08c4b06ba31122b0c36d069a20c40318b7b10462f1c60c804701b2054c052856118ae2e3c0f9878f21a645743838b4886db20c40318b7b10462f1c60c804701b2054c052882f18960db42b08c57220e2e3c5a48793168a1d6a417c83100ce20ba418c0d9014a4574047482f82022f3a411c00d0072023a40dc0bf011d1afe05b82008b93147c7ff40d9814a1afc06c834d0e810ee60908037003d03661dc86bf189e054c052810d021e00e41cf8741014606e40ed8c01004e17246148123178e007c637804100c201940398b8b17b61d5c3aa901320c2417c76f882309ea32e465f8c3901b11726013806d008e01cc3ab875520261f3c82f90d1098613d465c882f197a2e2c1f583ad06f50ee635f806d014a043c1dc85c90042009c1cf881a8b930ee45b086bf0b9220c446445c98d7e2d842e4883180722f1a2e4cb61077220c4086810f203a00146498c45184213bc2e4483182a601040348063188a20c461048c99842011c6228153075a20c65c1921b1061172602385c887731afc01c86bf014a0e7c5b08bc707721afc0a9810f014606e446488090f12438c0398047008602fc5bb48c9814a043c05181db03722f1c0a98bf117da180c023884700e630243aa87cf10622d421dccb610d7e054c052810f000200840138025168a2f1c301839f0e82028c1b381b903b62ff45d28bed07ea211c60688c90d460ee45a8c3ad16a12d8635f806d014a2d945b08021004e00941cf810f0146076c5d2874107da0dea40dc0a303b6206a5b0cb6916c2319a5b4c03902a62da43ab80730092010c05f8b7e96d3404c0368153014a11e4237846708ea043c1cf874101460dec1f581b903b620248378c0d00921444276807307d23fba5b2c153014a043c6208049168a01cc3ab901316ca0e7c01c80a296cb054c05281b903b620245f84b45821e2d125b0c153240d2d660dc80a29193043c4648c0896a3043c4648b72968b00840138bf111930e7c0ed80a28d7f054c0478b411756018435f8bb511922d1460e9115186123260a9808f1756018435f8b41176a23245a88023004a2d245a68b611676316c27683f516c92d46289808f0082054c03987550f9e20845a881ed20f231025a8c08f0082054c28980730eaa1f3c855825920c20adc02f846f18ee2f8c5cf88290672336c1fc86b90d2645cc38748c9811e01046278b59185232e401188c88d7f023c5d580611682) (q (ReplayFast.packedGroup 6 0x69c17c80b7201d4a4e4eb924f13b14a4614389968f5b1dd43d682d501be2f8c121847d0c5e1bc27e1cfc3132d1afe0ae86bea51f2ad40958a58a51b06b4135c2c704d60802945d219132d141e283865aa1bf17f47a0427b869a416a067c27b019d19266768db50206362a314c127003a005c07a827e846f16c432486ee819f033c3148236987b053461e90dea2a33d5c0a69150a02340443544241928609044eb528982fe3c1a805d00b20d613e4377470185e61c027d5cfab23861bba943c2e124712bee0f98f0695d7110c3664ae985960c2a52dc67907ae108a52bc6790d02166a313c52f0c4d1d160d482d30e8908ee3ce874504760722525ca4b15d6296c2c88afa9497295c2c68a4a94af2ba452b528598b62f8a8fecef723fa099a941c22905d63bdc8fe8262a5030b9c163527f81a211ea93ec5030b6d3fc62c481e08c573fc45f143d98c560f6411b521785de485a1edc3db0c5947fe11491fea4f70af4754527985be16ac396927789263fea7e1c2291f851c0624e8700a4eb08a465c527389e6404c82f5271867a0dea937c2d7182149b62d6861ca4d743d45f146338c66203291cc4932471491e26985eca14b03ac8524fc381be0b5424492471f8532e63698667197149a61778308a4cf1f1442890e8a4c3125493052658b12475a931c1a702960802930c5af0c921bb2765c2ff1d95012e24a86f30de216742d7804aa35714942734ca58c961bb22d2d1ab194a169292fc493208d49762c4849323ad496e17f867f0e3e1c328e5d1cb0ef1460e0469182a49f493c92650a585e619cc8528b72a4b3037c121525784620b1a0a3c1df006f00dc27e8146a4ab18fc7545253930a3f644eb410581be0412928c4fd03c1493e3bf884f1fb149362448be2a4971f1c77b4fe385ba12243bb8fb31fc54926114885510ae1ebc3dd874d0486099407f86a6a48f1de43bf87b1109e08fc37181290b12077a7f1c8c91fc61b8a922c03f1b91490e27c865aa48321341878be28c9f193c273523f83c6077c91bc0371de548d616681c8984b178461252318e3203ea917c2e50cae48b624986f4a45317748b34ae98b262ba2913c37d0bd60eda911c34306f53f1619e84a51f89487e2e18204a43303ac4e551d3a3a6081290bccd70dfd481e0928123040502e605c9206a42b0e0c6cf5213894e1c42380c6730e01483e2f185e909cd482690280650401481e10291f102ca007a629c6d918a548161038201240314b489e501b8922406a3f8c3170ff9100e3f88402a3cb0f6423d51df859a0c2a8e5c771020d244e489801ea383210c37151bf85fe47028cdc3830b7d462603380f88f471cb43fe41cd994a07320fac2f50f4607d28c1c5891dd54606177830aa2f7017c0794cb985e221443db8cb902e145be2218fb4a2d73f045fd5161972e0ed28aec52f0d21454e2b3861ca2270bec3918d86a10b148484250f59faa0c226a1d1131d7e43d46a15113a22605fc0c28ea4a2a344ac783514f80ae016c100513f8daa0b8c61881df08ce094c37a4ead85e23ab288ac0c3215b352478381771d91091e17182472159444e68e81791a59442e38c87fca20f14b42f6510585ba3f0a873c33f076919061eb86790c8231fa63dc59b18f6139a86ccd77030634aa862cd3b1a9205f46bb4ccf85ba333a717cd491c5e03f473b483385ba122441950ad83a60b1a851c60f0769427e7f28fc2a13301640795087a0d615bc842c5230e21420619e907f894a0ec283ec2bb03b931be2528c6e9de3428c77850778ade41ac291870aa077148c348502185ea43a2082c2dd020a3f0a804d12b02d61c2a7ffc34d0a993fd632e85c30df53fbe17f8d869ea744ac7a94fcf890a0e343714fc5a05e10927a9c7bd23aa0ed277bc2eb061131ce06a8c729de303ac33982669ddb0aec12b4ee585a21b82765c68d0e2119362d587250c993ab633391be997332e437d4e57829a0622729c4a5171d393609b81e09bc3179c81d4d9d8b5a0782637cc6f0849361e2ec8cc699b716a43794cd798322172669c33d076918562b3861499a3049c63b4ccf9f661ddc24488c90dc602342c48de29997117c8ad4b418db606c416341f5968207d2663c4a90e1d32fe38d90c4997b12243714cb9854e07c413140b9817602e265ac10d045a3f12654d1e5194b1e843bd4c938c5e1a9a647c2ff229d31fe117862c9497163c5254c7b8706161a63bc22d003d31ce317825698431a2c6104c6f88e20ec262fc0371de1316e7ea830c98af0a6c09b81a498a708bc1634c4f845e095a604cc0904ad312e1638fe10362139a618c2e3186121060328840988b04fc0f04c41835a0b8c0538fcf03b930f615381f4987304f40f04c3183be30b612382c6985318e441684d0984b179c27341e5848e0792610c68709cd30761758fd698331d4c1844c118b1a472a606c1ad1f61302615d81e48b9f173c2ea84e6980b12941db4c01835a077a2e8c5d10bae139a5fec2dd21011db6369876c86db0d441b64ba38a262e8a483c357120d1aee0c186ba831b0d440c64bf58a223fba5f6c2f522dd1ac627686b08ac313d42b04bbd89f62ef20b6c4fb02d92f8e16a907e8853060c2144bdf80a6378226ac18509a92f6e02f80f497a7011c8a8473d809a1cf25e7c2d90b492dce1798b72979712848b34bb989422d12326c2e50c99) (ReplayFast.packedGroup 6 0x40e60cf8c2b033a2c940b9829120722f749868b8b26124c3e638835319194c36148819f033a2c940b98b8b261231c4414930d198140e61458291033e0674592817320722e2a986c6b3198940e6615930918e2011c628903916b632341a992d70eaa41848c58786a0734c24638803f02423144646835320722e3402f8085003e032c5db80250ebd4c2e2fa8846a6134bc42958cbb0372011c62888470bf63232983c05f203d4c1636c86d70d1e1a441fc825926014c0e3328ce6a60341643c351ab8db61b648d552ff875a2cb297ec359009243ea97dc023004a2cf297ccc6d195629d629592f094e7418441a4a7194e629c43328a7495ab297c54a820d15a94bde62c92f58bee3122979c5f7188614ac62c52f18db61b64090850909cd4bbe0be805501b14bb60e1905ea5d701340be81eb01b136660e18d98a5d314147da52e7878216341dd52e58a26153206cc51301b14b8e2e2876ca5c316b430c52df85be3f8a8d2c2e5091e469280cc37d203148de1299236a5bb01648d152db84b21f3c76e52d780464b5a5ebc02717ad4b6602392d782f601ca3c3c51f0f0d335e66b918ca5ab127c87252d388d21302968c0a103c14b3e17086eea59b10e42594fb5891610fc7da4c0985c604dc604436580e20d920f2c2e305760792852c2292149477e10d91de98333064405514b85a2086c2c7914b23bd4b2e2d492c2a58f4b1c18452c985c21cb466d52c790721f32943c729250d4b16180870aa5871c9413551118b3a4442329c5af0ca61bd2960c0612421301660283b4a3ef0bd4587423785ce08da79ec6ab1e791586016856087b70b548fb4235846a0f6a160c2c1014e162415881e2a57f009c00241f782fe07da0b7c05502dd2c169038b04a2b30b448ac52bd80be42da51dc05514750eee24083baa57709c40e752b1864a034c00f5299859e4ac2864c18302ea3c4a755ceab219145c624d9299095d3eae20a92a29c0f12947d54df5824645c26f7c4390862294a652c43912bd2d865b08def1c0e07b46fa4b61994a2d8477f52b985d20b1a95bc98f16e626ba95ac5ad0b494ace009800d01454ac687a8114a55f34fc0bb8efca55b126c24c89d2a55711b41d952a99fca201a953c46d08ee0eda952c4a508494a8e033834aa54314cc273529f80720cb294ec439086e2b8a602cc05069509f613e842298f7139c0d88c7aa53711c423183f6a53343dc3ff529789364632828c49b05de414294ac175030234c292fc12124bd4a4e6a18c2d18a22c540bf8c1aa5230bbc3b6528f88da11dc1d8500b86be10a2069c3d501a508be117900a96ff0b645bf528d8b5648ba932cd5b1d0603f471c525f824a077a8c0c2d12301494e58a920f82022f42901c589014d45c629985989b5302546d44db9838607046dc5151862e1ce2569c45f15a52c3e24d8b0ea1933af477f81771a813aae7558d3302ea348a755c18102f63aaa84fcd210845414e196801109cd08b65e78952813f027c00f40d3845a034a824c4d32405403e019832ca017191c75443e7887210c421b8ad887bf0f9c1ef4c4b85c6312a7f8c777179d3fb67ad8f7b06b2356a7f4c2111a853f0e17190529f5745c41d84f478556095a616c24b1859397636b822b1cb9281621c843714093c7e15d82af04ad39be28085be98ef3f8463b82c69b4f3f041864ca583de07ac78f4b6183e63d1a569c4630761297678881ed1efd287e7d98806924f369c0e38ebc911339bc6a080fd1c5520e63f284b28f5b2d8469f479f88721aa23bec43108722b4a327c63f0c9d16961be80a1204d11f61db847b07a6483a233cbcf1faa477a17bc493095241243768ffb20aa0aac2f2870e84d7124c65242418efa2fb20dbc0950b2216920a9c98502a603ec3d682fb036e2754254870d05324324104928b128625c41098e76836f054c25491bf0fa637742ef85e505f61c3432e824105be22244e589d7086a20e40db424193aa1eb40a984a9237e09ac170895b04822762135c7ad02a612a46ee85df0bca27548df888912b609040dbccbd13b1054e4c289db08ce0b7c17b89d504d61eb43cf86d502a6249c23e82f9016e06b41639205040200548cb81b71dc21bc2493c26b132d1e7e16f899708fa06b47e189d888fb25c410985c522a1119e17b89d50f5a3fa44ad42f78f5a250a135c98513b60bdc7f886d505c209ac3d689d50512250c0a9846708fa1504493897088cf02dc946415388ce49940a9447d8512275a135c7ad1fe20b847d582f70512275416a894304d6287c52e812b1fda037c23e879f09ee2a4c2b780b70c55287e2a08927151e231450f80b70c56403c46282070bc632f2547c12b04323b22493c5c504263d5c8058f4e84d70b5417b82e105121b544938a59251e037c10c879f17e22a3c05b826aa01f06d465e4fe9825608647f44ff185120b544ec925301be427a7f4c3f31d9109ae13581b50c5632f624990550de118ae0b385e9040911f617080df05aa1bbc8eb862f08fa18ac122479f85c2082c0d4849323ae1bc42c4862f0f3e07223d6c7ad130932e616e87771f66232465e808d1fe11eb63d684a905f61c346ee85e50bbe0a1c1498cb905c2222492f48398c6e20e23d6c7ad130932e64cb89d71fd227623d6c9db05264a4494982e104520bcc369829313ae0b543d6866710a232e40b889710df6)))) (q (q (ReplayFast.packedGroup 6 0x2a6c59380370c32094c1fb84bf22a12f365e68b1d069e2c825e6c35306ae322254dc14915360fca5cac6270292491423284730ca21b2c1fb4a9b88ee11942d683a08c4f189c02b8539261e2c92313c53900ae14ee8398b1d06b231a202bc53b00ae11b429c8477076514ee1a681491d6914e61a6853b0c4e14e2544c1ed13ed189e0a490d68a7714ec29ec7590242142439c8c2b02920fcc628817b261114ee1af853b0c4e14f40bf81210a121ce461146278d36189c34e8bdd1931189e236812108ca1b6c23b82c50a12189c64d4a738db611dc162846d08ca0484284862707d6337434e8cd88a7b048428492f10e7214ac6118c9525e2142c29e85490bf2312229ec04710221f3c1978ba28a7705249228253172914e63ac834d02922c941f99245202a29cc29e84eb09da14e429d8b29166216b43288a1894e70484284873916224bc42958b2d08da119436d8477058a189c5998759164a2c74978850b0292491411c835b0bee2c841f58b310d3a188431c909b102615240be8b148eb3048427e91aa8e731b6c36c92a0829306440a447078c0617dc62c45078db21b5c298868e833b1b6436b86b90a0d05260ce81491622306c39c81730e0e307c611839fa5e214ac61985f908da048428484650db611dc162862718760d7c3ac8c27073e0d9c61b90150d620e2483688148eb300fc0808103179a45045d44707807e06740a48b1118361ce40cf8173065e01241a1837b1846180c2a7434398460e7c61b84ed06b201245fa881921c601cc01283ed1751052639c819d02920d0c6568149033a1ce45f3881106862c6402a8a72868705240ce8b150e722f9c40887cf174a2c1c1d68149033a2cb40ce8149162a05cc5f381ed0e7217e41a18291102a1eac3838b8a868705cc0ce87390a26052458a8be710221f3c5d28b0719c2096466090610eb22c8454d8b1906860d6c58e4343a5e209645848b33162a0b0c15c852b04062cb454481ed068629f2584c6d90dae457254dc6d700aa0d5488b878722c62cca3acc739033a05240b98513162a2f9c40887cf174a2c1c6708cc120c21d6459990eb16122a6c58c80551fb63f2254dc415075a2a2658a82c305721b5c1018b2d03da2a6c3398a8899c3055476e81ed25fe2c62660cbe710221f3c0ce8149162a1ce40b9869b17ba2cc434e86a316662c843acc75904b209e48658b088eb31b6436b8759104e2c6476a8b2c97cf06740a48b150e72144c0b986db08ee0b142368465024214245f3869b14ea2f7459884ed0d3a152c5998627195b41cc58e4bdd8db21b545ee4be78292067458a873902e62f9c53a855097cf05240ce8b150e72144c0b98a750a9213b4598839f177f2c741ad8b2094eb180c58e45078a5e104c34741498e7205242838359008e43ca283c1490f9e204439c851302e61b6436a8bbf17ca094c2838a7507ea1a6c35e8be719124be41af903497cf040c5e24be5a5e2142436d8477058a11b42328121176e13b45ca8c5d18fa32b41af86030c4e15443508ce0977f05243e788110f26438c39c851302e604841cf850925e22edc02384eb09da2e5462e8c7d199a0d7c96b83670e822d9a5dbcbb706be152c30192f2976f1b6c23b82c508da11946248c691932189c2958c9b192a1a742fc85488293011c39c817302920d7c1ac8ba398922e948688c9518d20eb45c24b9589da32621cfc6d90daa094c361850682931ce40b986db08ee1b64162846d08ca1b54090850902920e7c0c6862718c21ac462e82530a0e1af4632418d873e4bc40238c43031a29d462e418d89da1ac4630852918b206346244a7587ea0fac5d6810318990e7e9788047102241841cf8c590a5620d4621439f97a62df440c90e3008e01cc01180bf1695052602387390a26067c0b990d1073e3254301814904a6094466c8bbf09da00941f4c54b07d24b620a4c04721a22e945ca85090a2642ac12c86db08ee0b1423684650dae04845db8cdd0c4e31e45e092d716c605246648ba3102241843c380eb17ca017c53a4bc18eaa438c83088190f0e15441fc869b0d252ede02390d1174a2e5497886d90daa1974875853517ca018c53a8b6325ae438c40c86b10aa2336434d850694eb011c0a48085199240745d180cb10322efc87190b2873f1ce45d292f102e6144c02390ab0db21b542948bb720564b5c5e08be714ea1ac41cf8e9b02922d4c6608b669d371b6436a8c91199a33063018e9b0a0d0e7e28486db0daa094c09b8ccd16ce0e7c2df4be78e7205cc02390fb176d2f0602392d704b22e7464d8b6b0c0601cc0128bc104a205240408ba3102241843c383f901d64c1c5f34bb7a5e214a42958ba50db21b545c08c8118d243ac3018bd5176e438c40c86b10aa231f434d8bdd84a6141a5dbc05f008e4b5c0398b4f004a02147cf8bb094eb17fc5d1475f862e1a5a39cd30d2072067c0ce8b251856011c62881730db21b5c6468a750e7232ec1d68c7120b61d7c12c8023004a209c5ad8bb71982021412f8fa517b91ce636a86d70a3207b486885fb22ee1e3c18187ed079612ac39c8cc494eb11dc23692a714ea0eca986c19f033a2c94986930f033e30ac0ce8b2502e6119423993091716094c141825122360fda986c19f18560674592817317ba4c446389309171609449865311833e0674592835719460fb4986c0fd176d) (ReplayFast.packedGroup 6 0x100467350fb85a249a2879c4a30e11435e1679268a1970bfc38750b9887247da5f6c49b17d942ce21c8e1c9bef0bd49714afb9bee2bec7ab44ad8ace186a150c4ad054141e638c8ddca0e702dc10250718aca186a79dc1c703823cea3a5c74b0dc541b601b800503863122812c2c3204941760029295255d34d60c08175030634d281ecec9206b3bd40be8eb6a0570bcc3b64e1d9c3a0f6a304c2130c11409601b81de9fef0b948cf41b785b206da7f7c2d118213f963bb83da9fb70c0c08c4fd79fe220027eac7151fdd3f262d592769f4b037c08346ef85ce16ac3774f9f8e32054a798c5ab18012ff60d4820f17f93b5e1778ed69ddb176430c4ed78596499c9344ed59faa044a767c2d11ded38767fb84b29b830bd48b84da3832e44f2670c2ef161d12b681e84ac98fb123c25187170981307e8308ed8885300dc6038cb719922d7c2148c5497cf127c2124be59e623ae40e38da297bb0be48384bd589e64bb25e0c48f1777127c2604bb18a2e2ec25dbc1c11b8120e641c884c976301540f6918721a12ea612c8690972b0a3408c4b8185c604dc7768fd294eb29d48824b3fa5522f3a599c49709612c9e10a90248f8712243e18b9a960303548824a9b85ba2a263bb8fb31f9e232253acfe5173529ce360865a8def36d400281c11e6d09be13786f68aff15ec2bf82068b2b134c26d85ba8993180439e84c90b29016e02d91a29477010c1af807293eb012401389f4943313bc2a5475f85b6163c24086e28eb31aac27f86e7217119d60e0802b071a04c482e92248a7b185c0f08a428a6b071498541d789ea07040eb90328a17142c4a2853f128d142e2a1854513b90ec6277818317e905262bd92470b6d00de01b8149248a1424232847304a63e7a02bc681084500de0748c9f029200fc23b846d006e015c1ba813b00fd0e7e16e8fd71735015e01b85090292119423980568687310c63083fb1899063602a911680af41147cf40378a12052402b8559031a0d0c29e92f10a1600dc6388bb10a42149c0128c4318f23b5460f4343831a05242848559248a094c02b92f10a160fcc0dc80370db61b64090834318fa2ec427680251886061c30183e9176e307c40a908d0f5631e4111922101fa07a45c08bd504ea47521a1c1210a121ce429b818d029249147d28343073e306a1a1d2f10a561c1c0a49245031a048428487390a6e3e9412980570762142c1f981b9006e011c5dd807321c620645f2854b0aa213b4539884718b906360a4924504a6015c1f981b925e2142401b812116322cc43ac87390a562c545928b110e0e2cb475a817d19c21baa02bc32f0db61b642848b9500ad03a625f875e80af4bc402b80e9162a29d42fd8b250a422cb2074c057076200dc0a480e90c0617ec0c68cc918663f245938b3f0685063697880370292148465b8c2b164e2cfc5ad40e980ae17bc1d892f10a160524922803718aa2c9c5f38b4b0712008c0748c511f4a41e2074cc1b0bde1b5436b8c651dae1b1c255873480af4bc401b80e9031a015c6288c1b1c3a18943eb8bad0fda040c1e38c4d071214d202bc03725e203a40c683b10a16052402b8521196e30ac593817b151241e202bc04925e2142c01b8057185630cc84787d70c4a1fb45d48b0102060e24613853586e6405202bc3b125e214240a483f3006e1b6c36c812102f619d46648cbb164e148c1a18cdd004628ec02b90150b5a280a0c6c32f14322c92074c03701d2063458a8b11165a05f433a418d8a6e0cbc97885350762052492280370dae01247d2818d166601cc0118343164e2a6c62a4b338eaa4b6c5e04343969619d45b1418d876205246178c33164e227c5a340e98a6e0ec49788149248a14a40748fa5031a30bc60d8c3b164e2a244838343184d06360a492450a6e3e94024832f076200dc5dd8b3324360632599c049006e2ccc96c4bbb8a1205240128a89164e15645dd4b33806e40aa544c5090292156497d40e9a5e214a40a49245006e2c545888b3302fa094c59880e90d610ec6978850b0a1200dc0a4847708da04842c48bdd1fb640d45928b150bfa13ac5448b19076214b4588817d1d9d2a2658a8b2505860ae439c852b1622185c596820302fa2a2281ac14907e6162416182b303c640d423b846d017a0eca5b8cb7916e2097c5ce503582920fcc1b580a120293f6e81a92f09f9331640bd8c3297bb2f74036858925e23f6c29e8a1906f63f2281cc04702f64c2a81ac75914313f6e5ee806d0b124bc429b8fc9067e0dea7e4c509029211dc2328473202a0e8491b855922513e7e2ac83f697bb05247cf83f30b120b0c15981e306ce02fc5ee4fa580da0b0c16282b9030e4a4a7cfc58902920fcc23b8465202a02841d043e982fe144c30183e89dab07b4660447988ee11b423c436f80ba0dbc03f4eb58d3a1a8c599819d16413a6e363856e99c307a40f68b97162133060bd804722064b62656c69d0d46326c0ce8c8898db1b2439b4be78db61b5493e4bdd88ee4aaa5e6c04f10692866290928e80af2f3402b8a18979b1554273444f889e112c50a4b95a11a4a3a54dc67519911d7e364875e8c4f1b6436b853104ee1a422acc03b226d14e6662869d19c9015e2ac84e6806f0d3480a803700ae14e41f68bcd163231a41ae8c6c806f189c27e834d0292119436a86d708e62e542ba85730a42)) (q (ReplayFast.packedGroup 6 0x13e60b9803706ba13e46178c0703da1464023910317ad13e627c84fb235513e601b88bd11a6070c0f68bee87ff068c0b980370dae313460d8c4917e6316458a8c550a32011c1ae80270af213cc2f9910916fa018c77183f907fe2fe463085070cbe1a6434f866718ba243c27c91aa8d33242c1b68ada8cbf047c85588e9157e2af43c6865f1019141e0d18b15008e05cc36c86d504b20a0c85592430f2231743fb91a687ff483c626436d8abe46aa199c1c3207109ce01b8c1b17e605dc58a40ad80b61b1c36a86d7251e183c056416f806e302c0e18cc881f31b1c30880ad862e1cda02dc0f902e602b46628037182e016c0b68527187e05660ba8c6480b70ffc64280ad198a03e40b984fb224e339c02d8bc5006e305c36d86d908da11cc659842307f6056448184e70a4e30fc0bb8b370066438407f8bea82b332cc1ff91a3190903e60568cc507fe3214236847301f2056435b86cb04e6108c659869906ae2cdc0d1803321c1056607c83ff190a056435783ff190a02b466280f90a0e02b466283ff190a03e427d846d0dae11cc8938ce706da2fac2168401142505660568cc507fe11b423981590a4640ec0b78279084a0ccc0b6415981f20ffc642846d08e60564211842d06660db68dc836c86670ffc64280f9015a141c662415999ce056407c80ad198a0ffc642833317d61a6465986b103462cdc07e91868d630ffc64280ad198a03e40ac8ce706661a6465982b9057e283c33389fb04fe149c0b6469997d6339c15c82bf06ae486c59b8c3f04fe068c12f89fa8667056407c80ad198a0ffc6428a01187e1a6450786671dba1e3480983330d5f468c6594333806e0ccc60b4699815a33141ff8c850a0f068c1b6cb3706a6327a0acc0ad198a0ffc6428037182e0fe40ac8c3f02de339c1fd867319663b743c6901306670fac1f68ce50ac22f120b7c6d90dae148c347415987f22804283913681f30ffc64280ad198a03e413986db0db21b5c0ac8cdf0a4213ec273816f121d09ce35b86cb19ce0fec659416f87f21b6436b868f2606242a0acc3ff0b864a3a07cc3ff251e02b466283ff190a1b6c36c852101f2229490940f9806e305c0cc81a3187e2cdc6328787004e1f743ae92d8815b0ffc6428037182e13bc1398cb306aa02b467383fb0d421b0c19940ad806e305c0568179030a30fc8da8b36815b056466f83ff190a09cc65980ad0c4e30fc1ff8c8502b2337c01b8c1709de0db2056c3550a2200dc60b84ef0d361abc2a68ce51026204480990610ac202b476f8bc517d62e84065827900be05bc07c8c3f07f246d49198b3682b30ffc642827319660d542888037182e1b6423686d708e6056461f852d0d62214c13b91b50d5e1a6459b8ce507f20614919800710751ac636d83ff190a09cc6598159187e14b409183550a6e11b42398ce708460fec3508ad90c9e1b320acc355006e305c277817900aa0564673923b000e445a0acc055006e305c0bc83550a2213bc29493050d364b940ac881104b241848cf427387fe321456282728a7307b4510427384e61ae43138c3f0d8600dc60b84ef07fe3214982852919be0db61b68c9e84e70ffc6428273166e0d6401b8c1719ce1b0c277853725fa42fc1f5853884e7339c361882904e6065c13a90cf21c109ce1ff8c85187e1b0c8498059006e305c277853707d6339429c86b102de204c065901304e62f12849c3ff158a3212414cce707fe32145f5815b187e20a4562c351193d1b0e01b8ac5182d0ffe01b8c1707fe1b0c6628ac583063192361c3ff00b605cc29290db08ca11cc0b683f687ff0ffc65986c3198a149481f83ed02da2fac5e281a301fa2cda361c3ff196647546738037182e14dc277850f158a2f1413990131026327c1f585390a92180c6324273806e305c01686d90daa04cc2b0823919ca1b0c1394ac587fe0fb4659490583da0c821ffc9050a4a331491291d5120a14cc29283ff006e305c66284ef246e339a1ffcce7198a1a8461f842f08da0ae415f847317d6109c13f83ff04be2b1407f92210d99241621791d519ce00dc60b846d08e6241466284ef212648ec40887cf248e2fac21390eb171e30fa923d1d519ce24146628037182e13bc8499237a47620443e78813202648dc59b8037182e339c66284ef2476204c8098027026608e408190f9178948de01b8c170d2a30fc6328ba5186a2e8405e8b6ca12724149128cc4920b10bc8ea86db0db211b423984fb2126139c829834b1772109c48292372276068c64f835d166d48de00e80f3051610dc4554905803a2294482843912160a2c07951d5833a2fe46598beb23aa331435b913b0346040459b51d5833a32cc8ea922586b6327a8ead225166e46d461f8037182e05e4277923725ca204c80991d518c948de5fc8beb033a32cc3518ce501fe4882912cbf917d606740808cb2a4430fd45e2503b8db21b5c81d51d5986a475290dc1230db61b641aa8cc50a4e484e27d84e6a3ab030c5b651a3869e327a8cfc5290db21b5c413869907f20ce41aa86b71989461e1f68bc480b731940b98037182e06040ba8b3700b630fa8bbc2fb2425372601f83f31bc63722190c18303820c82636c6d50dae31b20e5c12b0395027e04d809ea2c7140c3c550cd801e43328aec2cf1ded45463fe928d0e754506241904d96ae413486b513797d6) (q (ReplayFast.packedGroup 6 0x17bc4aa81c317224bac61740bd88ee119436a83ad017a185c1d083330852290c51f858d14890f1e09d80010cbe11dc23683b3017a0ccc4aa43b188f200020b7c18302ea30aa09dc00108ee11b409d805b015a00040b7847708da172a0b7c03300fe03e432f82c3057205cc0cb816f191a32dc61581c30c020db41d686171976080c29c436d991a32dc30084f3038630ac5c681eb009a088c3d487a720261d8c890905e82df065c0b7822798460d6c0748c2682df03e40cb81730cbe1b6c16182b90dae0afc0b78201254e14ac85e85ed0bde089c1b681eb170a0d6c5c486c9033a0fac20a8b9d173209fc5b8869d146d0db636d86d91166139c282836d170a2e641ad8b890d920674511869d17390db68d68ba4844f141c0e1835b01d2329a0dfc47708da119423981eb172505be16182b9075a185c10180bd02de1c1c2ff8c9082df11dc23283a10666293451081ed199232541c68b6281f300cc32f803708ee11b42328473000a1ad46018c0709d606fc837805d01f20d6c5ff86c9033a0fac03f8c13181e05cc0cb850f0d3a2fbc2a488110f9e1cf48758b7517920eb405b911b0c2e0a1c56a40f988e611dc01b846d08ca300c0df906f00ba301c27580050d6a0b0c15c807f032e2fbc9758b75075a03e430b816f040607b453d41bf806e06fc0b9817d1df22fba0dfc037000a0d4460384eb17ea20448308bcd16ea03e405e833281f300dc603800508ee119405e83a116860e3451f40018cbe02b402d803701f206fc1138001000a1ad46018c07161a2fdc0c38049192e00842a74001806e1b5c1b6853b0306291c4f581a50762204c408901320c220240008027106a2c621d8c1830762324463485ff0a2228621d8c1830c060ec42a88a190d36198c3138c8086db323465b8b2518e213cc0c0835313e9089e32f86db0daa14042dc860d251d06fe32f80370db61b540df85010e8216e42f7860d044e00146018b0d17ee2d0c6058187113d089e0e08b5b160613545a741bf806e141c0df8227180e32dc63a860309a9089e0df8333007200dc0e1860118062fdc0c380490a9d03e6056805b006e0db411381bf01f2300c0e18cb6837f00dc58681c3165103e602d80ad06da089c283860301f200dc0c3835f078e301c2778027037e0fa461784c9017e0d7c5018c2f006e301c01384ef00b61b6c16186d7254e2e448838a3b062e03a4585875721c62b346538abb2026206491d9283026513262998b8f00d211b423984c90c2d0ffe0748426878f141c1af81870c0600dc27581c3078e06945f78a0325d6185c1d68b74878f141c01b86d5024601a429987390a0a303c1e3869b0d3a189c60943c78aa220543f683c70b262b745038ae110560ffa283d06d1921089e1b6832f006e089c29e800519222c740c184ef004e17fc404878120261f3c40986991846048c39c8505193232b42a4850f0a0d14f611380370cbe0db429e8b0d0306180c34b8063075a185c52189f106b60694590853318da02dc14390068d2f089c01b865f06da14f458681830d5e2e3c29980690d2d1abe583803705860ae40d28201117e2c4234bd2a70db61b64846850516623ad435790070d2e2e5a357c037161a060c30181e910561bac52f835b0d922c8234bc46d08e60a2c13b8275050e1a5c25f84268a7b180c01b846d08e60d7c0c389eb1486069430b8069171e14cc264c5dd200e03a413b8275084d089e07c836d006e300c6468cb7164a18042798181004e417c3c087850f121f3c40e87ab0fda438c1138223060607a4357838922ca32ec1d6852b171a13241e48c2b095601a45cb853d200d1abe01c832d09a61abc05f8b8c8d5f07a401b8c03004e060402181eb00e630ac1ae8069171e2e5c8038ca3087e14f6145869681f30db432f847708ca0e8419980f9191a32dc5ad8601071a2934915861681f30db4199846508ee0e8432f803701f21abc0c1853d16522c0c1c686b113da23042828739034914f6301835f0a791ac6301833308ca11dc1d080370a7a0d7c1ad8b2916622c841c68eb50d92293a357c037180e2c345a1838d06be28fa199c0370d5e0ccc60346af838607045af453da45614f207cc32f006e00146488b1d16a613cc0c185ff186a0c843c0901303d21f3c40986991846048c0348533172e401c39c828b0a0a03e464c850f21391a660238ba286db197c01b86db0db21b5428087410b7216fc2f7860d1bea069434c836d000a2d4c64a890518450db616182b904061abc0be836c8d5f00dc5888bef1866402c5a3436d806e144c357836d161a302c5a1835f03da008c660436d89de07041b68b028d5f27ac4f4835f03da2cb234cc03718062c945ad8cbb185634d40e090748cbf00dc16182b303ba1d04812450799361acc07c447980ba11e227cc0e917fd0ffe145900686db0d7c01383e881f3326c3138c22815b016c36380ad033215d407c92c108ee11b48d44333838a2d0a07cc05b015a066436385750c1e4a9a056c05b0db60b0c15c86d7015a03e429283ad0c1e08042f640f98d8e44ec07486c7006e0b0c15982b90daa1b5c0d180f90406077c1ff8333165a32ac64a8cc902de0d7430088bd06da290a199c0370a0e13e45ff8c2716420ccc6534507806e00146118c91038607b42fa850689f300dc2fd84f916222c3459481ed0386141e51088b306d9) (ReplayFast.packedGroup 6 0x1982331c727078d198600e801101ca1c9c247864b0cbf4b4c1fb4633891e2d142d4915a8c4f0b549354587919622d431b88cc88c7128c8f0445f922224644798b6912390abe2cb84630e1e117c2358ffb055e161a231c2ab056a3fec23185868b97308481845c7821a043c00f881b23f1081e103878b04010b0e01b82c3204a07743068b048aa30bb4233c20d08cd06d60da91108a9f170c3b6454d841a211229ec5eb215114ee21884ae8a730994386450d8d121a14273450788622d3227cc08d1fa513ae17784e9a1d21d4486b44d585a24552264c33d254911e60d6900104023f7c8b181dc88ef0b3c76a90d688cb0f44863442985de0ffe16583e9891249aa1e3c48f23410ec63bb8fb3220a3f3437043a98946123c38682650e1d07662f2882281db009c0bb804701da42aa0e9c1d303b20b1a1b7c48b098211a41a1d0f907ed0cce29186b70ad90c1e81790c6857f05ec8684085810a00d40a042658a523fec2bd904684bb19fc5b2425b8af614ac273422389124a64111839e844f23245cd8223811a16245da41e7893e079a110c4a90706177c1db41f7806601741b5834b0eb60cb20f8c50f09da42720dfc48109361d2a06cc0bf01b106ae1688c1d1dc906761688c1d17f50556426830f07b504ee42e87531ded03a6074813b14521634516413b8b26163c55740e9956228bc2c88ab681b300dc1998bf31696071c62a402f805e1702056c6110b7101a6013890680b7011c5eb4009806e060c0be8bee800300dc000813b001213bc5f94009833a016c0008069015a03a4004813b044206fc60d8259006e1b3c06c81ab1026204480987cf20c21fec178831702aa304c0138133101208e411487450f720a5c13281010d9232ba0aac0370dae1acc0aa869307f21e1c5fb80271bd106ae28992f70a95036609d800100d202b4004819d044206fc60d80d9006e1b5c0d5881325ca199c0fb41ab844607c409d800100d2306c289811f202606ac406422380d202b4004813b033a088406c8037034a229a0f8c05b000201a405680e9001204ec0ce8221037e306c12d825d0a261b3c36a86d70c421984336854d15c62b9450488110d7a0a4c3e78cd9159e1fec0f882d120d20c1a0d5c05b000201a405680e9001204ec0ce8221037e306c06c80370dae06ac0fbc1a5141106ae28980370d9e199c2a6881110321f3c87187fb0b8e06ac64a8c0b004e04cc4048a3b05a607da110c03702fe06145f741bf80b602b4000806901d231640ce813b0012000401b81bf00d2000460d41bf808e2fcc28690ab0f9e204497a8a18833b03640008b1482ab1acc58440d98276002402d80ad000201a407480c1006e306c6248bf318b22df438384ef02f207cc02680d8827700040568c50801302b40008c51000202b409d800918920d6c62640098012067463083eb0d3a317209dc069000202b402d80e9006e306c6248bf30a2605e4383835b09de1524626881307d6404c62e856107da2eb2074cc51189203a41ad822081d3314401b8bf3183605e462486d9027605540df8c4304464c041fc8edb01d20d0a111cc51189204ec0aa86d90dae09644138c610d4208860748c4c837f00dc5f98c1b02f2144c36d82c30db20ae436b83ad0a5608045be85ed009a17bc0748a19189a204435087cf18c22ea48554155937204ee628803717e613bc60d81790a26170c34d86bd0d66153462e8c611026204480987cf0ac243ac5d68bd1027600bc96e82910b8104ee40c90e310221f3c409901318a200dc5f984ef183605e436786d5162a069401387fb140e28ec404813303520b6c0fb40bd977e0d7c1b08c8880d30004056805b017a3144074813b0db21b6c84684e9189a01a41d48e0f032e09d492940699892313423b846d16fa055403483b282ab0d6c01b8bf302e6065c58a80271476438c40c855124761a6c3138c608277312436c86db211a17f42808c54817b000405680bd25ee314205ec05b015a000405e40f9943e1f1a05ed28f006e2fcc08e8c5918a2143427780bd02461b5439c806902e6065c50c8b151026404c01381330a0a140462e8c550c2e15e456e89090c6501a60348b8f08da11cc7fc912307fd02f66288c4900120d7c1ad8b15189a00cc0cb836e80133144624835118850006056805b0db61b5432f8001006602f42c485010e8240dc2dc83890bde183409d80f9006e0b0c23b82b308da0ae423282bf08e6080c0048b5b16862d1c5a98b63037e07b41ad8b490d9206741f583ed16d6095c5b38b3d0d3a08f4535400985860ae41018037076200240028c0306b613e2004c16f005607040aa8c2b03da211c1118009012e1ea20aac6d5044e30d43c287ab0f021f3c28681c103da28940aa822105d60e7a1d8c037197632546058c33030613bc1ad8351186a144c6558c79202606741f5881319ba427466c41bf96b62d4c1a88b4e827702b405e874100b61b6c32f86d50a0216e43068001006603e409d82c30572080c06081bf12d50db62449298837f07bc0df8b78862b400c14185c0827700dc65d8c9518162d8c6198c35202e1aea07cc1971df102f6000803307620c5409d805b015a000407c865f05860ae405e81e9040608041d689550a0e070c65b8c75185e13bc30192ee817b02b402d800101f205bc09d865f0db61b5c1e380bd254e0db429584ef0bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21941e68125024e048443186bf0daa0b9c383925f03ba22042c4808d090e029c95c92988d7f0b3c0908125112a1b0c43886b985fa1afa1e6c2cf024208744468791079a225435c8cb91f51209e05f81dc8b93138c26c8125024207742e4925e904708543fd8914903b009c09a47fb890e4a623b1c1230ec61fdc78381791e9d1fde0ba81831e491ea626f84d91d351ce639c80ac8f4f16ac92f479185ce3cc23c5c4710746108a3c3c12302424452183c33d060d1e1612a82968de74694330466f859e121c08945c7823624a2274c11b1fb509363bb88010a0d046e08d843f09d2046c1268661050a198424f801709160f44328916f2006109a126c11b09b2004400e84e50cde046c44a86f305da0ba400880170d721b5c1268fe10b8e21a2379c2cf061209b43e3862f0eee1bca358c62f0f0913a627486b309164682274c89502361364008801d09ca19bc1678127024213a4346824d0f160c2413687c70c5e1ddc580825689d32264274824d849a093c7da466f8cb603947da41598e3a082208dc11b112a19bc35887210dd21ac416781270242056443482ed04da0c243e3862f0eee441406a8f471b0d1ac63c3815989120b3c358884f02b21b82358c77f0d6244123c3c12502421e44464808d1fa21e1a3c8c77f109e2e6c2c4812502423ec43c3c88d10ca1a3e10d8da70ff119be314811a8cd71c7425191928c531c7434c44e985de13a208dc11b0cc20a1416788850d72226418487c510a22dcc43844e9859e049c090848904da31cc23b411b859e046c3c3889905de13a4430892d1242127421490d7073e09b43e284f110a21bfc8c685790cde19ac61444e991320bbc31484e9124518a644c82ef09ca137c34782cf0246049c090848909d609b423b862f0c6e03544728257055618a23c3c899059e049c09082ef21ae1f143e388510eee3ecc3c390e912460e7c136910511923f642c4862f01aa02344728257176a0b8c488809511851e1e4908b7311d91ba625191e28d9f197486344658cfa1192101ce7704be3d620cec19d04062242136d16b061106763c3862f015a1364272869b04da196c141819d10e9161e21c8fb6833b22540ce887088c710e48a0426d8f0e02b4008801d0d9e09b42c3828302320394432886d110a037c76b843511321c5c23183eb1c55161e3c3869b015a1e42136c0ad02321abc3c386570d9e02b43c3869b02321c5c35c84bf0e561ba424f848f0daa18bc0918125002e04842c3829706120f443e4874d0f4e0694061808f1fc209b423d47a78d3614dc8a286a50cba079a3c8c657052d1e2e17588708f0f1b3c4328203112202b408c87870f161f243a6848b09be005c00e879101ea221421a84eb1132128c260844b10f60d2c2318f411cee3cd41a884010d51118e10d820d08c51e4624f88308f170b34184830d05da1ae410d846390d2118c4464787859a12f425f87870f8e0c2418686b904361c8444647878eee3ecc5e788810f0e22545cd91051192162406a808d22851e1e5e788810daa1c5c44c84eb110a1d6c158919d014d1abe21f86ae84db09b495d478581aa3ed2379cb011f691b3e056887484070a44101458785960b3445a447387b62382236c6a7107a0c321e6c301024604945b74273861220f43544203815a198408c40ad862202b20ddc5c315f607bc0f68df082df0f741ce4159912218dc43640d988964682056c6f3015a0c5c00881210036305c63281c103862db459c8cd4815b02b426c84e50de61b5406c865b09c6161c62e8ce502b21ccc2dc88c7199a180464c4159824202b426c84e50de61b5406c865b0b0e303c62e8123186e05d444e88cb119a1b5c46788b5118a120424d87d110860a1c4288fc7116d03663798293062e03640ac889c81b31bcc18b80ad0cc20a4c14480d902b3048c0908c3f02b2305a06cc6cf0daa1b5c09088a1115e22c445588a305ae120411482f3182e31940dd81c302e24702056c28f051a1e1426f84d90ae615bc379846d0dae11cc09184e505021a440b78787015a232c49788ed0ce6248406c83cd04e5036609181250416236410082030c1603623c3c123024231846098175187502b637980ad0dae2262056c4e50dae137c34884d90ade048c0908787015a30fc0ba8c16815b1b5427184d902460494090860f015a080c3c58c0b17de304c0f6866711a11e2e0918175187630bc33381c3116d1e1e26f8123224a09ca3c2c28d0de60a3c004816f850222b445184e50dae137c34888b10cce0c5c6734009824604840048c5117e605e460d400982460484004816f18051bce09281270f0a0b8416380a70b12004400d8017011e028c18b86f28f0b1e140928017024e0c4c3c347898dfe17cc2584787844a0b1a3c2c313062e1e1426c8123024a13940938121058e2d743c38863034a0a34539812118c6305467181c30b0d1e1e14988628f0b029c1898fe08ec7048c090903c8ea3048c0908eef1e4605d47a5474b891249045cd4739824a049c16f925f24060b1a383c5b505ce497a375c8dd11f249bc47946b589421ad2361ccb92495089e3bb8fb3044d1af600090188d7711348d046b985de226235ac72f0981198633086b181be21b2330c1170cc221b443a82d5112a10a488288990eee1c7412e87c71dee21c2357c48b17751a662518697891611342604661889a) (ReplayFast.packedGroup 6 0x2e7a3b1c305022914e617d82e1092a14e23a8c7cd0fca1f1442882ef093612043c488a68e731c7487944d58b1a13520c9c4a1225d00c60c980308e0f13fc2be801e8de7060c099400980122232100c00904011afe004887a8a73002429c46618012208a32ac0091051193e004882a8ba300244184085801202122e5c0090b95096e004825a83b300240ec450d80121432132c00904c90ea600483a8813f002404f4141801205022e7c0092355172600492b08b730024422459b801232f223ec00908f90bde00482f68b33002432744e78012295a025c0090095138e0048c2489bf00242e744d98012308222fc00923290a8e00482a2833b00242cd414580121742093c0090b3104960048654824700248af41218012443208dc00921d902b6004905480a30024823401f8012139a00ec009003d006e0e98144802f014488e4011807e2202004c009023200440ce801d02e61ea439584df0552048409280090d8e0a747d884d90ae6117c08d831f003500462e4819d00221cac004811b10e9004600e817300121724330829d015a0494093845f002e004409081231a8601fc0ce80c3011e397439b922f0012198400e8173053a1afc27184d9063e16ea093c01d02e60024330829d08be138c26c82e305ca046c2dc88bb11f223f42c781268cc302b414286608d7f04940908fd08b93002408c445f8012117a093c01d024604843a88ec102f23c0a056c01d02e6002414d80ad001222dc08c40ad90ea00260ce801d02e6137c05682df024e497c154800889cb1ff414e4473830234ea1e6c17b1a5506760ce80ad0372230400e83cd0f0d06760ce845f803a0f3410b88748037138c26c8011003616fc05188b1117622f46d5442581fe040c687419d803a05cc0918011002e04843b190ad06ee01fa00ec01d062e00744658c65024f0c4439c401d823204840928863033a007417381dd24be1bcc23981230022005c06181a509ca12fc25c86e7024e3ed41e89145062a1092093c01d09ca1c5c0908863024604940ce82e703ba1c1c06181a50a6e1bcc08b812724be162405386bf05d2023446588990ff6117a272c863033a0074090812505ce0774379847309be136409180c3034a03642b6401d822e136427285c90cc2196c465811b11fa23744628011003a039406f8e2c8b93218c0ce85c9024204947d885ad09b20044463832c8b93172408b88ac8b93218c0ce82e30b9122b608d88ac9197218c0ce81b90799226647f88fb113223d2463c123024215a490548c591f618dc46e48ad91fa198445688dc91870c2c65c87c6918304940909191015922fe8f688bf1e4605dc6b848bf830a05e469b48bd91fa164c47948b78de6046a237c2b708de1c3a45ac09519522f3a459c58d073d22c645d809511e5135624284d4915f21445f648ada49e23ea455c48b08961302454c5c321ed229e24084d486570f4421f842684fb42ec19580da817302e42ee88a5094a02dc1e88443040a229c8cb827d21c9229e10284430d06031c87748a587a2110c252834700ad228e24586b48177057c05d82048173159c2ee80b90d66186a05cc4a501720e0c8d440b9894a110c87783d108460d2445185dd003a004405c80f291470f44252844308460d1c2b3864f0d9a0a4c397811884fb465c13e48a1a25605ac384489d8c3615ec30e48998cca43a421a90108ab314242ac489580660dd477c489189a60cb2446c4930c961c9496185a30b2e1bc436682ad0aa63aa4273488587a64062440c2531de500c60188ef890f704348af82c088f3126c90b424d849a0f6a100c2fd035a08040b286d505ce11e48af810d24ad11e617386d505fa06b4160902908f121c6167904e8f173cec6d240b985fa02e2235c46b0f15074e01b81d28c671cac319486d806e373206cc48b01b10afe02382be855f1c5415741e7887e079a2e0c0350b81194e24a865284bb1c7412e486985664092432c0371619218601b8bf284770b4c11d485385e230f20fac6d303e902e690380b8908b173c63d483d859647fa123c037048d20d601b8c2c90631d6c3cd810f021a0d24194801e9057129c286870c9053129c411c2e105f614e23d3c3d10882132229cc7190a7241e2375c4a52451171e38a8cda84130bec38f820889d3306425743a98e2e0ea2239c2e70f4d0fa60508d9c879b21940928127079a0b7c92f8589014e0fa418886be837706ec70881eb1e550fa644a812502420b7c0ee808d24be162441943cd90ca0f3492f82e709d204840f0808d24be0b9c47e88c90efe213c0928fb101421bac43684890fa223ec65c88010cc223dc27184df09b2139428388f507a2110c82985650c3a1acc86343cd879a219409281210b1221d42e382ab05d20774046847307d21c1c41187fb11a911ce092812103ba02342c485ab0b5a1fec23945c78b12029c09281270d7e171c1f446bf8daa4a021f4c5c905920b8c43686bf05da08541f4892a8d7f046c46d88d702aa2e6a2e3c589024a04842d585ad023611cc2e388db11ae20cc5cd808d109a077418782e31051171e2d58125059e0bb410886bf0b8e22bc3fd8309011a1f1c7e9877710530f6c43646bf85da16241cf4473824a046c0088017003a006c48d88d5122620cc5cd8211011a2134454830f1fa611ca1e6c3cd10ca048c092812110ea0b7c4138bdc879b)) (q (ReplayFast.packedGroup 6 0x21f6000876690ef0bfc3908d8690cf294c59f8ae690c7170c8154829863e114c94d445d8e3611723e0c7f91f82477a118c19d04611d4617383a88cf7164c45a465588aa116c9178589071d090617782150481176616e83bb20a217d4948445d9caa176433b867b033a16e42ae861287bf23248c18b9a82770b4409d8fc687231d448c0431d9fae2e0a18dc44d11450a7e3ba87ff108623247e784b08243048432a829f1116219c21c8828853f0a7c44d888b09060c7418d83df112e1b446f584990dae221c889888f05ee220c1c8886287bf222c241831d0636117432a83df0c66125c6f54655853e226a22ec29f11164a1c22e843912611176249888b0caa219a090c12102310f7e249871911320fac658429f853e222c241831d06361b4c24d8deb0872224a14fc88b09060c7418d86d3093637ac21b845d0efe2f8c1ef887d1116120c22e877f053e045443b849b063a0c6c8fa880109621b4c3e0884d250e0c7c45c828111ce3f3c47148b99116120c22e877f053e0454179849b063a0c6c8fa880109621b4c3e0884d11de3f3c47543df9116120c18e831b0da6126c6f5843710ee47d440084b10f82213442a86ff07be22e448492870be62e6c48648b987be22ec18e831b111647d442a849b0dfe120c36988010a0e21dc25887c1109a22e42f98b9b117a4a1c49248bd9116120c18e831b23ea1b4c24d8deb085e215443948b9863e245a1efc8bb063a0c6c44591f510aa126c37e865d09061b4c6f5843710ee0c0c3e0884d0bde22e43178bfb117a0f7a45dc31d0636222c8fa885509361bf432e84830da637ac21b88770f82213445d88b90c5e2fec45e9287121922f643b8731063a0c6c44591f510aa126c37f85c320e122ee445849b09060c7418d91f510022e0c3698deb086e141c2178855123e21cc48448b99116120c18e831b0da6126c6f5843708ba1dfc5f18877085e1cc4366828f0aca237a43bc31d0636222c8fa87c721ae21da2efc5df0c9d22de170859a9163124c05686ec88bb222c241831d06361b4c24d845c8d031a0433c801e91330b8438c86f088df1b5c387846f0556014423d857d1ff50abe2e682ae91170484445488d90a221ce19e86ff0dfa170c32e888c90df1c0c132486b86924a92433c431110d20a610488928fcf0f4422090c6885b1a3476583a308591ac605b85d08cc3199435346338926198229cc4a90a7112ee254866087bf23c44848901259224321cac05d21790e46090888b0782444c4474319829a099a090c121116109ce7d98777220a1ac45fd4121824218cc43e41e58e561ff2090c121063209cc0f2837d097e12ec21784a10d3646a41ca843f0722226c36b822307bd09ce18c84bf085e079434d888f0a7e10fc443839111360b3c07d839504e619743348b6510e5048609088828633048418c8bb911050c6609088830c6600040f2869b08760c641c8889b0fce1c5c44788970d1e088c414886686330c643ad432b893e0caa18cc10d021e0c64635834910b70ca400e43df912e336c2d482b107be1bb20f2c1e511250fc632b83f083cb1134245884511360484441848d089a216c0f286b5111d0796443849d05de2ee439381e5112d216e319800105ef1d6c2e880b510350796244885a8243048444782f70e421abc17b81e50c661f9e39084a30bb2395459784c115a614bc8f342f78242223c17b848b03ca1cac8d04403890e189a17bc48b03ca048444786b5113618cc43e8897090a224c21d88b707210796201889b0fce079484884bf05ee219a1cac2ed10d50bde243831b012a2f3c3bd87e3072a162417b41e5889a225c25184bf0fce478431982cf0712224c435924f05da15443fd839f04da21bc433808d0b1218bc0f2901507da44c23f3c121111d100e217844d087e0e464498403110d0d8e3939238824318cc1c88121090e18cc18c8863112e226c43e82ef0c4e21bc8d288930a7e10ec1b190d6824304843198391877e21f2090c2cf090e0c6c431812105560ba4180889710d6123c38b82151ff62264185412190c6121c18d88970752048417388b90fce0e4404a886691730b3c3a9877f179e3bdc45c48638636218a090c12110ce22b610d8c5b179d0c16167830517c50d8e3e587df06c522663e38589113118ce45e86330bde22c4181889b05de22ec44984eb21ae221c3e387770d5e1cdc18f8883090e19bc31380d5115a21ba45dc44b1176198c44b48bb916218cc45e889b05de122445d885a917b18cc458844b18fa225c347831f10ce220c2c6839f10530bb48bc886a8c6718cc251888f0e4222aa319c88f113622c431988971052115445dc49d116e221a414c8b10da60c7418d84890f7e1f1c86b46339162424443382cd05de1cac247844b0982127c44384eb1126469443780df16fe20a4441808d0c65100e177831d06321274332840321d122de17782d108ee1ac413648b1822e21da456c6571f69229e2da85a491331f841c7488da2fe420243dd0810e06431a43ac58d1735218e2c687c290b71b4418e831b08ba1f048ac875310b646042fa86fe908b128c38e84c09063097c076482b83a220d21dcc21d061908c60d682ad0462077c1dc8fde839f09d413b81ce8c2b06b40a28615247d20a687a811087770b741dd482380c63b8a3d4c48f0de91e2e6dc878a8f13124c32a47878eb6) (ReplayFast.packedGroup 6 0x2f3c50d4265a0964a1c13243ef88fe0d1e17a91710b8624747a091ef03da401c78d4265a0961c1c39682e10daa099421784931ff61bc42c485970b46190c45b80a71b3e137c1a388ef0c350996825870704ca235c23f83ef077a29bc4de872d08fe126c17a84af22e220042e187770c3216ac5e7895494df2a0453e849b1f6e29bc1408b7b14c90fbe1f7904b0e0e235c25988010eee1cb4170849324f23fec37885970b46190c00f8a8908fe0bd48b8891d8b86186c8f78f410aae484448e43efa0960fbc38348cd9c3a25921f7c72d05c23e1424987a30de20fbc4668e428e0f412c943826511ae11fc3838905077a0f0421c8ada920b4a744828a6b9bee10dc4db470784ca1c1c1de83c1136d1c1e535870694c711fc531470791ae25e438389e0948338744c6470791ae0994520849320960b845778c9d1ff61bc447b89130c861c1c7a08ab11f2e0e9c8838924956317e40f68f8d0a4e3c6a520c3bd07822b7a132c265116b4a1c8254265a0960b84520872d116a10bc028c49307a23fec863859704ca014451bc5550c3522d6825847f11ae290493c8ab1093612bc4008777116a0bd451b48b5893612bc3ff885111692ac693c872d15121de43b887fd0f4e26340738fa4946f2f3c4a6454f85ea153c51b4a89979e258a520ca4115120f045588ab788722772558c3c1093611fc25787ff10a225cc17a88b49513290424d847f09621ffc4288a89085e21cc17a8aaf887225d2544ca4114d711fc5354a73979e2572535d04b14af295c531c975054242cc4b38a5d8502259252bcdf723ee277433390b31332293e14089869483412c46b8a4114923274526842f11be124c1e889130182431c46988b6949b11047c24a4191ae2904524c3c113c1290646b8a4112f2258c0db89e094830cf446b83d10f4e110486383b31a4202d435f89e512f223dc21c83a714ba3cda092c12518fd28fe7a481ef03da38249608f20946f3e5c51b8f4094773c6c9608e04946f07b40f7861b1e3638142b492c08b0b16141634a2d9efe3cdc0f78dfc91af1e2482546f58e32224c64992ce8de7270c1e189b08a0700f437a401b8a06006a12dd0ff04b5177e39185de8beb18042fa42318462471216ac2d511ad10b6238842c8c9b13bc37942378c9a08da44ac1ad16150b0e0cb889485730ae4161426d859e09b2514c9c508c62722512c2ed12d9237e66988df0a520c1a4fdc9fb10e5288e17682ef12f1288623f84630c4e2dfc4c6928d12c5287e1768972943312041688a0f887213a2503c969135642e44d749e9889227a24fdca9b10a927c616e8a89100127b60608cd293d710e48b849e987a2129419e90c714b60c8c34084df1f5d1196608884d0fca12cc966842f086e25d4232896a92632cfc4a9492d925a32e2497cbe312f924b609b829a9257298c59f8aec9253027480a81e0924b381478d81eb1e811cee255873b0ff9248e21c92c6861b08441864921859e13a22a6c2cd0a99247e21c82a189360a8212dd0b504b5109e35986c9084d05960d68164922b12943dec7bd122a4a9248ec1ed1e35246e29284229233170c6694185830a3b220bcc1790009245e2e28dc0922b1ef484f49138db6485246fc33d0f36237a488d01516ee077a46fc33d094a334c474902f11bd20c628e8830921f061c0bd8f24921b061c0c08ef48bbf17342ef490b8bfe3e520ddc1bb15f5236e46d8f40921315143cf45738c3618641da84f7067a0d1c2b94905886e10e453e49039a7e39b407e8e289203425c0ee48ff8abe007a47ec57b0a42182c2f64179a19205e247dc4ff04ad21a67218e8f01fa359a327c8691861177e17d864e82f33bf40bc8f3884630bec2ef416582ca08c490e82c68467017c80242318466059c11848f9906a077247bc6d50926367a47ac4f724a123ce2538eca91e30dec27d906a91df148c8bf46f5a06e0fd437a48ed80b2017487248eb92ee25948ed897491bb078c46e85b691d30cf477043b3894a0ed41d9917f070614a484a46cd806e11ea02bc3d10c361b342958056828f051c0f146cd8c3a227427385990d99239e7838f4f02f23b22472c3470a4241fa1ecc47507b1133e26984ce8be323942f8457f85f206b416f8ff311ba15fc2db48e58bea3e1c2fc8f8e8beb17d42ff8f8891c73dd40f045d5894a11242b2833d0c36187452d85d503392386801900522de2d042cc48dfa3f617b246ec1e30a06077246dcf1b02f6359a1ecc3d707b22d0400f48d987b2108c21383492009235e114925891ab186c30c85530339234e297852306f5234619e8c6e8b7322942dc48cf85de0bac4cf48cd81be2592465c033206d231e1d18408918b04348f2403b83c6078401d90969183017c801442d894e10b2078c0f101de007245ec461148122ee2d985a1003d22e61eb862c916b110443948a3889221ca429c66710a505ae895816b22ed0aa684282a888e711cc75b489b8baa186a30ac439139d08de39282e70b561bbc11b863d0c2922661c180ac8ec70b3c3b1489785464b12449c5b10b3e007a0fac5c5035207d4421483f8ff2430441f488f8e464782416c58d0b1e292231cc6931d5113c617782eb159113462788639105a1342445c6d92051221636c88848e930bbc4e9412182421d2239fc1210e7d2036090880c89a3048426848878242410a441c3dd2031))) (q (q (ReplayFast.packedGroup 6 0x15c16d8265087211fc59f924f12c6253c232cfb70502254216dc05704ca0a8659f895e84cb0be40d691e8839b0f0448f414f89be1862083cbcf012a073202bc05712da099482584a500ae27240838633138d041e02b904b04ca272410489c5029e041c3d390cf249e260419e84a507a21104150842301620504342868905b619640ec8faf003d0b6e22083d1253621ec1918230820f08244e2924f020d053e02b904b0412271421c814f138626c4379853f259a200c3a68209138a0bec25286a90cba0c5c38642a1894a0cf41e884230d0a334c19181d884cb120c17a904b094a053c02b89c317da17146fb885713d645c437987bb138a10bc19e83d121ca431c073865d0d06264c7de828f130106fe2e289ea829f015c4b6904b2226015c4e48483037e412c02b814f13d210dc4d841bfa096015c0a8c4830936271421c8fb713260a045bd8980829f1cc417a91710b86186c2b386cb147d041e140898080af0a841e0814f12e609940a782a10782412c02b89df0782041c10489e080af053c02b82a107820ef413282f513be126c16d88070b26210c0df8851085e21cc4db414fa096054423281512096015c0dc82a1077a09940a787310a9e2cfc53f4151a096015c1328151167e1c0a0a8d04b00ae06e415083bd04ca05443988b3f1376153e2b29057113a39ba0a8c2f508fe181424d82db100e164c42181bf10a210bc4398a1a80af0a841e0805712e6015c825815108cb444c4bc4151a096015c15083bd04ca053c398894d0baa25aa0a7c47f093625d45578fb7095e259c2a7880080af0a841e0904b00ae053c10489e1029e015c15083c104ca277c17a849b07820ef42dc89b6829f015c15083c104ca11944ef810787820ef45248ab713ba26dc54d876f0f7220dc1e884410f4e431c073865d0d1a2664133810702121a9c3548151029e053406e86350819119602b82a1078209942d189de80af0a84132904b0bbe015c10483bd08ca27a452344658e6208241de85d51379015e825826505420ef42ef805708ca27a452244658e6217544dd405785ea412c13282a10bbe126c82582a1077a119402b89550b732a6c42a88a280af10bc25287310512015c2ae85b90c8219e431f88d91171177e23f85df0c0a1c0e88989e68c0b0e3c24d84af10021ddc4f18fb7133a0f6c140898a8bbf168c30284390bbd18161de85df222626f419e8a9b0ede20dc1e884410f4e431c073865d02121aa4036853706f5177e88989e48b47119421782f5093627ec50d4465893611fc4f884ae871f10e44f1434793ce201c4b142a1868e0a84132897312ee163416e83bb08ca126c4bc4347a096168c10482a1068e0994224847f0bbe12c422d849b13c229a44f3884b0b1a0e3a2efc7ff100221447d98a6909360bd443945a3854209942d18ab7087211fc4f1858d10ea0eec425845b071f1f8c1c745a385420d1c132904b14ae0bec1e88441218e1c1c3818f84882723bc16e8c1107cb2774859898685430d1c132904b07ca0a84209820912f1104e55782a1096620047d9897712f223ac40384a716a2177c209894c854311fc1508aaf0aca1cc4144861b10c6259a2a7cfb307df0a0447542a188fe0fbc402828105410f968258265068e11fc1f282090892159439890570a9e16244f38833012a2e6c4b1884d00ae1f9459943e5a0960d1c23f83e50b46169c2538b510646177a2d3c43913c9168e217849b05ea12c444687fe87cb412c1a3831714990d1e82583e5068e0fbc2afc43712d50fbe14788cc868f412c1f2820908fe0d1c1f78a6b0abd0fbe10483ef0abf10dc4de43ef8e620bd43b685c31e82186c0f681ef0ace28ea1a3c3e520960a3c1a3904b07ca099410483ee868f157c82583e508fe0a3c1048a410e620d1a2afd04b05120f921f7c4b310023ecc23f83ef0817279c4c6926f13c10fbe6fb8e1d130d0f9650d8aef20960f94132847f096620043bb840b07de20144bb82a1179e23244bc894d011a129c6ee85a70bbd104e09f8cb887df102c25988030e9a20043bb8aef20960f9413283ef0826157c25382fb1bba1c342ef828d0cba44d42d185a7179e24cc4aa890912bd169e2d38c448b4702fc492455f896620047d989e7100e20844b1441387de12cc4008fb30826129c6ee85df0abe23bc40385a28abf169c14c855f0c39104e25988011f6611fc302440b89662004577904b07ca099414087d30826102c410d01519711f4e14087d3096620047d9847f11de181416e82f522e206fc2e188208543259c1508974900b12cc4008fb311d518164f289e70fa226322d1c94f2166257a209ce1d14d9102e25988010eee168a1f2ca1b14fa412c17d8aef094e1c3432e8ddd0b860f9420588a1096620047d982650826247449280c111b5104e25988030e9a20143a7893512e623cc35486050b1a2a62205d04b08fe2bbc3e9890514dd0f9650d904b14fa129c5778ddd05f61c3425988011f660004132828d105e3e1464e840b08263fc47b38ab1124a0e9c1f2847a956305cc0c88199032e00147c68d6709de0d644fa4a7da09629be1328a57896620047d9847f14ae29a64f3887513c1286e21c8437137124764a48875128923ce2a1854114f923be70e898a91af16342c88960905f3874536887514d11c1e79b84a711e61c447bf8a2d03da20bc78845a39c3a) (ReplayFast.packedGroup 6 0x10e450c8fb7158d101624d847f21ae1f1c3e687e516ae12c421c8285071d0fbe181904a871f2a6c57942a782a2014415382cb88fe10c482642a793060bbc23f8626842f0b2c10b812b246a0a9c11f4347871a33ba16dc6730809081e5e78a1c839708640e5415182a212ac103811900a211fc95689d3086212bc4008fb313c221d44f387f1053f20043bb8be31319081e0a880510956046424d847f040e10c425787ff100221443bb8fb316e60a7c4cc8bcf078237dc43a895112ce267423285d4853f11fc24d8431095e20047d9877717c6293c43a829f08ca0e3c2a7429f88fe126c21884af10021ddc5f18a4f078237dc1448a62840f126c103829f087227345c188011f6621d416d4207893611fc4e68b8310021ddc1408206853f11fc14f86dd132a3edc16dc465139d0a7e23f84af10023ecc4e6826590ea274211bc8751339081e5f18982839b02d403b80c482a301440a881cd095a081c4d2850710021ddc116420788fe2694283880105b608da0e6c15109560464103850710021ddc5e7829f04ca1cb40e6896284cb20047d98265068d0a7e28388010eee2f3c3ff885108fe2dcc132854f12a1081e02889d300a24ab423f829f0e5a07341f78777100212bc10383e687df11fc5f18bcf1bde294c5158fb7050228ca14fd2ad08fe099429e8439095e20043bb8bcf12b105460a88051116a4ab423f829f13a6141c400877717c626bc147898c853f11fc14f85070ffe2004428877716e62f8c16d897b051e263a16dc77705120a14497429f85b6269439883ef086e27444ca896f13660a7c17888a920e10fbe23f84af10021ddc5f1828f13050b6e2558289023105461f7805108fe4ab40a882db08722dec25787ff10021ddc2c9857324f22a222c9c85108723edc2d58ab90f462a7216dc59313c90546956847f02a210e425788010eee2f3c2f189af08fe49e416d45e3a55a054421c84af0ffe21445bd85e30cca408452e8a068bc7178c51587a31471178e2559279023105464e7850710021ddc5f1815087df01441f7869301ee4ab42f189e513a6267c4d780eb0cd217a618b8ea28bc711fc2c984391f6e12bc3ff8851132a16ae81089668b27273c28387ff10a22dcc4cd453d90ce2bca224c4350cca47da1f7c051255a0fbc4f289af16f60a044c643ef88fe0fbc25785070c290fbe3ff880110a21ddc7d98be302a2112481083ef12d111264d28281130505464d58281131103ee17789c881730b3493440579452268a028d04b00a203ec10489c900a2015c05c80fb094a054437983bd067a11242f185e914b60c8c00f41518906126c25888010eee0a3c33c40fb80ae02dc0a880b900a2270c4e480fb0bd61c6429e83bd138e255c37985aa82a301440a844ad8e620a2425642078926164a05cc0b9062e081c02b4683938a161c4c9467997c6260232cc98116f62712302c3cf0fe9175e24d82ef141d16ae3af884d0fca16ac25945938bae475c2cb88b6853325742c989de82c31cb43d188b702ce058414c45df816e385a256c5dd095a16e22ebc5d7146d16ae2d58a1a8b7302dc8e9416585de279201bc03702c90146028904a846f08dc400880b0b721d4c46790648b731ddc4d68ccf125d16ae2f583bc8b4f0f0496645a3928e42cc49b4573933e27944d782eb14410ef605b8cd285432f8c5e78a2e80a3014410482a1077a119494389e688cb126c94389df17060a3c4008fe513150ef605c8050863b02dc2ee91d2840f02dc2ee8207040a066430d4207816e17742b941cd85c20be40d686ef0f2216ac2d1923f033e1872028c2a100ae014417c847f039a081c18e83bd087211941e092cd1002200c3bb874d15122f3c2dc84a70e321c34146865d225a24ca232d23113c10ef691889e4863b277c4f18961078211945e74207839a0be416f81ad063a1b542d384390bbe0f0496688030e9a0ef41038a408bbf1e244f045a78f12279218ec1cd063911963bb880125990c768bc89e6839b11fc24d85a7039a175423284391f6e266418e89508bab1b5424d82f908fe0b7c0d685d508723edc5bd820712f5175623f89dd13360f0481585c32105073623f89df133a07344f145a7893611fc1c78465087212bc40087770a9f0a042dc446593ba0c744af440b93be0c744b0438f85020e3c4c58b7b13c5081e65a913f0b1216c40538c4118a6048c0598206877b0be4253871920f21c342f3865d0d0a1bd21c7c0b70401014602b854f054201444f385a724f22a243bb880109660ef420589bc80a311fc24d826500a220043bb8bcf0b72257c652846480a311fc257842f071e286c170872d00a116e65f18bcf129d168e2d5913e881702dc2ee8cd285b70a042d142a185b60a8402b82090dba2cfc205896312ba126c1e088d70775102e10486dd051e16e424d840b02aa26322dcc2df1fc6200416e82f908fe4b9c257842f086e0f444db80b7067a229426490c717ba23a43cd80650d06238214fc2dd08fe0a7a2d1cbe3179e28c22b2cbe315410b6e15080b98172015a150c05705b6159415091790aff10e459f895d078220e443a42a1a2f20a822b2c2db00ae159421c857f10021ddc7d992df119221d46bd457f88fe12bc259849b149115962b2892b0936159e59f82dd25ce297a2b2c6dd016e15fc04688330b1a277216dc05705b6153e253888e85b7)) (q (ReplayFast.packedGroup 6 0x1b544eb81cb132e08a433382f3214a272c35889c1179e02dc3ba87b702e2498c13141cb930a046417081cb092a12c44a191bb062e2a3a258c2870231072e4e08591179e02543bd87a103961166143894287df04644b8823f07de1ca47fb8495036e27021f7c23f038e276c4b8811913ae0a342e2820f12860a041f7899684871b54358423f82320c5c0a9423b816202d442d41c7838e442c08c41c79f3e0462088c2eb059a037c5748229022106f6095894282231f1c3d787770226044411f824308b2071c0de823a8443194c254849522ce08842f2886f03b202b493d8884895b12b437641b5895202dc913404b86021c4c93084b100960ab425a84e3036a007a25ac7130c7a4102258c4db0bce225a256c59d0b5e136224bc2c703f609fa23fd17d04fd117e09589fc88bb02d400e43ef87de3ab222bc4870ec5104e01e8140881b06bc8cc42a78a820a9a205c3d500390ea67c986a885cb0b941d444078e3646fa202c0f71ced0fbe42c87a510ae1eec42943e590460eda1e0c48b07ed0ec616e83b0871f0bfc5b2870f08be1a1c34585cd11fe187216dc4d916c90b2e1158256854f181c1c6860885431b5444c902c846f121c23b420791c60aec47d41ab8c6e09b20c4c71d23d505fe33e8738821306245f14057a09600260048057040d00260d58483021208dc004815110161d4c4d189c71d9e264a084c109051e081a084c48300a2002411b89bf02a2200c3a6877110023ecc3bb87ff0fde1edc21884990542264c43f89c7138a0b7488286e1173619a406e86310c6a099c203879f0212147c02a835902fe01cc20687570b162032150c0eb13250a7e269829e80af442c02b429f8ba6172a132d11300ad08de8258281040f120c0288009137e054440087770cf10726218849b05e619cc0e48457161d07265b980eb05b5015e0d5800900ae120c0a887ff100221443bb867913920a145b9899280af0024241805703921a0c4e441c98012014495682810cb106ae0288009137d062606f91ca82ab06a410581c882a3126429d410b96f6273a004c3ef001103a618b8e8e8013412c00480e90216054488581ab051e1264205857f0acd05460c480e9895604640858009040e11fc0288009222605442188499095e20047d9877705422f8c0748b9a82a3081c0a8410b82160554825800922f2002488581ab00a203dc23f81890862126425788030ee220047d9800905f608dc07583171cee0a340849009123a05ec7344237846e26620d5d1130011062600480512226442c4e689d1078216341dd845b0f850556028815508fe06ac4d24155821611fc028800902aa10c424c84af10021ddc88982650e3203dc0c483c1053e03ac747429f97c625ea132c05100120554889847f0862126425788011f661ddc0c483c110ea23ba0aac155040f12a43194155a22605464e6898302aa0992085d04b0502042c8bc800882170024028847f021606ac14481508357126421884af10021ddc497415188fe126421884af10021ddc0a883c1222606265f1898682a311fc24c8431095e20047d988cd02a2104c1f28719050e168c1098f4082a30b7c23f8499095e2004391828702a23f244774151a48a32e2085c1510216125c4d2911324b627342d389ce821711fc2578b8302160a2422e8ad082171df4889810a82a320043bb83db130502e621884e8801300240a880510172274c23f8499086212bc4008777151102e623f81890172126421888cf124102e623f80b905c613c456482cf1dee4a643e387cd011a1f847d987e5040e2bdc37181ab0b123f7c5464207a51a2bc41e08655170506ae1678ef70f8e1ddc25a80d50f9a1f943e587991f6611fc0d58a9b0dc618bc49184b30b122bd408182911f86284c09482111cad02e605c8499086212bc400877712420bac2b240b989e202e20c4c18913a6081c18184ab050a4542103c47f093210c42578801040e0b8c4f38fe312f1081e1768920831311fc0c4849908620a7c257418988fe1d2405cc627156500260a882cb03120a9c0a88051095a126c05c87c70f9a1ddc3f28b8309f211fc05c87cd0fca2d5c21c842f05de126c3e288510dfe170c94b865d09621f1c3bb8405040e0e3c5e78008871f0e3c14885b8880b11fc05c87cd0fca2d5c21c842f0f8a214494b865d080a1544004c00914a502e605c915d146512b6153815100a212b227ccbcf14a112b6177847f21ae1f343f28b5716fe0a146f74405893611fc20287c70f9a1ddc3f284b1179e2a6c52a440588fe0b3c2eb854d061a294c14889ee83130a9c0a8805103121014256847f086233843398b5710024a3440587530eee14f44cc83b90a9e06b449c82cf09f204522a7ca71052227ca29ec47f086233843398b57251a202c3a987ff10a20c0c1868bed13fe0a4439d44ada51a126c86b87cd0fca2e0c4e6440583120a9c0a88051251a101486b4465835a1ae2202c49b08fe1f343f28b5717060a140854189854e054402882cb093611fc202818921ae1f143e387cd0fca12c423f8465071e12b4177849b10a21bfc2e18173153616e4545418988fe06e424d90d70f8a1f1c3e587cd10a21e643f2929716ae12c423f8465071e0624256ca9b052228420c4c47f08ca0e3c0f4823902e6084454d8ac70cda053423b86511ea6040c06e8f05026a0622232c2ef0936) (q (ReplayFast.packedGroup 6 0x274a151c8931801088625483f1044208ec2a6916684430fc411d82208013412c00481b500ad0026004853900ad00260a882a305ee08244c589830012444c283898710023ecc5cd875f0b12253c968829324890bde004898b0a760bdc4c142a3880e08241f483db0efe213c1268009222627343fc82a312b1101e1f4800922260f6c3bf884f1736162492789dd0ff2101c17b85a51bdd101e70e83c3063e26e21f4c24d07d208244e843e980120bdc4e8924f139d0e861d3847a873703040054391816e1baa14fc5fb0721049e05085b505ce3f7a05cc24d0862126414f8481095e20047d984070176015c05c81270e360e6c1f4897d129e0bec1448b9b096a158a093c4310932136c14f40b9849a10c424c829f090212bc4008777080e02ec02b83f9095602e44bd88c9011a049c1d0429f880e0a7c12680bb1315101e12680bb080e13744c6824d017607244be828912f5137621880bb22822632203c4310932101c26dc48109f212ba203c24d0176101c132898a880f093405d897d049a02ec02b84072596262a203c0bb131a13ac4c4429f848a015a093c71b197e101c33f829f0b9a332c2cc8dd7024d0fa62d6915307d112463648ec8857b25cc4bb8fef12d90a8e25480a1092216941f890d50b4208ec15191670bca076421282bd24a905ae0b58f008927124c28183f688bb103422e406b816601aa092c4dd02490fc624883f087cf02741f344bb816a12ea14fc4db053d15ce2598a6682a308e40a8440d813210322b3c4830bb111be237870885730acc15c45658f1600122b1c93712f612cc0a6820b09b115462a88927038a36622a8cee9176e3d12258c2ed12ed0e6e38d85db073619dc258454f8c0a0ec212dca7904b640ba234c46908ea11f22a6c2b1110a0c9c0ec452d9b1608f46dd43f1821a0f541f843818b12029c134432985d626720d9ca51105a29520c2c3dd04d105868bf852d20fd02ee255823902a202ec02b811905c606b417c80a1058223e205dc05720960a040b082c501ee034c11c815105f2177405d85b882c312ac08c828f00ae2bbc2558119051a0c7c2ba8161140a0ca41f981851df2057a0b0c23902a22bbc2558119051a0c7c2ba81e902c2114c7a48f9d036635bc06080c307e6002c6e18f850c060c820d9cf49030e24f41af8f8482c308e40a8831f00021ac204dc1b3015e0e0404d808a8177058405d885a813f027c047415f91ce40d43fb88e680d701d40af806a8a7b0d4c7b44185830a243486c41859e9e06146a444f1a18a243c9448f4e89d308bc00f444985b2120c08944398ab6158c00f43e7835a0b8c9064151a09612cc1f3828f02a10fc636b84a9236105461fc805707e24b2425591130906054421c83a110010fc614084e908620fe425580f70d2614f42a683f10e6a11242408917133e03ac3348ea287e30fe407b805707e213c22a6c99b0392279229ec99903922782278c43109e2120c48b44f1933e258c10784f089d314f427444f99002015c1fc84f88a7b015c29dc3f90902054440084f989560e82278c0eb201913a688589df050211261fc80f7133a03ac8068213051a252221cc9e70892278a1f3c051209610e488992ad04ca0a3c24189d100ae12ac1f383a120cd10e6259904b00a210e21f3c31f07cd10e61468483051e27344a08213139e10e448b89d305f60a044ca814d062e13668048f068963186430d8553024d0146162805085ef1b5c17b43df8eee3ecc1ef42c589620b1417b44bb894a476225ac58922a50996964826489672594259828f209512ce82584b312ea444c24189790b0e12d2259d04b12ea002421c848309b210e44b984bb12ee12cc4a680a105821b5c17d84e9169a1d6c4b744e9887225cc25d89770966253405082c1100232e412385a489671fe442687e5063e12cc1e1896a8977120c21c8495097613664bc8fb7096b0a044b341bf85ea06fa1d0c4910eee3ecc88288c917f62e6c06a808d0c5e162441483a089631d6c18f800088b7221419384de88b3120c43840b989320bac168848101710fa692283e885e308a417887450ed110962d2888511750fbe1be8feb204d0ef66ae8fed06aa352a1c9c03d06590b5603380f4837b256c0de898480f701ec03b801c85a722242128e1302023402157c09d187105560aa885f0ff908fe294801e82ab055408c9279047d071e10982a682ab05540e387a3023109162d48715055e171c45882ab0ba61c2c291861282c302bc8f8410785b2041a0aac95b02aa071c08c92c905c21cb424986f10c5e261416a87b5061e2f3c4e04155838e04640aa8a9f25922b04170872d01be2f3c3bc87b10926475c37885970c5e02b48e789fd0aae226a0aac1c70232055439682e10512124c8eb86f109fe165c3218161028a41ca0aac1c70232256c3968287259205544fc8a67155a06a410582d924ba041a0aac72d05c24b2416984590256124c8eb86f10b1218bc06f82450f661ed43d0830f179e055454141c7838e2752121d2490df9072e5498acb029a285a0e3c95b0232072c14781cb07de071c4ed811913ae0e4c1de89970cce090c349928b01ee17a21dec1190502072a1c9c9c10b222f3c24380950eea1dec42887e30502265c33382f316e61bec37e89cb0b86116c1de8393077e26d20e5c119250e2614169811907de0be40e389db0da6) (ReplayFast.packedGroup 6 0x31e3018fa6817b0bbc07c401982c209d40329007019e443c50080c7077a394c20c8189219e400c0798bc7003202f40c8832d0a0a4a6c05b881f180a028c0fd8119062624420c8c39d103d02f605e8c8d19460d745924189819e280406383bd221e106413a8065219e400c5e3814b000202e20a5d2e90659036e1d185a0818f039c0a58275221e031c0328161227a036c80384590842394c0c890cf200a400c5e38189157e069c1488293155620f456741a783f2122c489822f1f6a141400f418988b206244c881a703f30a5c18b86ae834f0a344d089b90cce47f416482d1059a095c4dd89550c8a0a8a0c4cb13052226440d3818904c1069e114897e81b709d4032910f0296039c06d865d083e11644c8826703131eec3e4848b09820c5c8ae89a082c3443c299853102c1036e07980d10846127c22c40cf84ea01940cb92010d2a443c8da8e06818f443c13a8065094e033c11a8da3018d033e25380650f7a034407940c7819e09d4032910f0602031c36b90cf200603cc00c810d01a2036c0fc8c77049e3ed408c40db8dae0c0465a810d0032046436b80c50172028a063c4a704ea0bec1468841046a031a067d10f0312129c13a82fb10821b5c032831706261b7c38681fb0bc2033c28682c7219e036a0c4d10f04ea0a5c253806501e603443de8189023105c633382f30da608a442887b724ea05c437d82630906069c8ee44d18c4215e433884d08aff1c7c0a9453d8e562f02231c6571e3d10b616e88c280a3014423143db870a03c421643bd877a15fc29e85871a990bde1ed858f05ed16b60aa82e088e7045c0aa847305c116ae7a585f31e99140e247815488e70a0421882890a050f3623990ad02ea0f3205cc48d06fa02e22d4c2fd21e111fe17e847e8b4f168c19645a58a3244622d1c03d1f6916862458d9e8b3b345c07f8d068b33155c47f41f58b1e07d4371447388e63c1a07cc2cd01f20c222cbc58d0e95081e171820703c10abe17182af027a081e10381dc8b270a6c32b82ca8b2312bc2ba458b9d2e35dc07e8e4a812f025c3f545878afe0d446b4457f877a14f41ad834f1a9d14f61af835d0a790ef61de8fed06c20d5c7ae450b853a0b2e17182ca89c7095c115829a870f034407a4365972e4b041bd41af8a0a1ea20b3c167003d022e0d7809901160e1c46e425d885e122436e82cf07e209741cf8627253209b418489870c5e1f1c3e587770fbe11342259105136e0354111808d0b12270c14c838d18122514285836484bb15fc4f086d707e20bac50f899904ba27749278987089626dc27189c3167e257423288250a1615d425f8cc289c70fc425f83f1096e15fc4f0858705d20bac50f8dc70e1e2664343832709c5161e11183f08aff0fc486b87c704e611344e684eb13b9153e24486d10f8a153c3e345678cca158e1778cd68abf0e2c3df454d9eaa437c7a743c78e560f1a29dc4350cc114e646b89570b1e271a14cc2991385141e07589988a07493c20344f989f6140430e44dd8b1a29d226dc767018912d62fa85f10bf6180c7d044b385c20fc443a8448895f15bc83590e683970ab483e417786ae009c0bb805b09ea241c4fa87570eaa404c3e7813317560bc476e40098012072a0aac00902a9113e004844e8957002490c449b80124a2a0a9c00902a512660048a4a892b00245614483801225c2240c00915210f1600483c488f3002457e43cb80120f2a21ec0090879118e0048a9e88bf00244e54459801226d2224c009138110de0048996886300244c244098012269a203c00913ad0fc600489d487d3002455a43df8012256a1edc00914b10f260048a0a878700244a143bb801228521c8c00907910db60048a8485ef002457c42e18012276214fc00913b5015e02b885d0ea643ea132d24f08522792126c2ef06d90906009838504f908d63448de0839313dc3ca41bf891e1c9c26041bd8db21b6c00f4151874a1022093c235003904560508bb4821716444d140bb801206f205cc4a108f5015e17790e880a3002422f8a34801302ec085805700120e440a880090172260a004c05702a2042c12080090936261c028898b022a0eec1e1831f12fd04562c4858f037e253a028c009048201440a8810b00ae049c4a782d905c2120c25589830392141c4bd880105121ddc224811501aa023432980b7049900260a88008849b125436a837d0c5646f418f84690b3a114c056912884830544004849b04820b744c3897d0ace0a7c23c424182a2002424d80570216261c4be898b05de0b3c0938479129e170c05b821b1b3611642188982801300244c6415180ae05442188437063e077e16289b2837f02847f94167815a375a0a8c05709060f6c3bb8801095e0b1400492ac828b0c5c7644037835a0bf44458145035a0bf44458fe702ce00dc0ce81de8217002402b810b096625e424d848307b61ddc40084af063e157a085c15100ae0bdc0858481037e0fc405c8431122e261a0dfc10b09020bdc24d8057058a06fc05c83df100212bc18f83e8837f49341268775115e2732085c2f70936054402b810b1316120c0df897d08c60b3c4c482412596261a0dfc265250e261c0df8988821712ac7ed8057058a126420392870215126612689d082170bdc24d824d0215101e12689a487e30b144c143e9886e26ca17bc05702a200244c682c5049a))))) (q (q (q (ReplayFast.packedGroup 6 0x34a092c4b50be204942d541278832107413441258be217dc2fe8f50822b05441a5410980aa0cea071c05f212d03365438a9709d629da04ec123120101ae932806b01fe040c6894079822e0552035ce391c2a0404682400380060274035813903c205542508503064a01e437383eb098101e6001806b02720b9c04e81dd019a055408b836300f207842d89091052e0ad40e588a70a061bc42d184bf219a124c1e9889302c647cc199827e819b038c231406b80060554250811700d604f408a829c80d7000c0aa811700d60a74071859280d70554250811480cb0efc025405b9386261c2438108800706ac2c480a70daa055445385b10a06424417381a7089631f406c86e7019a02fc09383e303aa076c04681af06c6167c1a681b90dba01ac1a180cb0472048c020806500ce04441da84af087223f40b9861f024a314c0f48895099a0ba41fc800300b610ac3eb87dd0f561fb43ae812f078a1fec10f8d2d1bca3a92097cd31037e001202dcea71a5e2074786400383fe000c3b2876b2026426c3c98157098604ba001c1ff00b6055c261813500061d5c809909b025f04bc31d8ed2826b355468f8cf5224204d202dc1ff0f1a1e4c84d90e30006355468f84f50c75000e0ff807300b6000c0558dda824f0fdc94d846904b501ae1738155114e069c0d585b1019a02fc0d7844b06c6045c206909100d612bc08883410b920a72035c2e702aa229c0d381ab0f4e03340ea81db017e06bc06c86e7089631f41b18589014e167c36a806b0222069419f880f04de18e4449406b881a0da421c83b511fa22540358693024d03360d781ab05ce055445381a701b21b9c2258c7d09420d8c2c480a70b3e045c20690910a061b54062845d07aa11ec1fb8767074e03840a080cd02221e9c0e1819f2489070e0888537069a06e414e84391d52197434982590386270c4c3848717c61de43a689dd0d5210d44e641c382e604440cc81c303be34f46a985fb1a95077e0ef82010bf63d6c0808e7884033db40808e7e83bf3cbc0808e6a8387416c0e181bf1b22001444f8eb0838734b469c85fb1a6106fe4fa8027229906be0d582e702aa229c0d380d90dce112c1b18117081a140c03e807b07aa0fdc070829c83570b9c0aa88a7034e1ea432b81ab00fa030c92281e08357055425082e7114e069c3d481af0896195c08881ab016a206c05f82a103c2156c92241af8c86141419f801f05420d0419b41ab82220ed43cd85210541069e81b81af0659064607b849b1ce106362f78153051e101a0c4c28102a5001e91d8007031905865f281611b2a070c6d8416183820714768407180e2012a088c37b077a012a067c269206d015e17982428097012c4d0811708b1012e02b89b103be0884025405780ae033c4568954819f012c17383891fb6077c3a882b51221012e02b804b0222033c7f7884f0ea62c9c4b540cf819e26c2088c057009629fc0678ad7042a12c42f782cf036e121c22b830b148a02343e387770cde03541828aa9202a081a067c0571fb60b3c10082ed042a0c2c3e382271375015e02b81bf034e077c0b080cf136e3f6c38b87fd009642441228fd513220644088818914c9069e0d3816113763f6c025895512d619ec11189b0834f26dc0d381df035626ea0efc0571379069e02b89bd1fb60c0c43b829a82c30bb410040cf8096069c0ef89b9019e29ec56e82ed041a08441688a4302c2280a067c04b019e25aa100c04b12d506ae0258fdb035608047df40cf819e0bb40d589ba84031c84251838e83573f6c390839f0b123bb2067c9b90096015c5408ae505da083410882d1148e28240d580cf1555077e02b81bf937a3f6c0df872f0d3106fe02b8fdb0c522b7a0d3c9b700960644106896a83233f6c848895482c30644067c283026e1b0c4c8404b80ae26f40b08fdb09461ba418089b70436033c4dd8717091e0b94386897f0cba22b44d8804b137231f4217846d022218bc2568990819f3f6c3e082eb019e26420c8cadd03562a9a0b0c057137a45e44aa41158e4e1a5a02bc115059e015c1778fdb1362069c4b582150b8a115c18581910f8a1f1c3e5816110a21ddc3a789b90cde0a9c756893d1322037c141897e834f069c02b8955035a04544d882cf05de3f6c05b88b3137605841738201137226443338ef70ff61f140468851103e077437d8031243d04560d3805700023f6c24684a106fa255408a88a7014216cc4dd82c1044e1f1c593896b016e11f20d3c1a700ae22b44d841a780ae0bbc8ef87c510a2069c4dc90e903bd069e7ed844d00ae0bbc3e08fdb094206fc4dd4057936e015c0d389b91fb61cac8488955059a03e435789b280af26ec02b813b85a20bbc18487c704e63f6a02bc057137621e44d98429093a25fc09d82851321015e4dc89bb00ae26ca09dc2ef05a20ffc1cf826d0276158c268921683f7080c78341618606469439381a7089a44e40b08987144e2a8c4568bb91549058624787270c9611340fd89a1034e26dc0b0844d0e4e31f44de923905920bbc18487c70f5e1e7413585890436085c0888991051624f20fdc0d50cbd07e623092d2834f1b742d68725091e1aea0c8c9bb09aa26c20c4ca2708ce2a920b0d13912a903e624e8566819f1a3c4aa80cf0f8e2c9c1dc896b08ca24f2067cfb31fde089c4d84019819e443c50092710031) (ReplayFast.packedGroup 6 0x126c20243479dc6003470f43439afa3e541008f7680f7032c03d43418d2617a215fc4fb0aed035e06b82bf1916077c58d42bf843e075459140d781ae2c7a151c0550545036e06d90bc808f05ec02381fd057d0cfe30b812507e10cee013818100e50ce628f873c85ef0bdc23c4337881e455a198cf55097e3d12185c1db06150c4e02180728617391407e8e90823b138c14e40d7990e076c6504091823a024406b873e860b341c0ff8d0285db0bb45128b3f12990c061808d6a860739ec74182011a290c061008f6a8217254c08589a884073df47c382031ebd0bfe1b383ed02960d2a17ecf7d1ebe3eac74342e99b7e3e6c1c68f7a85cb356c1a38d6a85af0bfc84341c9844207220fad2031f61015e333863705ae015a0a0c20f03e9034e21b815505c2126c07385ef07a20b1422484b30b1a2cfc4278a7510660f7c3a980d501be02342068ecf08620abc20480d3003a05044358443080e039c14f866705ca1e9c0e142e581ce17bc0aa82c50f4e12cc11083a88417043493f40c78c02031a0dfc28f037d04ae105812a8583128405082c1110506a60d4820f107d0aae1559174825704ac00542c38a2e17ec161424989f24a7a0abd0a31c9d05165e58bb90d8e09fa042c003099d002e0058ebd05d2347417e8045828a1a6c1748d1d00163af408181011c3239441248eb9008a3b1c350869f1db23afc7648ec50fba280418b8255238e3a943c2829d04b205cc76e404585d234740058ebd020638640a2804506163afa022c04504923ae40a282e500163af41748d1d020239445008ea50a3e08bc3ee91c704f2040c70c869b1d920c5c14d800502e615a40ab81e922023b0c44f804d1b2602146ec424980163af41748d1d020239440818e1901960924763842104f24622124c00b1d7a051435083691d7d01161748d1d001601140238e5100323a920a2c2e91a3a0514728800b02023af2043d059045d00d606580350b820074043824901e505161748d1d00163af417e81451d7e0da475c800b00323a9428f830105d2347402482288603002c75e83011d8e09e43ec87f3231608d2180c00b1d7a0ba468e8ed907f60c0a161c2c304510bf610f8004828b0ba468e800b1d7a05141fa81031c31051676284ed028a3ae403382e91a3a002c75e81df0a6e00647528d43008e144c7ff8811102e1f3c3f990ab0206096470c901f07f208d20a2c2e91a3a002c75e81df0a6e012428881031c320bf40a28ffe85fb47246a142e980163af417482fd06ee0dac75f8eb90a220c0418983051ca10c4e18082e906d63ae41bb8ebf0a220bf4002800b06263af2180c30105d20ddc75f800b1d7a1a8c3508ec51d8e0fd413c8e1901fe3942180c2e906d63ae41bb8ebf0a220bf40058ebd06021f643f9823505d21a6c764831700fa0a6a185c6a306150c4e1818bde86170fd4762430580323a9402a822f06071f643f9823486030bf411382e885fb0fe41cd42e980163af41748eb903ee0012084c51f02110bae24f901a85d300140058ebd10c22fc40ea83711d7d0b9600584351d790b360fc8be6858741ec1214145a162204200bc4730231002e248800b06ea34741b38eb9000a0b341f683eb1c323b1401280fd1ca20b0c0a280168587347475f851102e648f200bc00b059a3afc8b4829b1d8e09d434e8d43089d002e1668ebf001634740ed800480170b3475f886117e200140ff8eb907d600cc161841100ba3b1403f8ea51d8e1a743108173002e0d2c00584d30756220c1964017859a3afc28983f9082a394400b825f22910b361728d1d059a10fc1cd42cd859a0b9468e837908a621845f8878685cb0b9400242e78a3608a2172c2e51d720dcc10042e5a07e3944172886117e20dc2172cd1d01fa0fb470c42cd8d8a3b22124c27104910b266b98f8b04023dc20f9c14d00e234320f7c1f3059207bc0f58e668593373c0f68dd483e7397c73a81f31ba103360668a9483bb28f45308a5109d6297a00dc22b05c60b040d683e71bc60bf400d81dc858f065c0cc8110856f33bc1f68ce8829f19040a742a9888a14f20e4c1c90d510a9e1f5811085474164114429982ae0a4e3c987db045109fe27d8dde84c7098c1e0423f8c4608fa131c529023509861318261128d09ae019814a84cf122c87e41618aca15440fb816083c70b8c0f142638392070c4a242618096277212dc3d122522e7a039c34d00e5095e1a68546848b0d342a54243869a0f2a11ac34d087908be1a6833884530d348474227869a418a111c34d0855012e2a1804a844310ec025406f80de012a10fc35d0095086e219804a842f0d64025420986ae012a101c355009508061a9804a83ff0d4402541f7869e012a0f2c3310095077e1b0804a83b70d7c02541d586b6012a0e4c5450095070e29f804a800f0d5400341bfa22615fa0d7c1bd03ed013602685a48357182c0e441a783ca055201ec03d065a0f8c35e418d85fa125a0bfc489076105c60de8c4a82d70284160842482c713ec1c9415982c6056415b817f088e19f436b846b0b41058e1048118828305040a8c28d078505060aa82e10282150434d817305f645e42418213050210dc0a6815102d606420a8c4d90bde3eb42ba81511e06163418f844882a312a41544141880e1c7c0c6405780ae11543708171108504e629c8298826b315c14b412f81de)) (q (ReplayFast.packedGroup 6 0x7a45168ebb1e210bae0f08956857f030410741c98c0618047cd4175839206040ba8d36821f045c0878fdc846308c4028847111c908c60c38051057e246a0d7c8ad12c5015e02b82310a5e06ba004c2ff00110b86198800881b7036c00442df8cc60022131c263001109ae1358008859b0b3400442a98552002216ec66b001105160a2800884cf099c00442c18582002216dc2eb0011055e0ab800885b30f1c00442bb8782002215ac2db00110a7e727800883f307e4004428f8b4600220a5c14b00110a362d380088513422400442818b42002205cc0b9001109ce139800884b721140044231865600220c9c1930011083e7e5800883f722ac00441f3863600220f7c6af0011036606c800883cf1ad400441d383ce00220e1c36f001106fe8d08008836b31f400441a99f6a00220d0cbcb001106465a2800883132ee40044187893e00220b5c44b001105a6222800882bf12840044159891600220aac4510011054e395800882a31c84004414f894600220a4c72f0011051e399800882871c74004414189820022095c4bd0011046625c8008822f12340044085810a1652063c54d018e242c7c640f3896e0022069c21f1f3502ee08b800881670024250805d044a220a057c1ff042e359204dc291051a1cda04ac9a30b1a26a2045c43f0011015e96a8008805f11340044017801212fc088400982aa0b8400482c5002d0026004805707e210c42cb8448802f00bc004829f08be10c48528017086d00be00b8009005e0a5c004812a805f00bc02b83f102b2126c07b811901761c7c057400982320a042d6805707e2034c004809b012a055404580a7106629d404680d5040e0c4418b82471d39022e04d805707e2163422440098166022c14683c3013600bc02b83f102aa0a040b483170906002410981490a9902ce18b80b3050203dc25382fb01360254017805702aa1c3420b84210222030c84c80cb0462142410340b3805e015c1f88281062e034c73b80af9d2e180c074409b972a0464147805702aa026c39a828101163d4c04a802f07e2034c24183c3042613c40af80f3201a0d34060813d11d2438204dc0950952026c2f2816a81370bec18b8cc681170254171805702aa02cc04d80af011502ce08c828d012a45e402b815502320a3c39a83f108e6034c17c81ad005e0504059914f2412346c73b8e97030e0f0a0a0c09502320be423983e7035a0b8c35f8cd1240a193c0e9882681771c7c0ac834c812b015c1f8809502aa0f7c2c782e0812b00bc02b83f102aa02ec0a08735012a16f47aa8fa70c063e5204ac0bb00ae05540a08735012a02dc0a18119002e054c14683ef23a5050e04688330b5905060a3811881770254017805702aa17ac0da85bd067d0256241811902820f7c017805707e205540a18095029e11e204ac14302e6015c1f883df041e04640a0802f17fa06a404a8407089202ec2a08281058a06420a7c31723a1050e08c8141029e050c1dd80df051a0fa20a7c05707e20f7c107814f063e015c1f88141005e070c1108f43058a114a0a7c05702aa12641f883df041e16f442f8f54828304641ef805707e205540a084810b1e0554240828f0e9615ca0a0c1bf07be0b6402b83f102aa0b8414f858f0912050453a843701be0a04218414380ae055423c82f714e900be01781990286046414781430232015c36381528287015c017852709f615ba028c4fb0ad900be08c8147005e050c06188f50182014402b8590805f050c0d18057005e050c1bb8574805f00bc028c1a3028500be36381430342053c00586b702321b043658289051e0d34028825b005e07ea0a7c05707e20f0c10c83de828704640a18147862e015c14781528287015c18b8311028605cc1e684fd20d641dc0a381890011051e02b817309fa41ac7f383f28013120c0b9805707e2084c7838f570b8a00220a1c15102570c5c0a980578232444c02b828f00ae1cc40a3907103de01c409585ad020a10c2095c0570e62051c0a780e70c3241c40f9812b256a235427383d7088618fc45e8f26825710c418e848303de015c39881470c3615741a8814302560f7a0f9c28f00ad07be1a883c2829f053c02b8289086d053e18e848300ae1cc40a3861b063a0d4412c8fad01ee12ac838814f04360f0c0a686cb1cc5053e02b87310c3641c418e835107920db40a7849b01ee3eb424a81f3018207ba0a3c31d06a2170c0a3814f0786120c14f845f086e05347788700829f0a2402b414780ae0a2402b828f028e0d440a791c306ad053e02b814709ce182c3988aeb0b5a0b7424481470b120d020a3c0570e620d4430e855d0aa6053c1ac82df028e0aec15a858307b21a0400f86c10c590d661a884c706ad053e02b87310c3a15740a74357863a0d441e183df086204ac24143559cb609d40e4431d86a2005c18e43538a9220543f6839086a33b9c02b43418c5e1b94426830f249a10c218ccefb040234b20e4cd2702f63aba02bc351053e005c08c85ad080e10dc333805708620d0416283d1039211242178221067a1e9c86385df01ce3484241828d062e0f0c0a683191e362a6c3dc43418232126c07b83408393101c00b84370b5a04641628449051a0f0c18e8f530906053418b8f1b1e422a6c220883703910d468898118869f13e480740f386fa31941a68e77094a12ec46280f2869b) (q (ReplayFast.packedGroup 6 0x3e4417e87670ac214ac70087811f1e1f3c5e940b1814a02c2065c1db03be3df2058cc91015d002602e8033001102be1ee80b881230c14682407f815e355c0ed8f6480af085c0ff8d04807b3dcc0ed8d58802b44cc7c5400f802a003c060803d03420e54107403d80ae00540078033065a134c86e815f02b205040f3803d0121015e00a800f00660cb426990dd02be05640a080570122088410d89ce80af003c01980c1002a0cb426990dd205e099c06a90150186232c0f0816105be257402b81b314ea295202bd015001e030c46581e1002e086c09c8f4503923df200bc015001e2e7c1d782be802b003c00a82c5173d00560078015058a09aa00ac187001e00cc1e888ed00fe0c54952800f0066061c1e881ef11da01fc00a8001002e405418a84271196030c0f082252176030405d80d501b60e140928617040a00744e180e1052e0f6c02b8a3d046e298202bc1e10aa2159411081d515aa36a200bc18711da08940198327021e015c0789002802b056c007c00f018a00e43a0815f0002005c00a85d107a20d2480a814b065a09f412083a301462cec80080b1039e2452058c00f018a00e400b801502b2057c0a080010ba2052c1a4832d04820074065901501c2387c1e880bb034a109c14e40178222083c70f4015801e03140ac815f02821d0401c80bb171e005c80a8e1f065a0694269850525460d2c959801525363f0c1db829d052a079c12d86b308fe42d200ac00f018a005c01c832d09a60d2c95980151c3e035c5c79015034a057c0008741017642ec07283a3181a049430b80b104362d8475589f6816306945068ad11fd22a1a00bcb8f001e03140ac815f028200040d0801705aa02c43638bbc8163003c06283990712057c000874101ae42ec03582d301620724185839119f234cc6b487e90f9e2e92058c1d5043e1672031c737245e0a72030c0bb135a26ac927897c807b086c1108148802f04341ea839c801f003c1d280b70162057c05f8063011e0eb401e80bb02b20504000847b21760a041ea88230476007400b89290436049430b8203150d003e01e80bf022213ec05a8061011e0cb4007828f02b2074c48985230235049e177839e801f044427d832d02c6003c86682e5043e07dc68180ff1a2100f601e8111024e05640df86c70121049e01e80bf00c3044427d81931dd6062413f860b028500f601e8d4116422c7c6ad80bf075a018c6b685fb00c22e3c4118d33016207b41069015203a01be1ea80b880c300f45908b1f026100f6030806300de076c01e8127104603d4651815907aa075a093c0bf00c6023c1d2812709f6173c1404127874a02fc031808f19460a0201ec06f017e0184031808f007a05641e8887c807b018c411834b0616134c0af803c80df01c403780bf00c2018c04783ad19123cdc6da8f7f03223c4429a8127228e01aa093cf7d191202fc031808f046207bc093801684630564031838703ad06466448b8f02630e941404061822213ec09882011e6e01840c88231063a3c42118c0bf0262080413486f7000a044479b8061032236d4011804909f6147c1998f8305b6017c16e8e390606061c21181f90d8e08c2181c0f704b242ac3c6901301be04b216ec1d3216d0b6e181806b10620fd427a8f8084d302fc80a8eeb0262080480a8c8719120e5c16d82dd04d242ec1ea82e485bb04647c24061990e06040bd80051e22018443641918262080405f8db502220b740c8819904023cdc7be80491e2214d47bf83178c1e0bea0c8c2011efa36d479b8049062e40546e48ccb25820644788860f0a6a3dfa18bc2011e6e36d47be81c503c224ca16ec6111f0904c60888f5b02620c0416e86111edd0b767ad8131060202fc6d78f2f022213ec03882dd1d9a070418b81431eda0c6c785831d8a4e06642b841438a4215ec188801f029e050c0da819109ad0c6e2fd9074862f0a340288f6d0a4e17ec83a8f0a85bb01c47ad81310602044405f8d971e160b740cf857485bb00fc7978f5b02220b741888f6d0bf641d40dc819f23990c4640f88fc826302fc6d78f5b071a1624775901502610bfe71880ff1cf105260a489ce85f7057c0ac814085f3057c363814085ef06941458e0e85d32e940f5817d0f1e1eac3b0428d8a420142106ccef1a460c846b44203a19a2944568820d05a506ee036886903b6162a066c1ef171e03cc05d834b217a3b8c0d0852f010a04941028709037603320ebc06310361d9a004c891001104d60f681d6822b018c08a4017826a005c27b8611023246dc2dd80030b6d04d64658135040604ac8b9800101ae1d041f084da826b140409a41479ef63cdc6fe8ba51e2104d610182e9028e05240a9828d02690bae175829a826b04d4824834b00ba4acc5954135971e232c80a8eb3034a142c09a42eb97020a5a174d037051a0034042834a85cb2f6c03542038a4a184488f84f7206e0a340068ee2802f232c00b41318aa20baa048d1730406044480a8e1f02c60bdc01080390aa207844ab82e500de01c41748db5000a38e47be813101221e02174c30104020e346d74203a2e6030c10182f9202a00cc81b855103c2255c17481ff1b5e0e347b542f9818209fc1da42038182030c8b98db5173e080a17bc611010a0142101cdfd1e6e3dec80a8033000a0cb481b8c350306141410187811f0217fc3e781d7174a) (ReplayFast.packedGroup 6 0x38bc434820104ee360c6958cf31a7604d46c04061801e018404781b280c3003c02584fb0aae06f4079832f1dd605bc1cc815b013d00de060800f01e60cbc8618036807745cc0074037a2e60d3a00dc2d9017600dc4d68099134624c401b80bb003626940078149135e00ec179898f05ea25a40d685a90d7e07cc0f7806107ce209409782b8803702ec01b89ad0132268c242800f029226bc01d82f3131e0bd44b480ef013a25f41418b3f12a60b8c191801a813b18dc3e88f930a75026618f800e8077003c18f80bb006e02644d2803b109a0c3c05d8037134626b400781f303de0f44030822d220a232406a808d0576191c04e86110c1a06744f69222813b0f4415d825303c100ee05d8037134602644d2800f135a03bc7ec8bfb1736201c4be862f0b12254c0f781a901c200ec06180bf01e2048a01dc0e105c6073401d4099817600dc4d686d1001e05244d780ef093a43a442a87771f6612245cd88c902b205fc18f83cf0abe268a01bc0ef013200dc177800f059e03e418489d10f8a0f44428809d0d9e0bbc48c86fa81330b4401b82ef01de003c0ac809901f20c243e38489063e4a64093827302fe26fc046858907aa02f44ac832503c6073484b40f1868a428c088409981de00dc92790d709d61f1c1398982806f003c0a489e7001e052407781f304ca263418f89c9167e258c17180370f8e2a6c7f18cb912f204dc4a582730422274c21a8f36806f003c0a481f304ca263418f89c9167e258c19182e305a23bdc184899f14460a0c00dc01b035a02642d486bf006d03be0f980ef05b2278a077c1f3001e052405d89ab02ca279418f89c501de12744e7809d04e60c1c66988551fe903be0ac82d1061209340a28126813b0304154816903e604ec4f183d102620b3c17783090f8e1ddc060818700be206c0ac81cf063e271c201866f1316035417181a9064a18bc0e8899d01de03c404e80890d9907460b482ef06121f243a686670d4a14dc93841cf92c22f3c18f89c6839335946ad83fb1a9506ce8b98618835f0ddc025800e80bb01743a1409f821a027a0d0ce3f01fa3a220cac1951dfe040c712419580320b4a0c8c4ff047d05d62928050811f0c5c02581a30a4213ec0de80f302d605643078e1f04920f74006808f0742031205ac1b50daa0cf40c885ed11be160405a81748323057c05b82ab0f360a84916418d939206bc4f0417590360a020b6c3d11b19058e4a4893f167e24ca00bc02f0d8e036400b4161935a20cc04ac0951359056e05a828882ab05ac3a0414b81464acc811414982a2053c0fd40ad89c202b475482ad0b3505161c5854e82870b240a1821703fe358a0a1cd5503b63d8a098c4c911a249c430781f8823b04cc80b824482373de47cc82011b09043e32b80d5035102861e9862305750246050809081b7141c4e6409181223442050c0a11cfa076c73c4085810a15ba06bc18702d20502048cd1703fe344a02bc09100ae38cc1008e3a80af024402b81db1c61028610082171d0900f606b803d014208046bb40d79f1a3d9c10b8d66814307fc01e404b805e05ac079804b017645cc05083eb07da036c2ba816d0a42186497080d681b7012c0b58001058205ac045802f009645cc05080bb01b60984000829b064e0fb41ee83eb01e605641f9811d0562061423d810f06fe0ad40638dc51e9e07140ee40db80960fb41f580a122e602ec079802f0c3a49b406bcb8707e60614159811c814302ec02580f3005e05ac05083eb07da0fcc08e8001056205ba037c23b021a01ba025c16b22e6012c1a7804b22e602ec079802f02d605641f583dd07da405412484f9053a0a6c08e80c50ffa0b2c15882b308f60e9c8cd861880cb017406b404ba2e600bc0b5804b0aea09847c6404b805e05ac2ba91730262019406d804b043a3d3a06dc11b01b604c2032c93f00ca2512098c0bb02d604c403289a2826302ec4d4411b805e45cc05d84e4821f15d47d340e58c3a186c2c480a708b5036e12e89de81af0ebc85e861a8197017446390bc8163009c5ea8783067502968b9861c809b034c05880d31abe032c6be8d6b1a8a013407f8d19023204ac5008d3702ea147c02a82c31af2029467d82930e79029659480a500be0e9c23d80d107a203d2069c0cb0092009402680a501fa034c0aa80d700e605cc05d917301b63a1c5f08e7305860a6c14e833b02f63a6411583551cca092c0ca918f04de063406281d10995036e5008f5502f63ca206bc0d301fa45cc74e804d0eaa4184024916d05ce0202069c10301fa0124012804d1d263d145008f1d0a3e05ec03987550f9e418476e91af045d032e6a880cb02063daa065d1731eed013606b80cb040208247be804d01a5035e02680cb1ebe087c18080d3a2e60d0a038c03902de387a026c0a500e2035c06d804d022e0df405780d31b3e208c0a2404d80e2013406dccb709f6173a026c15f01ae01c4052804d050202941a381591f0e11ec10f83dd1f35013680a80d700e20e941d180db171e0d1c7c388bf043e3e6c1f583ed1dde382c7d08f231f4639240268fb90ac1034e0698f8681af01c46b884fb01ae0cb40068ee301b7022c00740d79652029405c83dd001d01c603880cb801e02c68b98d7c80e3076c03880cb01162e3c058901507da05641f583dd1c7a03f40ed81df065e02946488f15000a)))) (q (q (ReplayFast.packedGroup 6 0x2e83087cf0a3e002a004c0010012352c0078e79020205ac7ad400f804238c40048d4b001e02fc6fc804318d23cb463380010b8205ac18f8111003200d41288f092566001495f905d008e000c0588f6103563d7a010c00f017e37e40048d4b1e5a000408180fd004a3d6c73c816922da03dc13a8f651e1214740bd873d21160c4a007c009018a003c0048d4b1eb604040818e791c62017c801827905b9003e8b98f66801300ec8b9800d1eba00047ad807d1e5a00240be8183004100260068f5d00123d8c2768f5b001e3d94350850f000201f47968fff1026204480987cf0182030c6fc8dad174a40cc010cf09000a00642ac82fe801300347ae8f5b001e3d94350850f000201f47968021248a00140c184ef1ffe204c8098c350011008611c800d1eba3d6c0078f650d42143c7968001208a09540028e31030613bc0168fff202e1932007c00d1eba000403b807d1e5a003c7b1802f0472448c1fa9045215e05e47188005005a01442fc85ff1ec200847af402f801e3d8c31180010a0a00ec355807d0cb61d640da807902a6018a007c00d1eba3d6c35184ed000201dc03e8f2d22463c24857817d1ffe20443e78ba5018237e2004c0c31b590006007804b000240540078033005e06948b9803d174e0022017c00f22e600ea000c057000200bc019800f22e600c202bc0f3001d00be00783dd00ae045c017917303ae0334033800880af00cc007917301c900ce01984fb001e012c2ab81bd01160f7407980590c220e0402b8e1e80b3003c8b98033001e186404784fb01e600ec0258557037a0f7403780c5073a430c0078335001100ce007808b0066387c8b98057a19a0022019c00f005e4514019405189de0472020c22903d6461201dc03b001e03041b5829e8017002c855403b86ea0024020803b00610106004803b00b200041128061173d00ee02c802f082a019406080cc806f04440ac819f0c4a1d1c922400b81d608ba004c00b000200dc00780b3001100de006803183de00c4007400d834606ba005c00f001614dc01e8037001a40540f7804b171e0692006cb350a6e003401e40378a6e00ea006c001005e0cdc441400b801e00dc02b8d770016149c29285231a76356408d840104be012c0b9809c8017015c59a8d77001e00bc00080510bde01740058d59066e07bc0258ee310462e3c0b98013001a010467e8d3b00e20e8c6c085191a923eec4238b5919e501c627d815907ca01d423d400b83de002a02ec0571aee003c59a800100ba018627d807e80bb003c02b8d77166a000402e4057801e015c1f6886880bb045c017852500e20cdc08a916680af015c100800f000200dc1f684fb00c20174641807f805e064c05c828d00eb0f4c26f405d84020fb403080fd005e0cdc0ba83ed00022f0c02e8071805e0cdc0ba81170c1601c48de40619c3e00340f780fd1dc638da02bc00f00770fb40dd40379d1e00dc5f48beb0076015c74081f700c1015e02b803b17d22fac1b88d1b043e01860578e9480bb061430c40578076045c1c48be917d63a5c0ed81ff03aa346c7408e9507d6104402e80cb1d423a8c0b98e9f09da1a7428a85f706a500ee0b58188806f0bec06c80371a36076c1008e971d0207bc1a3403781b2002474081ff173e3a5a019c28d032500c600083ed07ba012c0799173007a030401980750186089406780c7006e00c47c68e4b1c1a3d3c6e280dd071a020c0e28097072100c606191730182012c0188e051e8236f417481971e3500c60619173009605cc0ff8dfb1e6a36cc33a82e9073600c478740379f2a3ddc0ff8fa6804315ec0c8400b801e00dc00580f300c200ec432805703fe2c6c010800480af219459180211a4900ee030832f001600dc00783ed00ae0a9c0a1804b025208f40d2807f03fe00ec141827704ea35d40488401130500ee007803b0c3618747078155018901fe197800b006e07cc00783ed00ae012c0b982a70286158480988130252069403085ef1aba07c403f8d6704ee05443494061865e002c01b800f07da015c02580f30402085c6468c8b0042069407e910f012100860079015030a0292005c00f009613ec2ab81bd006e05cc079832f07ba0fac1f68061070240dc80a90cd0132008400589030402343c6a38d01033203ac2b0809f1f723b72010c09903ca003c07983dd009613ec2ab81bd00c20e0401b8155206e008486690150c160fb41f581730bde024c0028199015a068405e90d120ea2ec43c681c1202614b42628132817b398407e8e26815b17bc6b08d631a6204d46764093813207cc007804b00c2056407983dd09f6155c0de8589014e11ec2be8381006e055481b80210c22433480a80bb0c160fb41f5842f033205cc2f7809304b20a5c17581a70b7d024e10081e51a763b743c6878f20261fb41c88093056e33ac2b08cf08127404c08f80ad19fe34a468580c9108e024c44340ad838244cc4238d7e813307cc007804b00c2056407983dd09f6155c0de8589014e11ec2be8599070200dc81b8611219a182c1f68173013211bc056869304b209dc04e8869040234ea04fc3191df902760848edc813307cc007804b00c2056407983dd09f6155c0de8589014e11ec2be85990702055481b8611219a405405d860b07da0fac2df81cb17023aa404c90cb052d02660f9800f006e012c0b985ef0d26) (ReplayFast.packedGroup 6 0x1a00ac0bb02221b04005829d0222000400a81bf0aaa183c01040178016074a009c0010292096c16b400b801604ac17d400b8016004c20d818700be044427d800111a606f440d847b0112104c27d800111a60284489801e8027017c08884fb0002234c0de80f5216e056406880a107ee007c356814f0706008a007c1110002003c00988d304f21adc81d803301ee23048bd8233030e106c086815908f602ec14d82970d6e40ec05081a90d2210e412787050b09004e0078017004a0a1c00780170012004c003402581ee45ec0688d8c800f0004088855b0ad200940038021052d00960af811109f600042ad81bd0ad2017c00c83a7004636340fc83d7017e076418880b50e6d008e07a81590415005e00780090026044400080170176155414e815f0042183c0fd402182be044427d8faf09d1005e05d800f0012004c00ac00111e20a6c647811109f6057c0c98ad3010a018c0a0401382221b1c36081f90575003e088815905f2002c0ac801301ee003c0df4013860e0002007c1190222002c007819f02ae031405d800d050609c41078039022213ec073800503a6052c00187370e221e540088601009a3422008c987020a277a007c11102ae13ec2c8400d8002170416e816d063e03dc5d792b3050609c4001800f11e21cdc08c87108017031401c80bb022213ec00088d304f21adc01980f705360a5c01285690016203c18a8013063e028c001809b0d0a1c142868171036207d2005c00102221adc05d8279053615a407b8033004a0a5c00c83b3040a0aac79e8c4f214100260b692bc800f323c08884fb02be3ebc569814102ce1cda002c00b001a001467680bf19ee34fc01180090002001c00c80111a6205cc0f58028800f0024005800d000a33b405f8cf7009e34fc0118007002a000468983fd04461f748e3801702e60b1c19c8d30802f008c006800b000a33b400380bf09f600040ab8017095d0016011800d000e0084002819f0c4a004403540218016008c006808d018a00846b18d3f0012001c00a8001025200ac0e084f5005a0044689805307fa088c3ea90132066417440f92c08023003400380bb002200cc363829a805b008c00680070176002c004803100010086003802d000a00ac010402d807e067c4404021801a02340628023001634fc00380bb0012000409481c1005a0084018c56b058e05cc0008d310a3e0154151822904b21f5414b9013047204b2010c1e90016003469f8007004600041b28d3103da35840cd8020805b0034062802300160024000802d00620d94698905d005100c6011800d00160024000817300520b1c698402d801a207a014c51f00aa0a62006c00d000d005600083771ab5001e01180090002044403e80770182030c0038f7b1bfa36d4288804f010608a43eb87dd21a6471c055814703d23ff451640078046044406180c10012005400080071b4a36dc6c78d890a22006402782291b421f740be91c70e79001e00080071d0a3ce46ff8019009e020c789851f0081001e0008511005a311c6f98e6d009e020c00c82291dfa1f543eb87d90fba404c86987f3015600a40028179005613bc40482a30266001c178402980323bf408f800100ee01f48228559214e38a411a802907f21dcc090402d806a000403b807d006241140028c3509de00b201ac511000205f401a804f0106379c11440359ba600646f640318a2200040188dd31c06006441d8ded1022015485840318a22000402780831f7608a43eb87db21a62064055883b03d23c5c7fe9160802b008c08880c30182000403e80bb0012014c1fe80ff04461f5c3ed90d31032005400290450ab239047148e3b1b96362c41d86a309da14440418257042602aa00ac0ff0002014c1fe82230faa404c018807d0076396400a40319c5238ec61a8d8a802b000402983fd044600540188da5030636da018c00100a60ff411187d721a600c40548dfe8063000402983fd04461f5c86987d5202630d40548df2802b1f6c40c87d5202600c400a8f3910763cfa00acc35002900c66db883b1b7500b62888781202641844098227086a3ffa008c0090016008c00c8d3100aa147c000825904f200440e480868047002c8b980218076359a005c02122e60084005806d00120444363802317b23a0c035803d0c4a03a4002829b0f0a0b1c74581771cc1008e010806d02221b1c0048049000200640118025000a4afc82e80730eae1d548099061000203dc1fc822f0176130c6f44025833e00b2011c01900da096413882790022010c95f8023004a067c3128649176600c4922401184e200640b9905d248a00fc312801107e60aec23a80d1006220d407180c48043002c0368009004204440fc803504b200f400c8279006e4afc82e8043805e3c444838f18807b09640368e6d1d0601ac3128005257e0604483802f1d1a09dc730403580da0084088800b001200cc7368e83059a01ac3128005257e05640c0890702823a340a786b70d2500ce0f780f6805f01240178000806320ac62f400f81b20002005c00b01ce01b400787ac805f07f476e400fa2e63d02005c00102d6002c0c0800501ce01b4007400b81ce01b400592bf0042003e088862500d5002e0008009009201cc3aa9061001e01b4080800b00423e0c0888f110d6e09dc0cc802d81760a6a010c16b0001003e200851b045d)) (q (ReplayFast.packedGroup 5 0xee410e87c7049a10b40bf808d027a10340e6840a802721d426e884f01be1d4c1dc8ecf002625ec145893680270a441428938802300040b5801b001a002400389c313be278459f842912ba261c0088291128a049c1268589071a02340098de312e5004e18682110f8e09cc1428baf01b639b2008c00102d6006c4f0800902b202ec39b89dd01ae13ac4e6400d80120b3c000816b0036056400380bb029e096c00689c313be277459f924f12ba261c8bc8a1f12e60c2413687fb073e1f1c317808d0b120e3465c892d1c9a04fc00989450422429a006c009000e00340088015938e22b44b04011800205ac00d8007001a04e40048489173620cc427808d0ea60ee4593816300fa031405b800705da452c4a6400d817600040b5815904b6053c00482cf000e00344e289c7249e12244c09179144a25b4184839f253208543e38589011a10b4139892d1c9a04fc4df893f002610d48d9400d800205ac00d8009059e001c243800d01aa044c3bb877f0f8e213c8bc8b1705790036000816b0036056412d8009059e001c00689e3001e262c8bc84b112ee0c243fd82150f8e1f2c04687770f321d3c103866f025204dc09f89490a82063c0c581c7020605342e18f43133a2bfc647400f890e100c9428329096208742328948801b00040b5801b0012163443a883314ea213c04680df0ea60ee47678b27001a24dc4bd846512c90036003820722f204dc49a4009800205ac00d8159000e02ec4d189a9001226b404a816110ea29d459f80a7011a212406a80df12a61e5c4be8207025204dc49d800d04b645e44d589690a82084c0c7818b00da040c0a682d305c2263c1388246801b00040b5801b001202ec0038095135a29d406f897d02c2023406a89a3167e254c1578159037e10340e68737001700741ea8b54801302ec000816b003626a400389a302b2000c0da8953021608b40db80a70eea25a442882df016e26ac00489a50fce23dc1e8833d19a6244c7e28385001601ec13140098176001c4d181b712d202dc4d790e9256e1be415285c3020e081410c815d1275001e18f8000800b002c08881d3000a1b1c3608baf03850016088800702ae031405d800b001a006401c800103a6052c00181b901ee096427d815901ce0014004814f191e004c3ca81730506067c00b800f002a1804121898700b600443f480df1c46307c70d40178002005c69e827b1a59005e0008045032a005401384f3005e03b428e8f3280230014000824300221fac00a802724e5005608880d3010238d472380691c410026088815701761cdc14f40078222005c0ac805f01ea0344005800907ee00943608015050e) (q (ReplayFast.packedGroup 3 0xb3c07c8011137e1f9c19e87a70cba001437d80c112310046005800f0012003486b87c70eee0bbc16780f9000622b4201866f12b2043c4a7400f800205ac00581b50006002400d800703190036000816b0016006c0018009000e27144ee88ad12bd002e000816b0176006c006800b0e6e0362005c011000205ac00d8009000e002c09c85bd001e2e6c419884f011a1d4c1dc816300fa15ac14880c517160bdc092400f800e0052005c011000205ac00d800d001205640038013138e279c007848705de262c23b87fb01aa023420681cd055e002a009c011000205ac006800902b2001c00989c901f610a44c08291127e) (ReplayFast.packedGroup 1 0x205ac00582df000205ac00580030012006c003800f21ae1f1c3bb800514e6270a002c007000205ac0078009001a435c3e2885105de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34016 : (runProg 6 (evenMask 217) (s34016,get4 s34016 0) p34016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1195 u88 88),Z5376,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨Z2856,(R Z7147 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z194,(R (R Z4218 u15 15) u79 79),Z194,Z194⟩,⟨(R u92 Z1440 92),Z5550,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z7369 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z574 12),Z4555,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1594 93),Z5954,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6752 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3237,(R Z7572 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1001,(R (R Z5238 u15 15) u79 79),Z1001,Z1001⟩,⟨(R u109 Z1906 109),Z6136,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3488,(R Z7800 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z1223,Z5427,Z1223,Z1223⟩,⟨Z2235,(R Z6418 u104 104),Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z7210,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4262,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1470 29),Z5597,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6630,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3060,(R Z7396 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4682,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1751 98),Z6004,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2602 113),(R Z6798 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3298,(R Z7617 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1031,(R (R Z5258 u15 15) u79 79),Z1031,Z1031⟩,⟨(R Z1974 u104 104),(R Z6168 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,(R Z6963 u104 104),Z2770,Z2770⟩,⟨Z3531,Z7833,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z1329 u28 28),Z5467,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2270 106),(R Z6458 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2976,(R Z7269 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4334,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1496 93),Z5675,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u104 104),Z6668,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u92 Z3093 92),(R Z7507 u88 88),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z930,(R (R Z5202 u15 15) u79 79),Z930,Z930⟩,⟨(R u103 Z1798 103),Z6046,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2646,(R Z6822 u88 88),Z2646,Z2646⟩,⟨Z3319,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z1107,(R (R Z5280 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2044,Z6228,Z2044,Z2044⟩,⟨Z2786,Z7017,Z2786,Z2786⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1381 u28 28),Z5505,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6488 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R Z7324 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u106 Z495 106),Z4434,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1530 93),Z5786,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R Z7543 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z969,(R (R Z5220 u15 15) u79 79),Z969,Z969⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨Z2669,(R Z6859 u104 104),Z2669,Z2669⟩,⟨Z3375,(R Z7772 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5309 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6276,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z2828,Z7089,Z2828,Z2828⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1199 u88 88),Z5381,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,Z6386,Z2217,Z2217⟩,⟨(R Z2865 u64 64),(R Z7157 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4234 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1446 92),Z5574,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6604 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3042,(R Z7373 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4575,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5968,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6759,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3258,(R Z7597 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z5244 u15 15) u79 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1924,Z6144,Z1924,Z1924⟩,⟨Z2734,(R Z6893 u104 104),Z2734,Z2734⟩,⟨Z3495,(R Z7804 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z4278,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5615,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6638,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7493 u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6012,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2612 113),Z6802,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3303,(R Z7626 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2020 103),Z6184,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2774,(R Z6976 u88 88),Z2774,Z2774⟩,⟨Z3546,Z7844,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1336 92),Z5475,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2276,(R (R Z6464 u88 88) u104 104),Z2276,Z2276⟩,⟨Z2983,Z7278,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z408 1),Z4355,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u92 Z3097 92),(R (R Z7511 u64 64) u88 88),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z934,(R (R Z5206 u15 15) u79 79),Z934,Z934⟩,⟨(R u103 Z1809 103),(R Z6054 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2650,(R (R Z6828 u64 64) u88 88),Z2650,Z2650⟩,⟨Z3327,(R (R Z7672 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1117,(R (R Z5284 u15 15) u79 79),Z1117,Z1117⟩,⟨(R (R Z2054 u8 8) u39 39),Z6240,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2809,Z7039,Z2809,Z2809⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4198 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1385 u28 28),Z5517,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2318 109),(R Z6572 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R Z7331 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z516 12),Z4475,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨Z2522,Z6714,Z2522,Z2522⟩,⟨Z3197,Z7547,Z3197,Z3197⟩⟩,⟨⟨Z983,(R (R Z5224 u15 15) u79 79),Z983,Z983⟩,⟨(R u98 Z1847 98),Z6094,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2673,Z6863,Z2673,Z2673⟩,⟨Z3386,Z7776,Z3386,Z3386⟩⟩,⟨⟨Z1148,Z5313,Z1148,Z1148⟩,⟨(R u106 Z2175 106),(R Z6290 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2832 103),Z7093,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1206,Z5406,Z1206,Z1206⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨Z2877,(R Z7169 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4242 u15 15) u79 79),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u92 Z1454 92),Z5579,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6612 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3047,Z7377,Z3047,Z3047⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4598,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5980,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2578 49),Z6770,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3263,(R Z7605 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z5248 u15 15) u79 79),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1946 u34 34),Z6152,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2750,Z6946,Z2750,Z2750⟩,⟨Z3503,(R Z7809 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z5442,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2249 12),Z6434,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2947,(R Z7257 u104 104),Z2947,Z2947⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4310,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1487 93),Z5623,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6651 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3083,Z7497,Z3083,Z3083⟩⟩,⟨⟨Z906,Z4727,Z906,Z906⟩,⟨Z1774,Z6020,Z1774,Z1774⟩,⟨(R u113 Z2616 113),(R Z6810 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3308,(R Z7655 u88 88),Z3308,Z3308⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6200,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2778,Z7004,Z2778,Z2778⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1347 92),Z5495,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2285,(R Z6472 u88 88),Z2285,Z2285⟩,⟨(R u106 Z2988 106),(R Z7308 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5739,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7534,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,(R (R Z5210 u15 15) u79 79),Z954,Z954⟩,⟨Z1824,(R Z6070 u104 104),Z1824,Z1824⟩,⟨Z2654,Z6851,Z2654,Z2654⟩,⟨Z3337,(R Z7678 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z1127,(R (R Z5301 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6248 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2817,(R Z7056 u88 88),Z2817,Z2817⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4206 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u92 Z1392 92),Z5526,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2322 109),Z6580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,(R Z7337 u88 88),Z3017,Z3017⟩⟩,⟨⟨Z558,Z4515,Z558,Z558⟩,⟨(R u29 Z1564 29),Z5859,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6728,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3207,Z7553,Z3207,Z3207⟩⟩,⟨⟨Z988,(R (R Z5230 u15 15) u79 79),Z988,Z988⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨Z2677,Z6869,Z2677,Z2677⟩,⟨Z3434,Z7784,Z3434,Z3434⟩⟩,⟨⟨Z1161,Z5323,Z1161,Z1161⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6354 u88 88),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z2841,(R Z7106 u64 64),Z2841,Z2841⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1214,Z5412,Z1214,Z1214⟩,⟨Z2230,(R Z6402 u88 88),Z2230,Z2230⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7203 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4250 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5584,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 Z2383 45),(R Z6620 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3051,Z7388,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4610,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5996,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6774,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3294,(R Z7610 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z5254 u15 15) u79 79),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u98 Z1957 98),Z6160,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2763,Z6952,Z2763,Z2763⟩,⟨Z3512,(R (R Z7817 u64 64) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3860,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨(R u12 Z2261 12),Z6442,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2970 u42 42),(R Z7265 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u103 Z342 103),Z4323,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1492 93),Z5657,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2471 80),Z6658,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u92 Z3088 92),(R Z7503 u88 88),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z921,(R (R Z5196 u15 15) u79 79),Z921,Z921⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨Z2640,Z6814,Z2640,Z2640⟩,⟨Z3313,(R (R Z7661 u88 88) u104 104),Z3313,Z3313⟩⟩,⟨⟨Z1095,(R (R Z5274 u15 15) u79 79),Z1095,Z1095⟩,⟨(R (R u103 Z2028 103) u104 104),Z6214,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2782,(R Z7011 u104 104),Z2782,Z2782⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z5500,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z6480 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2992 106),Z7314,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4410,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5776,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7539 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z960,(R (R Z5216 u15 15) u79 79),Z960,Z960⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨Z2662,(R Z6855 u64 64),Z2662,Z2662⟩,⟨Z3353,(R (R Z7687 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z1139,(R (R Z5305 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u109 Z2122 109),(R Z6263 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),(R Z7083 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3647⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4213 u15 15) u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 Z1396 92),Z5545,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,(R Z7362 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R Z562 u76 76),Z4538,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1581 93),Z5863,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6741,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),Z7562,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R (R Z5234 u15 15) u79 79),Z993,Z993⟩,⟨Z1864,Z6120,Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6874,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3454,(R Z7796 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1186,Z5347,Z1186,Z1186⟩,⟨Z2189,(R Z6370 u104 104),Z2189,Z2189⟩,⟨Z2847,(R Z7137 u104 104),Z2847,Z2847⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1196 u88 88),Z5378,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2210,Z6380,Z2210,Z2210⟩,⟨Z2859,(R Z7149 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4219 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1441 92),Z5554,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6598 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3035,(R Z7370 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z580 12),Z4566,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6755,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3242,(R Z7573 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z1002,(R (R Z5241 u15 15) u79 79),Z1002,Z1002⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6138 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6882 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3489,(R Z7801 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1224 u8 8),Z5428,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2236,(R Z6420 u104 104),Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z7213,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4266,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1473 29),Z5598,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z6632,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3066,(R Z7397 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6006,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2603 113),Z6799,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3299,Z7618,Z3299,Z3299⟩⟩,⟨⟨(R u92 Z1035 92),(R (R Z5259 u15 15) u79 79),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u103 Z2015 103),Z6170,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2771,(R Z6973 u88 88),Z2771,Z2771⟩,⟨Z3536,Z7834,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1330 u28 28),Z5469,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2271 106),(R Z6460 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2978 106),(R (R Z7271 u64 64) u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4346,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1497 93),Z5693,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z6670 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u92 Z3094 92),(R Z7508 u88 88),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z931,(R (R Z5203 u15 15) u79 79),Z931,Z931⟩,⟨Z1799,Z6048,Z1799,Z1799⟩,⟨Z2647,(R Z6823 u88 88),Z2647,Z2647⟩,⟨Z3320,(R Z7667 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1108,(R (R Z5281 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2047,(R Z6230 u64 64),Z2047,Z2047⟩,⟨Z2787,(R Z7021 u64 64),Z2787,Z2787⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4190 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1382 u28 28),Z5507,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3004,Z7325,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z505 106),Z4435,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1531 93),Z5787,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z6706 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z7544 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z971,(R (R Z5221 u15 15) u79 79),Z971,Z971⟩,⟨(R Z1839 u34 34),Z6088,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2670,(R Z6860 u104 104),Z2670,Z2670⟩,⟨Z3382,(R Z7773 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5310 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6278,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u103 Z2829 103),Z7090,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2218,Z6388,Z2218,Z2218⟩,⟨Z2867,Z7158,Z2867,Z2867⟩⟩,⟨⟨Z244,(R (R Z4235 u15 15) u79 79),Z244,Z244⟩,⟨(R u92 Z1448 92),Z5575,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6606 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3043,(R Z7374 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4578,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5974,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,Z6765,Z2575,Z2575⟩,⟨Z3259,Z7598,Z3259,Z3259⟩⟩,⟨⟨(R Z1011 u28 28),(R (R Z5245 u15 15) u79 79),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1934,Z6146,Z1934,Z1934⟩,⟨Z2736,(R Z6909 u104 104),Z2736,Z2736⟩,⟨Z3498,(R Z7805 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z5437,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨(R u113 Z2939 113),(R Z7231 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4294,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),Z5616,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6640,Z2435,Z2435⟩,⟨Z3079,Z7494,Z3079,Z3079⟩⟩,⟨⟨Z894,Z4714,Z894,Z894⟩,⟨(R u106 (R u98 Z1758 98) 106),Z6014,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3304,(R Z7629 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5265 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2021 103),(R Z6186 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2775,(R Z6977 u88 88),Z2775,Z2775⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 Z1344 92),Z5476,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u106 Z2279 106),(R Z6466 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2984 106),(R Z7282 u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z5701,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6678,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u92 Z3098 92),(R Z7531 u104 104),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z936,(R (R Z5207 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1815 u97 97),(R Z6056 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2651,(R Z6848 u104 104),Z2651,Z2651⟩,⟨Z3331,(R Z7673 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z1118,(R (R Z5298 u15 15) u79 79),Z1118,Z1118⟩,⟨(R (R Z2055 u8 8) u39 39),Z6242,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),(R Z7045 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3617⟩⟩,⟨⟨⟨Z139,(R (R Z4199 u15 15) u79 79),Z139,Z139⟩,⟨(R u92 Z1388 92),Z5518,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R Z7334 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z522 12),Z4479,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z5809,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6717,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3199,Z7548,Z3199,Z3199⟩⟩,⟨⟨Z984,(R (R Z5225 u15 15) u79 79),Z984,Z984⟩,⟨(R u98 Z1848 98),Z6096,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2674,Z6864,Z2674,Z2674⟩,⟨Z3388,Z7777,Z3388,Z3388⟩⟩,⟨⟨Z1154,Z5317,Z1154,Z1154⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z6292 u64 64),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R u103 Z2833 103),(R Z7094 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1208,Z5407,Z1208,Z1208⟩,⟨Z2223,Z6396,Z2223,Z2223⟩,⟨(R Z2887 u104 104),(R Z7176 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z257,(R (R Z4243 u15 15) u79 79),Z257,Z257⟩,⟨(R u92 Z1457 92),Z5580,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6614 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3048,Z7378,Z3048,Z3048⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5982 u88 88),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2579 49),(R Z6771 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3291,(R Z7606 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z1018,(R (R Z5249 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1948,Z6154,Z1948,Z1948⟩,⟨Z2754,(R Z6947 u88 88),Z2754,Z2754⟩,⟨Z3505,(R Z7810 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3856,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2251 12),Z6436,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,Z7259,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z332 72),Z4314,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1488 93),Z5642,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6652 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u92 Z3085 92),Z7498,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z907,(R (R Z5193 u15 15) u79 79),Z907,Z907⟩,⟨(R Z1786 u39 39),Z6024,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3310,(R Z7658 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6202 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2779,(R Z7008 u64 64),Z2779,Z2779⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1348 92),Z5496,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2293 u76 76),(R Z6474 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2989 106),Z7311,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z455,Z4382,Z455,Z455⟩,⟨(R u29 Z1505 29),Z5740,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z6686 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z957,(R (R Z5211 u15 15) u79 79),Z957,Z957⟩,⟨Z1825,(R Z6072 u104 104),Z1825,Z1825⟩,⟨Z2659,Z6852,Z2659,Z2659⟩,⟨Z3339,(R Z7680 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z1128,(R (R Z5302 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6258,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2818,(R Z7060 u104 104),Z2818,Z2818⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4207 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1393 92),Z5529,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2323 109),Z6582,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R Z7338 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4518,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5860,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R Z6730 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3208,Z7555,Z3208,Z3208⟩⟩,⟨⟨Z989,(R (R Z5231 u15 15) u79 79),Z989,Z989⟩,⟨(R u98 Z1858 98),Z6114,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2678,Z6871,Z2678,Z2678⟩,⟨Z3437,(R Z7786 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z1167,Z5328,Z1167,Z1167⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6356 u88 88),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2843,(R (R Z7110 u88 88) u104 104),Z2843,Z2843⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1216,Z5418,Z1216,Z1216⟩,⟨Z2231,(R Z6404 u88 88),Z2231,Z2231⟩,⟨(R (R Z2891 u88 88) u104 104),Z7206,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4251 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5585,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 Z2385 45),(R Z6624 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3052,Z7390,Z3052,Z3052⟩⟩,⟨⟨Z830,Z4614,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5998 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6778 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3295,(R (R Z7611 u64 64) u104 104),Z3295,Z3295⟩⟩,⟨⟨Z1025,(R (R Z5255 u15 15) u79 79),Z1025,Z1025⟩,⟨(R u98 Z1967 98),Z6162,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2764,Z6953,Z2764,Z2764⟩,⟨Z3514,Z7818,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,Z5459,Z1316,Z1316⟩,⟨(R u12 Z2262 12),Z6444,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2971 u42 42),(R Z7266 u104 104),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u103 Z345 103),Z4326,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1493 93),Z5668,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2474 80),Z6660,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3089,(R (R Z7504 u88 88) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z925,(R (R Z5197 u15 15) u79 79),Z925,Z925⟩,⟨(R Z1791 u39 39),Z6034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2642,(R Z6817 u64 64),Z2642,Z2642⟩,⟨Z3315,(R (R Z7662 u88 88) u104 104),Z3315,Z3315⟩⟩,⟨⟨Z1096,(R (R Z5275 u15 15) u79 79),Z1096,Z1096⟩,⟨(R u103 Z2029 103),Z6216,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2783,(R Z7013 u104 104),Z2783,Z2783⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u45 Z2303 45),(R Z6482 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,Z7315,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z465 14),Z4414,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1509 29),Z5783,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6694,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7540 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z962,(R (R Z5217 u15 15) u79 79),Z962,Z962⟩,⟨Z1835,Z6080,Z1835,Z1835⟩,⟨Z2664,(R Z6856 u104 104),Z2664,Z2664⟩,⟨Z3357,(R Z7769 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z1140,(R (R Z5306 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z6270,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,Z7086,Z2822,Z2822⟩,Z3649⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4214 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1402,Z5547,Z1402,Z1402⟩,⟨(R u109 Z2328 109),Z6590,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3030,Z7363,Z3030,Z3030⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4542,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1583 93),Z5864,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6743,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨(R Z3233 u64 64),(R Z7569 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z995,(R (R Z5235 u15 15) u79 79),Z995,Z995⟩,⟨(R Z1869 u104 104),(R Z6122 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),Z6876,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3455,(R Z7797 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z1187,Z5357,Z1187,Z1187⟩,⟨Z2197,(R Z6372 u104 104),Z2197,Z2197⟩,⟨Z2850,(R Z7144 u64 64),Z2850,Z2850⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1197 u88 88),Z5379,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨(R Z2861 u64 64),(R (R Z7151 u64 64) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4230 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1443 92),Z5572,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2337 45),(R Z6600 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R Z7371 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4570,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5958,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6756 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3244,(R Z7575 u88 88),Z3244,Z3244⟩⟩,⟨⟨Z1005,(R (R Z5242 u15 15) u79 79),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6140 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2726 113),(R Z6883 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3491,(R (R Z7802 u64 64) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1226 u8 8),Z5429,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2237,Z6422,Z2237,Z2237⟩,⟨(R u113 Z2928 113),(R Z7215 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4274,Z300,Z300⟩,⟨(R u29 Z1474 29),Z5608,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6634,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7489 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6008,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3301,(R Z7622 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5262 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2016 103),Z6178,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R (R Z6974 u88 88) u104 104),Z2772,Z2772⟩,⟨Z3540,Z7835,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),Z5471,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2273,(R (R Z6462 u88 88) u104 104),Z2273,Z2273⟩,⟨Z2979,Z7272,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4350,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1498 93),Z5695,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),(R Z6672 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3095,(R Z7509 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z932,(R (R Z5204 u15 15) u79 79),Z932,Z932⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨Z2648,(R Z6824 u88 88),Z2648,Z2648⟩,⟨Z3321,(R Z7668 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z1111,(R (R Z5282 u15 15) u79 79),Z1111,Z1111⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6232 u64 64),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2796,(R Z7026 u64 64),Z2796,Z2796⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4194 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1383 u28 28),Z5511,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,Z7327,Z3005,Z3005⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4446,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),Z5788,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3183,(R (R Z7545 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z979,(R (R Z5222 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1844 u34 34),Z6090,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2671,(R Z6861 u104 104),Z2671,Z2671⟩,⟨Z3384,(R Z7774 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z1146,(R (R Z5311 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u106 (R u98 Z2173 98) 106),Z6280,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨(R u103 Z2830 103),Z7091,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5404,Z1203,Z1203⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨Z2868,(R Z7162 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z247,(R (R Z4238 u15 15) u79 79),Z247,Z247⟩,⟨(R u92 Z1450 92),Z5576,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2357 109),(R Z6608 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,(R Z7375 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4583,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5976,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),Z6766,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3260,Z7602,Z3260,Z3260⟩⟩,⟨⟨(R Z1013 u28 28),(R (R Z5246 u15 15) u79 79),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1940,Z6148,Z1940,Z1940⟩,⟨Z2748,Z6918,Z2748,Z2748⟩,⟨Z3500,(R (R Z7807 u64 64) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5439,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,⟨Z2942,(R Z7235 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z4302,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),Z6644,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3080,Z7495,Z3080,Z3080⟩⟩,⟨⟨Z904,Z4722,Z904,Z904⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6016,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z6806 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3305,(R (R Z7652 u88 88) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R Z6188 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2776,(R Z7001 u104 104),Z2776,Z2776⟩,⟨Z3563,(R Z7848 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1345 92),Z5477,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u106 Z2280 106),(R Z6468 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2985,Z7285,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),Z5713,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2498 49),Z6680,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3099,Z7532,Z3099,Z3099⟩⟩,⟨⟨Z941,(R (R Z5208 u15 15) u79 79),Z941,Z941⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨Z2652,Z6849,Z2652,Z2652⟩,⟨Z3333,(R Z7674 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z1119,(R (R Z5299 u15 15) u79 79),Z1119,Z1119⟩,⟨(R Z2056 u8 8),Z6244,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2815,Z7054,Z2815,Z2815⟩,Z3618⟩⟩,⟨⟨⟨Z141,(R (R Z4202 u15 15) u79 79),Z141,Z141⟩,⟨(R u92 Z1390 92),Z5519,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2320 109),Z6576,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R (R Z7335 u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z528,Z4502,Z528,Z528⟩,⟨(R u29 Z1555 29),Z5815,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6723 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3205,Z7550,Z3205,Z3205⟩⟩,⟨⟨Z985,(R (R Z5226 u15 15) u79 79),Z985,Z985⟩,⟨Z1852,(R Z6100 u64 64),Z1852,Z1852⟩,⟨Z2675,Z6865,Z2675,Z2675⟩,⟨Z3390,Z7778,Z3390,Z3390⟩⟩,⟨⟨Z1155,Z5318,Z1155,Z1155⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6350,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2835,(R Z7099 u104 104),Z2835,Z2835⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,Z5409,Z1210,Z1210⟩,⟨Z2224,(R Z6398 u64 64),Z2224,Z2224⟩,⟨(R Z2888 u88 88),(R Z7180 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4246 u15 15) u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5581,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2363 109),(R Z6616 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3049,(R Z7382 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4606,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u92 Z1645 92),(R Z5984 u88 88),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2586 49),Z6772,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3292,(R Z7607 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z1019,(R (R Z5252 u15 15) u79 79),Z1019,Z1019⟩,⟨(R Z1949 u34 34),Z6156,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2757,Z6950,Z2757,Z2757⟩,⟨Z3506,(R (R Z7811 u64 64) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2252 12),Z6438,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2957,Z7260,Z2957,Z2957⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4318,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1490 93),Z5644,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6654,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3086,Z7499,Z3086,Z3086⟩⟩,⟨⟨Z908,(R (R Z5194 u15 15) u79 79),Z908,Z908⟩,⟨(R Z1787 u39 39),(R Z6026 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,Z6812,Z2626,Z2626⟩,⟨Z3311,(R (R Z7659 u64 64) u88 88),Z3311,Z3311⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6210,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2780,(R Z7009 u104 104),Z2780,Z2780⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1349 92),Z5497,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2297 45),(R Z6476 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z7312 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z459,Z4386,Z459,Z459⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5747,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),(R Z6688 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7537,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z958,(R (R Z5212 u15 15) u79 79),Z958,Z958⟩,⟨Z1826,Z6074,Z1826,Z1826⟩,⟨Z2660,Z6853,Z2660,Z2660⟩,⟨Z3351,(R (R Z7681 u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z1131,(R (R Z5303 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6260,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2819 103),Z7064,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4210 u15 15) u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 Z1394 92),Z5531,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2324 109),Z6584,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,(R Z7339 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4530,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5861,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6739,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,(R Z7556 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z990,(R (R Z5232 u15 15) u79 79),Z990,Z990⟩,⟨(R u98 Z1859 98),Z6116,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2679,Z6872,Z2679,Z2679⟩,⟨Z3451,Z7789,Z3451,Z3451⟩⟩,⟨⟨Z1170,Z5330,Z1170,Z1170⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6366,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2844,(R Z7111 u88 88),Z2844,Z2844⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1219,Z5425,Z1219,Z1219⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7207 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z285 72),Z4254,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5592,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u45 Z2394 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R Z7391 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4618,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6794 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3296,Z7613,Z3296,Z3296⟩⟩,⟨⟨(R u92 Z1029 92),(R (R Z5256 u15 15) u79 79),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u98 Z1968 98),Z6164,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2768,Z6955,Z2768,Z2768⟩,⟨Z3528,(R Z7822 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3864,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨(R Z2263 u42 42),(R Z6446 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2973,(R Z7267 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z380 72),Z4330,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1494 93),Z5669,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),Z6662,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u92 Z3091 92),(R Z7505 u88 88),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z926,(R (R Z5198 u15 15) u79 79),Z926,Z926⟩,⟨(R u103 Z1796 103),Z6036,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2644,(R Z6820 u88 88),Z2644,Z2644⟩,⟨Z3316,(R (R Z7663 u88 88) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z1101,(R (R Z5276 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2041,Z6218,Z2041,Z2041⟩,⟨Z2784,(R (R Z7015 u64 64) u104 104),Z2784,Z2784⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1378,Z5502,Z1378,Z1378⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6484 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2999,Z7316,Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4426,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5784,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),Z6696,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R Z7541 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z967,(R (R Z5218 u15 15) u79 79),Z967,Z967⟩,⟨Z1836,Z6082,Z1836,Z1836⟩,⟨Z2665,(R Z6857 u104 104),Z2665,Z2665⟩,⟨Z3359,(R Z7770 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5307 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6272,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u103 Z2823 103),(R Z7087 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3651⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4215 u15 15) u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1406,Z5548,Z1406,Z1406⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3031,Z7364,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z567 12),Z4546,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1590 93),Z5866,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R Z6747 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R (R Z7570 u88 88) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z996,(R (R Z5236 u15 15) u79 79),Z996,Z996⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6877 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3456,(R Z7798 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z1192,Z5358,Z1192,Z1192⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨Z2852,(R Z7145 u104 104),Z2852,Z2852⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1198 u88 88),Z5380,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2214,Z6384,Z2214,Z2214⟩,⟨(R Z2862 u64 64),Z7154,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4231 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1444 92),Z5573,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6602 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3038,(R Z7372 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4574,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5960,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6758,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3245,(R (R Z7577 u64 64) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z1008,(R (R Z5243 u15 15) u79 79),Z1008,Z1008⟩,⟨(R u109 Z1917 109),Z6142,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6887,Z2731,Z2731⟩,⟨Z3493,(R Z7803 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1227 u8 8),Z5433,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z7219 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4275,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1477 29),Z5613,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z6636,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7492,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4698,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6010,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3302,Z7625,Z3302,Z3302⟩⟩,⟨⟨Z1042,(R (R Z5263 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u103 Z2019 103),Z6182,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,(R Z6975 u88 88),Z2773,Z2773⟩,⟨Z3545,(R Z7836 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1335 92),Z5472,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2274,(R (R Z6463 u88 88) u104 104),Z2274,Z2274⟩,⟨(R u106 Z2982 106),Z7273,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨(R u93 Z1499 93),Z5696,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u92 Z3096 92),(R Z7510 u88 88),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z933,(R (R Z5205 u15 15) u79 79),Z933,Z933⟩,⟨(R u103 Z1808 103),Z6052,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,(R Z6826 u88 88),Z2649,Z2649⟩,⟨Z3325,(R Z7669 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1114,(R (R Z5283 u15 15) u79 79),Z1114,Z1114⟩,⟨(R (R Z2053 u8 8) u39 39),Z6238,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2802,Z7029,Z2802,Z2802⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4195 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1384 u28 28),Z5516,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6570 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3006,Z7328,Z3006,Z3006⟩⟩,⟨⟨Z512,Z4463,Z512,Z512⟩,⟨(R u93 Z1535 93),Z5804,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6712 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3195,Z7546,Z3195,Z3195⟩⟩,⟨⟨Z980,(R (R Z5223 u15 15) u79 79),Z980,Z980⟩,⟨(R u98 Z1846 98),Z6092,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2672,(R (R Z6862 u64 64) u104 104),Z2672,Z2672⟩,⟨Z3385,(R (R Z7775 u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5312 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2174 106),Z6288,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2831,Z7092,Z2831,Z2831⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z5405,Z1205,Z1205⟩,⟨Z2220,Z6392,Z2220,Z2220⟩,⟨Z2871,Z7165,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4239 u15 15) u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1452 92),Z5578,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2358 109),(R Z6610 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3046,(R (R Z7376 u64 64) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4586,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5978,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6767 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3261,(R Z7604 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z1015 u28 28),(R (R Z5247 u15 15) u79 79),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1945 u34 34),Z6150,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2749,(R Z6924 u104 104),Z2749,Z2749⟩,⟨Z3501,(R Z7808 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5441,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z6432,Z2242,Z2242⟩,⟨Z2946,(R (R Z7237 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z329 72),Z4306,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1486 93),Z5621,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6648,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u92 Z3082 92),Z7496,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z905,Z4726,Z905,Z905⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3307,(R Z7653 u88 88),Z3307,Z3307⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2023 103),Z6198,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2777,Z7002,Z2777,Z2777⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1346 92),Z5478,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u106 Z2282 106),(R Z6470 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2986 106),Z7307,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5716,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2501 49),Z6682,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩,⟨⟨Z953,(R (R Z5209 u15 15) u79 79),Z953,Z953⟩,⟨Z1823,Z6068,Z1823,Z1823⟩,⟨Z2653,Z6850,Z2653,Z2653⟩,⟨Z3335,(R (R Z7677 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z1121,(R (R Z5300 u15 15) u79 79),Z1121,Z1121⟩,⟨Z2083,(R Z6246 u88 88),Z2083,Z2083⟩,⟨(R u103 Z2816 103),Z7055,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4203 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u92 Z1391 92),Z5522,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z7336 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z554,Z4507,Z554,Z554⟩,⟨(R u29 Z1557 29),Z5857,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6724,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3206,Z7552,Z3206,Z3206⟩⟩,⟨⟨Z986,(R (R Z5229 u15 15) u79 79),Z986,Z986⟩,⟨Z1853,Z6106,Z1853,Z1853⟩,⟨Z2676,(R Z6868 u64 64),Z2676,Z2676⟩,⟨Z3433,(R Z7781 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1158,Z5321,Z1158,Z1158⟩,⟨(R u106 Z2178 106),Z6352,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2840,Z7100,Z2840,Z2840⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1212,Z5411,Z1212,Z1212⟩,⟨Z2225,(R Z6400 u64 64),Z2225,Z2225⟩,⟨(R (R Z2889 u88 88) u104 104),Z7202,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4247 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5583,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨Z2382,(R Z6618 u104 104),Z2382,Z2382⟩,⟨Z3050,(R Z7387 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4607,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5994,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2587 49),Z6773,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3293,(R Z7609 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u92 Z1023 92),(R (R Z5253 u15 15) u79 79),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u98 Z1956 98),Z6158,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2762,(R Z6951 u104 104),Z2762,Z2762⟩,⟨Z3510,(R (R Z7814 u64 64) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,Z5451,Z1304,Z1304⟩,⟨(R u12 Z2260 12),Z6440,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2959,(R Z7264 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4322,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1491 93),Z5648,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2468 80),Z6656,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u92 Z3087 92),(R Z7500 u64 64),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z920,(R (R Z5195 u15 15) u79 79),Z920,Z920⟩,⟨(R Z1788 u39 39),(R Z6028 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,Z6813,Z2628,Z2628⟩,⟨Z3312,(R (R Z7660 u88 88) u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1091,(R (R Z5273 u15 15) u79 79),Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),Z6212,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2781,(R Z7010 u104 104),Z2781,Z2781⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R Z6478 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2991 106),Z7313,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4402,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1507 29),Z5759,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6690,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7538 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z959,(R (R Z5213 u15 15) u79 79),Z959,Z959⟩,⟨Z1827,Z6076,Z1827,Z1827⟩,⟨Z2661,Z6854,Z2661,Z2661⟩,⟨Z3352,(R (R Z7684 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z1138,(R (R Z5304 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u109 Z2121 109),(R Z6262 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z7082,Z2820,Z2820⟩,Z3645⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4211 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1395 92),Z5538,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3026,(R (R Z7342 u64 64) u88 88),Z3026,Z3026⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4534,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),Z5862,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R Z6740 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩,⟨⟨Z992,(R (R Z5233 u15 15) u79 79),Z992,Z992⟩,⟨(R u98 Z1860 98),Z6118,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2680,(R Z6873 u64 64),Z2680,Z2680⟩,⟨Z3452,(R Z7790 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1172,Z5336,Z1172,Z1172⟩,⟨(R u106 Z2185 106),Z6368,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2846,(R (R Z7117 u64 64) u88 88),Z2846,Z2846⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3818,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1222 u8 8),Z5426,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2234,Z6416,Z2234,Z2234⟩,⟨Z2893,Z7209,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z286 72),Z4258,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1468 29),Z5593,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3055,(R Z7394 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4679,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6002,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2591 49),Z6797,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3297,Z7614,Z3297,Z3297⟩⟩,⟨⟨(R u92 Z1030 92),(R (R Z5257 u15 15) u79 79),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u98 Z1969 98),(R Z6166 u64 64),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2769,Z6957,Z2769,Z2769⟩,⟨Z3530,Z7825,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3866,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1328 u28 28),Z5464,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2269 106),(R Z6448 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2975 106),(R Z7268 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4331,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1495 93),Z5671,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2480 80),Z6666,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3092,(R Z7506 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z927,(R (R Z5199 u15 15) u79 79),Z927,Z927⟩,⟨(R u103 Z1797 103),Z6038,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2645,(R (R Z6821 u88 88) u104 104),Z2645,Z2645⟩,⟨Z3317,(R (R Z7664 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z1106,(R (R Z5279 u15 15) u79 79),Z1106,Z1106⟩,⟨Z2042,Z6220,Z2042,Z2042⟩,⟨Z2785,Z7016,Z2785,Z2785⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,Z5503,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6486 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3000,(R Z7320 u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4431,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1528 93),Z5785,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R Z7542 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z968,(R (R Z5219 u15 15) u79 79),Z968,Z968⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨Z2667,(R Z6858 u104 104),Z2667,Z2667⟩,⟨Z3373,(R Z7771 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5308 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2165 106),Z6274,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2827 103),Z7088,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3656⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4217 u15 15) u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1412,Z5549,Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z6594,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,Z7366,Z3032,Z3032⟩⟩,⟨⟨(R u12 Z569 12),Z4550,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1592 93),Z5935,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6750,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z7571 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,(R (R Z5237 u15 15) u79 79),Z999,Z999⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6878,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3458,(R Z7799 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z1193,Z5359,Z1193,Z1193⟩,⟨Z2199,Z6376,Z2199,Z2199⟩,⟨Z2853,(R Z7146 u104 104),Z2853,Z2853⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34016 ok34016)
