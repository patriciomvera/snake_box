import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 117653515862040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705568816) (lf 10403020812) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990891) (lf 936839992024809494) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 107213926793240) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 8264961085922410414108) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 15838961772) (lf 119311039013061) (lf 119311039013061)) (node (lf 59930564993069) (lf 127557845188696) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3154239495) (lf 13087637548) (lf 3154239495) (lf 3154239495)) (node (lf 3557187603) (lf 819754091852234792) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 1108013062084804712) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658018415) (lf 8560181070686570725444) (lf 8658018415) (lf 8658018415))) (node (node (lf 954862087519248516) (lf 6420169578360718196752) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953443865) (lf 116559910174766) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037)) (lf 3326245))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 819754091852234776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9529679886) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174032212100) (lf 878296495806578716) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 783713199668396062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 630859) (lf 91269867372582) (lf 630859) (lf 630859)) (node (lf 131407344877742) (lf 828752495148138532) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 14227767336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 6789068426640514777096) (lf 65426915254295) (lf 65426915254295)) (node (lf 3293443) (lf 1099005866386817128) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532423) (lf 963849490866176016) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 972854491231944716) (lf 6241820701) (lf 6241820701)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 963886874261880856) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839069255) (lf 747682760227078164) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 15838576688) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 7084360459103108497438) (lf 25841409253391) (lf 25841409253391)) (node (lf 183625824419910) (lf 129752774836272) (lf 183625824419910) (lf 183625824419910)) (node (lf 1990771) (lf 1153035864957255718) (lf 1990771) (lf 1990771))) (node (node (lf 114358941237388) (lf 12886237248) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 129751499767816) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 48932092846101) (lf 864770298393133072) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 193522637217884) (lf 129751902421006) (lf 193522637217884) (lf 193522637217884)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 85767007567900) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 1044920335768289302) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760168) (lf 127556503011396) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95118293049477) (lf 1597480) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 8265096195010743402526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1153029267149291588) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153040260453302320) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 7305793433487435923464) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 85767007469592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 10402988040) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 129752305074196) (lf 876647) (lf 876647)) (lf 3457353)))) (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 8191210140077751713934) (lf 810742494416699416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 7305739397988488773654) (lf 1990819) (lf 1990819))) (node (node (lf 22541666230281) (lf 100066497314840) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 17181139072) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429720636300764741676) (lf 140751984918616) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96216999387275) (lf 878307492130979886) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308936883) (lf 963870381587218472) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 76974940848136) (lf 134704738771093) (lf 134704738771093)) (node (lf 210014640652350) (lf 1153035866970521668) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 30238650343447) (lf 85771570872336) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416630964) (lf 100067638165556) (lf 12416630964) (lf 12416630964)) (node (lf 1827027) (lf 936831195260567564) (lf 1827027) (lf 1827027)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 963870381587218456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412128261) (lf 85221681004558) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 101166210285606) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960827576454) (lf 878300893853155356) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304812884133) (lf 6641602572536254922782) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 114360350629926) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936169) (lf 8560118002699601379364) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175837705) (lf 878307492667850806) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 6715398563727063498796) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 6789077433839769534472) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 9076843038133824847960) (lf 3482023) (lf 3482023))) (node (node (lf 963857191810515078) (lf 7084324422609508073488) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 12214435894) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1062963870664851468) (lf 15101304989) (lf 15101304989)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 6346391615862070296604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 891797948303196180) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 17180917808) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 864780749256523806) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 7822239229252087496734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085524113) (lf 114361558589496) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 1044936275599491120) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 6789140484234552836104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408145)) (node (node (lf 10330573028832560971784) (lf 954842291477512208) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548469) (lf 123158724870216) (lf 1548469) (lf 1548469)) (node (lf 123709890961617) (lf 1062927584633159694) (lf 123709890961617) (lf 123709890961617)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 6420241642551826022428) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 11141341222) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353596925313064) (lf 13960265798) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 774704907479523466) (lf 878297596391964716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189365777) (lf 783720896249823272) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972369429) (lf 1071965573368102982) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805995245751) (lf 936857586492817464) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 83418980840614172431630340) (lf 79167521751056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 98967723868206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 936857583271591944) (lf 123709622509781) (lf 123709622509781)) (lf 3522845)) (node (node (lf 103914386137229) (lf 774706000279355416) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 972891878654148628) (lf 942147) (lf 942147)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1008900880973791256) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 972862741059141644) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 972891878788366358) (lf 7047258181) (lf 7047258181))) (node (node (lf 79790579942186610048679940) (lf 5100822552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538393350181) (lf 963856087936237596) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 882795697320525860) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 140753058660456) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 11677319203) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 963875879145439272) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 7969624018563054534664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105537) (lf 1044949476047650886) (lf 2105537) (lf 2105537))) (node (node (lf 47830836371475) (lf 7084261372214724771856) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 13959790604) (lf 1728667) (lf 1728667)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1008911876090232856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 114359612325902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 130853024677926) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 878307490923020316) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 7895981169550786134046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 1071947981182058534) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906709713) (lf 114360349753382) (lf 15906709713) (lf 15906709713))) (node (node (lf 1225005488064806920) (lf 13087719478) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 91268592222216) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 13745439023113) (lf 7084333429808762830864) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 91268994875406) (lf 15101321431) (lf 15101321431)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 7895918118056491204636) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 1071941933398343700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 127555697705016) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 13087522846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 7822284265248361283614) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 114362363183131) (lf 1728595) (lf 1728595)) (node (lf 1675403390463279156) (lf 114362497417264) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14161191059) (lf 116561319460940) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 900814488574951468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 891787497708060680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522835)) (node (node (lf 221203) (lf 117657408552976) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 15033172044) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 82473304375316) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 7084333436405832597532) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147973) (lf 13154607172) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 135253218738246) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 900827139401121836) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605737) (lf 963864884028997672) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 127557308735592) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928128694) (lf 1044949475108126776) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516339626117) (lf 819734300642705424) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 7822284274044454305838) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 972891877848842248) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3473695)) (node (node (lf 990895282651873420) (lf 963857187447488536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 972862740790706184) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 101165136543766) (lf 1925349) (lf 1925349)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 864786790262095896) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 1098963530625744908) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209030) (lf 548888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1062939682415673380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909419) (lf 747687701318516772) (lf 909419) (lf 909419))) (node (node (lf 783705509597364358) (lf 864790095440904244) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 963880277192015912) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 7969633025762309292040) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 9076770970644182138950) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 783705503087001616) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 117659824472116) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 140746884644876) (lf 6510321749) (lf 6510321749)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 116553870311448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1071941932995690510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 13288128560) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 954848888547205148) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 108862053597232) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130857723298000) (lf 8560118003799113007142) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059465) (lf 954868679756505152) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 108860778528776) (lf 135804653084887) (lf 135804653084887)) (lf 3326217)) (node (node (lf 48929945346057) (lf 98965710602256) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 12885524544) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 783712100156768284) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 85222217875478) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 140749837434936) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 107214061027368) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 109961766567966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 118761215164464) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 963864884029259820) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 1152996279987863560) (lf 48934106603545) (lf 48934106603545)) (lf 3408153)) (node (node (lf 1269907) (lf 774704900767711256) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 698134917183275016) (lf 532543) (lf 532543)) (node (lf 1153045214564909264) (lf 9932505108) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260743))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1704091) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 15839395948) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497675) (lf 954870334929666092) (lf 2080497675) (lf 2080497675)) (node (lf 11215841098488869093392) (lf 900815587817930792) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 1044953871208480856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753864851644) (lf 1153035866165215288) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 954848892909928580) (lf 9663873040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 109962840309806) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159866671304) (lf 8707836055084459556872) (lf 123159866671304) (lf 123159866671304)) (lf 3195173)) (node (node (lf 1288063580369010710) (lf 98959536488472) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11806208975238779568176) (lf 1107970729612066824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 129752439291926) (lf 1925351) (lf 1925351)) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 999886538786652302) (lf 123151745089560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664571351088) (lf 738675560435449868) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925315) (lf 114359276011542) (lf 1925315) (lf 1925315))) (node (node (lf 13745036271623) (lf 95660598911000) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772000427) (lf 100066027552796) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 15973179502) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162339885) (lf 129756868477016) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3154370575) (lf 810743593928343587) (lf 3154370575) (lf 3154370575)) (node (lf 7717953587) (lf 954862082686615592) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237781) (lf 1071986464089030764) (lf 121510599237781) (lf 121510599237781)) (node (lf 210015311806574) (lf 972891881875374148) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 117659421818926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 81373255860236) (lf 1810643) (lf 1810643)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 963869282075574296) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 10403037198) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477))) (node (node (lf 900799099506311300) (lf 783712100156727324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 864777994169024542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996939) (lf 828753601303609382) (lf 5167996939) (lf 5167996939)) (node (lf 16040960233) (lf 972867685371478052) (lf 16040960233) (lf 16040960233))) (node (node (lf 9346855575561) (lf 12080144436) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 14362001448) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 936830095480487944) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326211) (lf 1153049061915361384) (lf 3326211) (lf 3326211))) (node (node (lf 118209782210711) (lf 1008885487810969616) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 105565330604086) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 936849886958518284) (lf 6241755165) (lf 6241755165)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 14227767320) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 85222083657748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 15972810800) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 8264952079822667284510) (lf 34637770711055) (lf 34637770711055)) (node (lf 183623408467982) (lf 130852286480432) (lf 183623408467982) (lf 183623408467982)) (node (lf 7986913395) (lf 9445777892120896274470) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237384) (lf 12885450816) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772796967) (lf 8264961094718503436332) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 130851011411976) (lf 135804116164807) (lf 135804116164807)) (lf 3293453)) (node (node (lf 48932092846089) (lf 8265006115321614434320) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581245) (lf 13422395464) (lf 1581245) (lf 1581245)) (node (lf 193522637217880) (lf 130851414065166) (lf 193522637217880) (lf 193522637217880)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 954848888546983964) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 1071941933532561430) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 129755526299716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 783720896249823267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 114362498113606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798647) (lf 1153049056546455600) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 936856483759947784) (lf 48933972287513) (lf 48933972287513)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 963856087935844376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 738675560167014408) (lf 516143) (lf 516143)) (node (lf 942183) (lf 135249863294996) (lf 942183) (lf 942183)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 864785690750451736) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 882790748511567884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 936849887629606934) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40133852274697) (lf 105557411520536) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 747687708499165220) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941739) (lf 129757942218856) (lf 1941739) (lf 1941739))) (node (node (lf 87420906365063) (lf 95662612267043) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 7231754255613330292744) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105473) (lf 8560262135479863541828) (lf 2105473) (lf 2105473))) (node (node (lf 47830836387863) (lf 711647908646338576) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886417590) (lf 8265006135112823734324) (lf 12886417590) (lf 12886417590)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 12214255640) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 828747553117241358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 13960003622) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960827576452) (lf 819740898585133084) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739076749) (lf 6715389548831227346974) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 972868789379727398) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927441) (lf 8707836070477622345764) (lf 16040927441) (lf 16040927441))) (node (node (lf 10035244958226898321416) (lf 12214255651) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103916265447589) (lf 7084333445201925619756) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 936831194992132104) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3514795)) (node (node (lf 963870386419851410) (lf 774698305845559312) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 8265096208204882935862) (lf 1466523) (lf 1466523)) (node (lf 1810645) (lf 8707836057283482812428) (lf 1810645) (lf 1810645)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 6420178592157042720796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 114359612375060) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 108863999754296) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 8264961087021922041886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399313) (lf 1071957876786708536) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 1153022668266995760) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 7896071249239915102252) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 6789149491433807593480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 1269787) (lf 1008885487811264528) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1008922871206674508) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 936849887092736014) (lf 141302345474265) (lf 141302345474265)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 774698305241579536) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 774704902915325980) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101460469257547055112) (lf 1269808) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257865) (lf 118760544075846) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 864785690750451752) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158341) (lf 1098987171132375110) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 7969885253729721565240) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626131) (lf 774698303697911824) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 7969885227341442498568) (lf 119311441764553) (lf 119311441764553)) (lf 3359007)) (node (node (lf 846763051944411276) (lf 783713199668314136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 882790748243132424) (lf 12953575583) (lf 12953575583)) (node (lf 942115) (lf 1062963871201722388) (lf 942115) (lf 942115)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 11543085080) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1044920335097200652) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1062963871335940118) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760533807327459983364) (lf 13086851096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1008892084881031196) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 891802896575283236) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941677) (lf 135255768875116) (lf 1941677) (lf 1941677))) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 1008911876090232872) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 8559919828922833928200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248821441) (lf 1153035867104739398) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832446984211) (lf 711647911062257680) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 1008905279020564532) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 118756651761676) (lf 1663131) (lf 1663131)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3228009) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 12885426200) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 972862741193359374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 135251071254566) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 900827138327379996) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124496039062568972) (lf 1098969578946330662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248919761) (lf 1044926379994775590) (lf 17248919761) (lf 17248919761))) (node (node (lf 1225005488064790536) (lf 105564055633984) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415315) (lf 9127198728) (lf 135804250415315) (lf 135804250415315)) (lf 3227913)) (node (node (lf 31337759301653) (lf 8264925050528321617936) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 9529851918) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 8264852999531353325596) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 10403102742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 129754720993336) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 94568939094056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 7896071241543333707806) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 114362363895876) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 972886377069330480) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 622659) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 7896107278036934131756) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 114358336487432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 221195) (lf 123154966773776) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 117661971955796) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 6789077440436839301140) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 107212048007184) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 783712102170083356) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 13288128539) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 140750776959046) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080514063) (lf 94563100622883) (lf 2080514063) (lf 2080514063)) (node (lf 26941055115281) (lf 1008900880973791272) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 129756331991148) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 1062963873617641528) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117108525670533) (lf 864770297587499024) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 7896071250339426730030) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687700) (lf 1044949471886901256) (lf 123159866687700) (lf 123159866687700)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 10603446296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1044920334828765192) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 108861718052886) (lf 1990885) (lf 1990885)) (lf 3277139)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 95662612267032) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1107970729880502284) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 11006246948) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209028) (lf 1597464) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90671650296583557193433100) (lf 117658213859356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262138234951729288) (lf 1071946881670430756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909359) (lf 6789149506826970382372) (lf 909359) (lf 909359))) (node (node (lf 783713206245908618) (lf 878307492533633076) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987297813) (lf 13422362664) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 8559928836122088685576) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 9076843028238220197958) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532435) (lf 819734300642836496) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 936838891842076684) (lf 6510321741) (lf 6510321741)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 117653516156952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 698140415546802196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1703984) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 783713201681711134) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449698375) (lf 13959913520) (lf 7449698375) (lf 7449698375)) (node (lf 140753462198480) (lf 972891879862108198) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114908697043081) (lf 963877535526600768) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 13959757832) (lf 122610110881943) (lf 122610110881943)) (lf 3457291)) (node (node (lf 48932092846103) (lf 7084369458605781860368) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (node (lf 1585337444088905816) (lf 13959806990) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128487) (lf 810733698323644444) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 882790749182656534) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 100059182333987) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 954849988058906654) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1062957274601717828) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 129756331606064) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107859607) (lf 1008900880974053420) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 936849886690082824) (lf 53332287348809) (lf 53332287348809)) (lf 3424537)) (node (node (lf 1269899) (lf 783712100156669976) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 698136016694919176) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 101165002326036) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3293511))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 8264952078723155656732) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 14496235547) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 15973613678) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 1008900885470511148) (lf 3154239499) (lf 3154239499)) (node (lf 11215908654132681342992) (lf 963865983540641832) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 1071975468972752984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753864720572) (lf 9076770962947600744504) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 954862087519248530) (lf 5829873768000938803216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542185) (lf 1008901980485681198) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 8781623031379431981064) (lf 761931) (lf 761931)) (lf 3227941)) (node (node (lf 1288063580369010702) (lf 109955994943512) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 96718788228421268288241712) (lf 698136016963354636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 135249997512726) (lf 1990887) (lf 1990887)) (lf 3473749))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 999903581552459926) (lf 327704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 747682759690207244) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 1107967979624464406) (lf 1925283) (lf 1925283))) (node (node (lf 22541129293831) (lf 107214061027352) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452171) (lf 864776895462899740) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 16509747227) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639370194860933196) (lf 130856380121176) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 81604190059559036492267526) (lf 819750800632234030) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 1108016360619688046) (lf 134704738771141) (lf 134704738771141)) (node (lf 210015311806526) (lf 1044949475913433156) (lf 210015311806526) (lf 210015311806526))) (node (node (lf 17044108140563) (lf 7822122127965194256400) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532897460) (lf 123156980039726) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 6789068428839538032652) (lf 1810635) (lf 1810635)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 12080021528) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 738675560569667598) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 135250937036836) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 783715955829489692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 900806791724859422) (lf 95119232770189) (lf 95119232770189)) (node (lf 614411) (lf 882796796832153638) (lf 614411) (lf 614411)) (node (lf 17248936173) (lf 1044925280483147812) (lf 17248936173) (lf 17248936173))) (node (node (lf 26939175854093) (lf 13087703092) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 15033172008) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 7969660047360073564168) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 1153055658985128052) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145159) (lf 9664004112) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 936857583540027404) (lf 15101305045) (lf 15101305045)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 14362001432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 828747553519894548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 16375513136) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 774708756708950046) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 183625824419854) (lf 882806692436803640) (lf 183625824419854) (lf 183625824419854)) (node (lf 7986896979) (lf 114361557778480) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358941221000) (lf 13087801408) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424767508531) (lf 100067101294636) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068487) (lf 135249057988616) (lf 135804653068487) (lf 135804653068487)) (lf 3162383)) (node (node (lf 10330573028832560988180) (lf 105562780467216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 135249460641806) (lf 123710025179345) (lf 123710025179345)) (lf 3506497))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 1008892084880736284) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 1098963531296833558) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 135253084520516) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 702640716170477700) (lf 783720904101576748) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189365801) (lf 117658348077086) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1044943975603830854) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1153056753127964720) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 702640708586242064) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 810743595539005486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 7969876220142187741192) (lf 53332287234073) (lf 53332287234073)) (lf 3473693)) (node (node (lf 10478164998020038606860) (lf 1008892084880637976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516127) (lf 747682759421771784) (lf 516127) (lf 516127)) (node (lf 843843) (lf 1153002877057630228) (lf 843843) (lf 843843)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 94563100622872) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 891797947766325260) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 7969822184643240591382) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926016521) (lf 105564055535640) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 90170355744804) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726061) (lf 130857453863016) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 95662612439086) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308953267) (lf 12214255656) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 7305541231908302716936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657838145) (lf 8781623064364780814404) (lf 8657838145) (lf 8657838145))) (node (node (lf 47830433718279) (lf 6346391609265000529936) (lf 47830433718279) (lf 47830433718279)) (node (lf 12886417588) (lf 105565196386356) (lf 12886417588) (lf 12886417588)) (node (lf 1826971) (lf 9395634188) (lf 1826971) (lf 1826971)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 105558217064472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 118758396592166) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 864780749122306076) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 7084324430306089467934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1044926383417786406) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936145) (lf 9445777891021384646692) (lf 17248936145) (lf 17248936145))) (node (node (lf 1224988445433233416) (lf 12215148598) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973625493) (lf 783720898263105580) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617969311018801217558) (lf 7969669054559328321544) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3547567)) (node (node (lf 963870385950048390) (lf 7822194185559232315408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 666610813397794830) (lf 14832803997) (lf 14832803997)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3162487) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 6715326497336932417564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 972862741596012564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 13960151096) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 10940039198) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 891820483057057819) (lf 15101206673) (lf 15101206673)) (node (lf 1108019665060905138) (lf 972885277557686320) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10134659219) (lf 116559171977292) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8265006130714777223212) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 936839991085285384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490065)) (node (node (lf 237595) (lf 9664299024) (lf 237595) (lf 237595)) (node (lf 1548461) (lf 14227767372) (lf 1548461) (lf 1548461)) (node (lf 141302345474257) (lf 936857583674245134) (lf 141302345474257) (lf 141302345474257)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 12349300792) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 127556637229126) (lf 15638241481) (lf 15638241481))) (node (node (lf 774704907479523460) (lf 878300894926897196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189333009) (lf 900814488306286632) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 1107994370387132486) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259798) (lf 9076689898154307928120) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108525670547) (lf 783705503086870544) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 8560181037701221892104) (lf 123709622509769) (lf 123709622509769)) (lf 3408159)) (node (node (lf 990878240020267148) (lf 810734797835190296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 891797947497889800) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1153035863749296148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 810743593928343576) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1153035863883513878) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605864921497911300) (lf 116553870237720) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 10469605404) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 972867689868099620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 135255903092846) (lf 15906676909) (lf 15906676909))) (node (node (lf 6420178585566483398790) (lf 13087653934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 12885426216) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 8560262136579375169606) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (node (lf 516123) (lf 12080218164) (lf 516123) (lf 516123)) (node (lf 999920077649821850) (lf 129751768203276) (lf 999920077649821850) (lf 999920077649821850)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 1008916274136809496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276696404162) (lf 1044920335231418382) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 12348489776) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 89620667269148) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 101165472088112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248886993) (lf 1153012772662280230) (lf 17248886993) (lf 17248886993))) (node (node (lf 79724190736521) (lf 105558217089088) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 101164197019656) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 48929945346069) (lf 95667175669776) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575901) (lf 963875879145537600) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 101164599672846) (lf 14967038111) (lf 14967038111)) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 86871887822876) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 738675561106538518) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 130854232637496) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 107213926793256) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 972885277557686299) (lf 5704933395) (lf 5704933395)) (node (lf 16443662549) (lf 1044943972181000240) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 1597516) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 109962706092076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 972852292208689160) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 1286299) (lf 711654505045000216) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 123159530176596) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 936831195797438484) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 954842291477438480) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 7895990175650529263644) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013063) (lf 13288824902) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726091) (lf 14497218648) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 94568939356204) (lf 3154255887) (lf 3154255887)) (node (lf 35737416605713) (lf 11543085096) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 130855843618926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985325) (lf 1071971072872398904) (lf 17248985325) (lf 17248985325))) (node (node (lf 117110136348821) (lf 79169937670160) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 8265006131814288850990) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647496) (lf 1153035862943989768) (lf 119311374647496) (lf 119311374647496)) (lf 3522847)) (node (node (lf 1302559) (lf 94560953106456) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 1071941932593037320) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876163) (lf 13959872534) (lf 1876163) (lf 1876163)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 963865983540641816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 698139315632504846) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 101166076067876) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 711654507528044572) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421184014633310388236) (lf 123155772080156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560262142083443769480) (lf 1098968479434702884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943791) (lf 8560036937906308562980) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206245908614) (lf 98961147322420) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 622632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 5534689829625983565832) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 1044953874765250648) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 864770297587630096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 864791189114060854) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 7969732107153134878732) (lf 6510321693) (lf 6510321693)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 123151745384472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 10403086356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986864231) (lf 14496235568) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 8264925058224903012382) (lf 61026184060967) (lf 61026184060967)) (node (lf 5033746447) (lf 118757658394672) (lf 5033746447) (lf 5033746447)) (node (lf 140753462165712) (lf 1062963872409681958) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 79724123619464) (lf 1008911880586788928) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (lf 3522827)) (node (node (lf 31337759285257) (lf 8264961079325340647440) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 116561118134336) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802136) (lf 118756785979406) (lf 193520556802136) (lf 193520556802136)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 891797948437413910) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 13960249412) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 123158389325864) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 1008893184392658974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1071964473856475204) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1044953867785797680) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 11543347244) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 7969822176946659196936) (lf 53332287348761) (lf 53332287348761)) (lf 3522841)) (node (node (lf 1286173) (lf 810733698323546136) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 698139315229851656) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 13959856148) (lf 843877) (lf 843877)) (lf 3342663))) (node (node (node (lf 13356032135) (lf 85766403489816) (lf 13356032135) (lf 13356032135)) (node (lf 3154468875) (lf 98966515908636) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125705) (lf 14496784472) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071986469458493610) (lf 16510484598) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 25840603750407) (lf 11544059948) (lf 25840603750407) (lf 25840603750407)) (node (lf 11215908654132681310224) (lf 1008901980485435432) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 1062977065811017832) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753327849660) (lf 936857587298123844) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 954862087049461892) (lf 702640709391581200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542169) (lf 11677564974) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 9076770936559321677832) (lf 680011) (lf 680011)) (lf 3260709)) (node (node (lf 10551816850382935736334) (lf 5100601368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601592) (lf 698139315498287116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 140747555733526) (lf 1892547) (lf 1892547)) (lf 3359063))))) (node (node (node (node (node (lf 286727) (lf 3178841) (lf 286727) (lf 286727)) (node (lf 999903581552459918) (lf 783720896249823256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 85221546786828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1153003976569258006) (lf 1990851) (lf 1990851))) (node (node (lf 40133315338247) (lf 98966985670680) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 16510050422) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933164) (lf 135254426697816) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 87420906365067) (lf 864786796906020910) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170899) (lf 12080021544) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 5460866824533992112136) (lf 119311307415701) (lf 119311307415701)) (node (lf 210015311740990) (lf 1098992671441977412) (lf 210015311740990) (lf 210015311740990))) (node (node (lf 17044108140551) (lf 8264843985735028801552) (lf 17044108140551) (lf 17044108140551)) (node (lf 105565532897460) (lf 8264961099116549947444) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 936830095748923404) (lf 1810587) (lf 1810587)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 100060658843672) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 747682759824424974) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 11140464678) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 810733699330375708) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125925) (lf 10603528222) (lf 130303739125925) (lf 130303739125925)) (node (lf 128656485138570) (lf 891803996086911014) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040960209) (lf 1153011673150652452) (lf 16040960209) (lf 16040960209))) (node (node (lf 26939175854089) (lf 864791194952532022) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573477) (lf 6641611587432091074604) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 82472499068936) (lf 65426781003799) (lf 65426781003799)) (node (lf 3449251) (lf 1153056758496755830) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 6420241635954756255760) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 1008906378532192310) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 972891878117277708) (lf 1843421) (lf 1843421)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652258) (lf 15033171992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 882790749048438804) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 16509747248) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 878296495940796446) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 7084369466302363254814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206729) (lf 891813891691561016) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 972878680487821360) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 109964249628744) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 864785691555921964) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 140746616209416) (lf 135804116066455) (lf 135804116066455)) (lf 3375377)) (node (node (lf 10330573028832560988168) (lf 109960827043856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 882783596853985294) (lf 141302345490649) (lf 141302345490649)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128485) (lf 10469310492) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 11007123492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059530792) (lf 140750642741316) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 774698310208405636) (lf 783720897659125804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622125) (lf 123155906297886) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369477) (lf 1062958374113345606) (lf 48933972369477) (lf 48933972369477)) (node (lf 13798700558169410289718) (lf 936856486981173304) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980732527781374738436) (lf 711647907975200784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 8264952088618760306734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 8560172030501967134728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 10469212184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 85221278351368) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 7969822183543728963604) (lf 876611) (lf 876611)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 963864884028997656) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 114359612309516) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 9076626829067826954262) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926082057) (lf 107215269134360) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 954848888547278876) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 828752501791981604) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941733) (lf 135255500439656) (lf 1941733) (lf 1941733))) (node (node (lf 96217938927759) (lf 1008901984982138926) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 954868679756480552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 936825697433911304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105569) (lf 972891882009591878) (lf 2105569) (lf 2105569))) (node (node (lf 47832447000599) (lf 6715326490739862650896) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 7896107282434980642868) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 101164465455116) (lf 1728715) (lf 1728715)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 963875879145439256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 891797947900542990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 127554489745446) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 864776894858919964) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 774706002426953758) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 1062940781927301158) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17248919785) (lf 828753594659766310) (lf 17248919785) (lf 17248919785))) (node (node (lf 1225005488064806924) (lf 12214362166) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 134702591025317) (lf 7822203208151649861676) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 90169080578056) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178761)) (node (node (lf 963870386419851398) (lf 94567664025616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 855787295240175770) (lf 117659958689846) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810589) (lf 936831195394785294) (lf 1810589) (lf 1810589)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3211639) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 7084261378811794538524) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 1044920335634071572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 118759604551736) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 10603749406) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 864777994974527518) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329702032) (lf 891820488761327684) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 1153029265336860720) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 116553870311491) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 828737101985349640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522833)) (node (node (lf 253979) (lf 116557896908816) (lf 253979) (lf 253979)) (node (lf 1548445) (lf 14362001484) (lf 1548445) (lf 1548445)) (node (lf 141302345441489) (lf 972891878251495438) (lf 141302345441489) (lf 141302345441489)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 94568469331996) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502125765) (lf 13153894427) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 129755660517446) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 94563100622888) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 118761215713368) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928259766) (lf 972891881070067768) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 810727101253746704) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 864786791067549742) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 9076689871766028861448) (lf 123709622493385) (lf 123709622493385)) (lf 3440927)) (node (node (lf 990895282651873428) (lf 86866519113752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 114359612276744) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 10066722838) (lf 1892581) (lf 1892581)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 819750793317302296) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1071941932861472780) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 9076770944255903072278) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869319544422404) (lf 1335320) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 8265096193911231774748) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 1044925283906158628) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 135256305746036) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 819754099167117364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 109956263641128) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 7231763262812585050120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 8707836089169320017990) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 774698303698042896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 8265096207105371308084) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 135249326424076) (lf 1810525) (lf 1810525)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 13422362648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954873085387358340) (lf 1062934733740933134) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986815079) (lf 13153894448) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 107212853313564) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 6641611579735509680158) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 107762541953072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753462198504) (lf 936849888703348774) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 114908697059469) (lf 107215269232704) (lf 114908697059469) (lf 114908697059469)) (node (lf 6936804533563976614036) (lf 6715425585324827770924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 107761266884616) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 31337759301641) (lf 7822230214356251344912) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 1008911876090331200) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340830) (lf 107761669537806) (lf 123160269340830) (lf 123160269340830)) (lf 3473723))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 774704900767809564) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964805) (lf 747682760361295894) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 135252279214136) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 95668450738216) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458745999) (lf 105563719991326) (lf 131404458745999) (lf 131404458745999)) (node (lf 102158438002440724053245970) (lf 972885282054144068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 1153030364848504880) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 954857684640301100) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1044909887320358920) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 1302683) (lf 85764591550488) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 7969669061156398088212) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 8264925057125391384604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035271) (lf 1703963) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 15570960488) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 107213927055404) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416572945) (lf 864786790262095912) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 140751448268928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753864851676) (lf 1107999869891428408) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 810733704834072708) (lf 954842291477086224) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558553) (lf 105564793733166) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687688) (lf 8560262102494514708488) (lf 123159866687688) (lf 123159866687688)) (lf 3178789)) (node (node (lf 1288046537603203086) (lf 95660598951960) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 70922862534705) (lf 1098963530357309448) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876131) (lf 118757322850326) (lf 1876131) (lf 1876131)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 11677319192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 698140415144149006) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 13959987236) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 774708756574732316) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 774706000279437342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443753096) (lf 1107975678689460260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911023) (lf 9445480653445977653284) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 107214463926324) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 1008922871206674472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 81372987424776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 1153040265822339160) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488007) (lf 79169937801232) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 7896071254737473241142) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 114358604922892) (lf 6241820749) (lf 6241820749)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 622616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 15570108464) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449665551) (lf 127553751547952) (lf 7449665551) (lf 7449665551)) (node (lf 140753327947984) (lf 1107999868683468838) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 936828446616682632) (lf 12885426211) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 48929945329673) (lf 100065222246416) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 1585337444088905816) (lf 127552879132686) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 900805692213231644) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 114359612391446) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 118760409858116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293082253) (lf 1335336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 10603823134) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1107993270875504708) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 1062968266563715120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 9076626821371245559816) (lf 48934106505241) (lf 48934106505241)) (lf 3375389)) (node (node (lf 10478020865789331144716) (lf 864776894657298456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516151) (lf 698140414741495816) (lf 516151) (lf 516151)) (node (lf 827459) (lf 118757188632596) (lf 827459) (lf 827459)) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 94568939094040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 819740899189112860) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 15570526312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 17181573248) (lf 1941613) (lf 1941613))) (node (node (lf 2080497671) (lf 11543273516) (lf 2080497671) (lf 2080497671)) (node (lf 3691421747) (lf 11677319208) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1071984265065775208) (lf 119311307530389) (lf 119311307530389)) (node (lf 134156258083004) (lf 7969885260326791331908) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 7822230220957683957892) (lf 6346382602065745772560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 8265096203806836424750) (lf 31339638497305) (lf 31339638497305)) (node (lf 1558296054108602394) (lf 9076842994153359736840) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3309861)) (node (node (lf 105014031999119) (lf 116553870016536) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601584) (lf 698140415009931276) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892515) (lf 747680004737122326) (lf 1892515) (lf 1892515)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p29866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19826cdc031005a366a82fc6430a52110a82ed03500be20d439bc09706d7205c39b436986d20e8c1b5505b808204d437950598c4219ba7f8c20b1fe141461069050a0af14fc2285055802200340d35053801a06a2828c63b00ca08ea225c41d0895413e4218756a09b124c054433f80ee113a19dc33f073a0cea825c5a5209316c42e94f8f80fa3e3a823c53d0895411602080a1002e039a0d7c1af1bb606fc72741af837a070c6ef41ab835e00640d5504386f640fa710d043208a38841348e50a08b09b413a8e1ca08734fc69a826b1a5d4106107804b045140fe5128381171940f60a68176a077169c26390398e1e175a3c9c8450f2540de0f6814d1ead40d631c8664a06702d4071420787420e6c2d98206849b0fbc1f8824ca0630fb41b1502f829a06a27a7cf4f059540b60658a92a0571eec41b421d841600dc14c821ca05305340be46f3816a039a378c6f10bf61bca7b2c1d71eca1652812c16d2049176e20d85a5087917662ed85810bb1409e20d862d087a16b428581eea04b16b40f75023855e0adc14080e483e307540f850218b66174a80fc0b501c940760ed81d501c9211e42c8846a03702d408b501984260a040145017882a01a4221484b9086212a80ac305075d404e1d083ad055940460288178a01f084432a860aa01b08ec805c8270e5d138e0aa853509c5402632a806f0491401e04a87798ef2214642c87308f4321443d050058cc608e4801c827105d1e7642b879ca00302547ffc7d510ae1cba7fec019003e045a3fcc8550ff13fee023843a885b104c2164ff98eee3fde42b87d49feb3fd47fb8e2f049e38827fbc26704b638627face1b1c7e09547134ff3841608727f8c3170c2600ec10f4fef8c22118c3324fed9b2204946dd4feb8dba1bea7f4c14d02f103b6250859b096103a6074800f01d93f867f085be9fcf073c1ee818903f13f960e783e1020607ea36cc6d90daa182a7f1c5c11fc30ffc25cc82110461f12102c1d7040912ce259857b09711046297840f8e4e1dba0c0c6fb0dfa1b1c313860a82f705ec0088180815710441cd840e815302ac00680a89fbf014421b471d80161c7438d4fdd8cf2129a7edc0b901cd047603d811c9c8b1704404c7070eb7217440c445390aa1d6a08ec41d0a8e195c22940878c4610d2042c21106b6092a041c6350ccd001602f8129000a38e2004c61304390016094805b000a37ba003c41d1011001600281290242017402c80571b66389c72182d5000d001609480051c75001e7cd865b083a04740d18452800b107409480850106021c02e80571c4e196c7e0844d08a63eec71f8e3d0a3211b431a8e37000e00240028e1b09ca13bc6ec8e45029a1c92215c5090ae50026004800108553f6618683ae9faf0c141b24fd5803e06a27e9c3c9079a08c27e8c403152a032c5374fcf829a06b2226c41d08993f3620d820f00a600a27e5c4e50acd3f2631484349f8f11c47c1475390b21d4a61ccc390b293f167e188308fa318c4029843882cf205c3e8400589e2001400081669f8721643bc444d8a7e11d42264fc188ee3e0e3268fba901314fc23a84508f03053c1d74725809e0cd40be40078c6a184400380011f0619940658837043a1c943c040c183b60302215c6110cca3e0421741678ace10ac404885901921d4c0b3480b9086202a7dfc0bd022d3ef620e844c9f7710742274fb98ca63ede32d82da9f4f08447d34fb1883a3ec2396c7750b821cb44124fa78496193c32d849a8ed73e9c3b54fb58d2e0b7a7d9c4c31ea31ca43b847ef9ea21fba7d8c65b089d3ebe32c824a9f5b08441264fab82a6069a7d4c14d034d3cde2d48f369f4f217c40c4fa582e605b40144fa384fe0b7a7d0c6571f3f10742294f9d883a196c2294f9b8422196c1264f99878210323e7c7cf0e8321443a04f97878610327c1c6351f053e260ea8f888fd7217c3f5483d90a220f27cac5a71f270f2437e4f9190b21f327c7c65b04953e3600480010c2a1a24216883d10a21f3a3fec85f0ff93e2e3a6881a8e531ca43f7478f90b61e3a401c82310051c9e39388009efb07547be4f89878207c27c3c7d1102e1dfa215c009000210ac2b387cd10b220227c2c7ab10aa1d8a7bec5af1ef93e0e00480010c2210b43328f818f9a21644184f7f83ae076c08b4f7d879e07c27bdc27f05b53de62f786ee9eef19443774f75811234ca7b9c3bf080d3dc61b68f6f87520b8a7b6c213042a0eba7b5c27f05653da603981168ec31efc3a6c85b0ec11cae3e2812f0e561d327b3c3871c693d960aa82049ec71efc3d4c85b0f513d8620f84210b293d7e26984f89ebb134c2974f5b860a3d6613f83c5075d3d5e0f881ed078e05f27aac62d08753d4e3bb882790ae1e0a08dc11b002e04721fdc86707f61f1e39687c68f371cb43cd47198e32209c2f64f4f9e9e1c1a7a8c84510c53d3e4318797908a1e5a3cac85f0f293d360a680289e97075c1034f4989b214427a3c7bd1e8b217c3b54f4390ca1dce411877290bb217c42e4f41877a101a79fc27f1e7b0f141574f3b87fe3ce642e885f0f793cde1e581f09e6b1cac3b34f33839a031c0f2812f0e931d8442d87488807100c5ae80c9135d100e06380cf139907be0ea81ee8803100c1c784009e6307342ce83b503c53cbe0e783d703f13cb61bb83d308013cae33e83ad0b29) (ReplayFast.packedGroup 6 0xaec11c50fb8c9619ba87cc3c103dd43de1f58200a1eb0fbc10050f381720392878c30702ad3aa603780a490bf192c403466990be3aa474d825b1d41199e33485dd0ccd43be2d982029eab142c7aa50ed80e23ef2872cbc7032a2e9286cc07110ad42ee02390b18c4610e2838cc930b293dc61f68f70a0cf3e04821505fa086184401e88311f2210ba82ec063057618ec11c50438c22198a81bc65308a10a3e14783150e7540363148438a00b0fb41b24f5781aa00a2799c71501553a961f78e9d8b663d2a74cc5a903d9217e42f8ea504ae3a7242fc25f04e23a6242dc6550491216632d845090af1934228485588c24172422c25d2019210e0ea9036905b07547ab482b87763cca411c63b2009208631d90d8902f1174858481580b242ea409c05d20e120460349066901f105482f47d580d21f52406c3f320850026105800883c707340f141fb839e07ea110c20b0441087e105821e83cb07340f241e7839a079a0efc1cd03bd07860e681e08863104c21841fd839e07f20fcc1cf03f107de0e781f6846f083411b4443882a110a11cc20d04711f2623190e482971f240a540b38f9202ca3bac7c90ee91da63e487688ebb1f243ae474f8f921d3a3ddc82310411c8e3dd87228f4b1eec3d247398f761ce2390c8170e411f6e40b87da8e87205c3a1471f908a1c7a3f4c8450fd11f8642287e08f1721143c5474b908a1d2a3d5c8550f551ece42d87b28e77216c39d47e590b61f923dac85f0f69135e42184d68e7f216439f471790ae1c5a2f6c82d0bd91fce41585ec8aff20542bf47b9902215fa3dbc8130afd1ed6406857e8f67203c2bf44d78fe6135a1ccc7b907311d463da83988e7b1edc1cc473b8f660e620a5c751029502ce39e80b28e3f1cec059400b8e3e002a38bc71700151c86390800a8e471c8c00550a183aa4282875c653089540862d49020a09715a4825507780d241da842c45f21090cfe20e833e849b0844126421d8c2e0872271c42109c53f7620f8fdc9fe309ac7f84fdf88363f7a7b9c3e91ee5113603d844c9fa7083c7e94fc988363f22043c41b010d001e03d80069e6f075479b415783b2055a144c213051109261088248848f084412344a7883e129a0f5c1d503d507b60ea81ec83e707540f94231841e08c2117c20f045d08ae107822a845b083c11642458422091221bc41b086d10f620d843c88a31074228430f842a0c3a114c20f0451080e0eb82028413075c104420183ae080221cc41b087110d620d84349f5f01e47d745478cae151a83ac07920e93e6e03e8f9a8fa3106c3e850e987520e941b250e787120ef41c550d7820e00a215bc46321ad08ee31d820d21aa08ea158c2b1073e0ada830c4731f75213623190608e37195c7dd45eb906220bc42c88570e36213400585eb0dcd439601e9060a00b096c80250e380e240263298fba9eb718a484a476787da3d6a169c7670732208c3dc424b80de08448048655059e0b4c12550e1862205f286fc81b0b791e263dd8788a1bb160c2a4424b8496436e1a983aea1b3096c3335005841a0af480250d7807a3fbc7c09060a1ab400c3324faf84220d847d750d38e3a1f5a868c5291489433e108835d0cb2091a840c2112101411e32b9046a19b206c3fbc85b0fed05a61888168a0c3104c3089060a1971d841fc50bd882a42f2864c07d1f3910be209842ea18f183c33250c5841a08ea861c3c9075d430609180949f1f08447c750bf805e06fc04b50bd8a3e110a7fdc20d1ff520062bf880110aa20427c7c35b1f1d42ee31d9070a17302e42ca50b780ee3e7a85ac6110c6a198a859c129012942c6307903481331b1c3168098a1031964840502b8e7240ac33150afa0561ce2856c7cd012d421e80580908a8b151484350ab8c9a11547dd505780f6415a27fc4ff0b29151e20e807b0a8e1142227c64d083a01c4227483b90b220ea3a2c8570e89424614b8615095a42423c1c78305f142a602180a68f63188c3d85073852e12b406947b18a0e41ca3abc85f0f620e6239ac75710861cd2838c20d04b241c2403c6c70dd91f561a390768acf1f5442b88070acd429e20e864d08fe113a852c2111f1d214e37388530f11428e28485788a2f010c05045138a26160c28b443b883610ea850c5ad03d9427e1d482d88f3b182c143869d05bd1e0e3ce8782a13b0e7c16c509b8c9e4266245809a8eab215c3aa509786be06b284ac41b009a10e2849c3310a121b7a848c6710d11423e198817aa11b05240cb50578c9a107423d9056a11717f42ff8028a1130ae408c5067882a0d3c82f907720ce1f6a843c5430b29421602f864290a71eec429482990b220a42f650838422092a04dc6230cdd026628583310dbd000604c8001013542061ae824aa0ff104c019842ea0e7106c839507d8e9a1db2428c287075d1f3642887cca0f700cc2775079841a19141a7823aa0e701448395077841a191c11d50758c9e0212839c4870875403610681b7068e403404c5071857608e2837c2b9023d41b60248fe88c871054321851d088520de41b8788a0d7003400e862d0a0a10ea834c50702f1419e40b8786a0cb1804350453b8a7614d42ca4ffb857a08e2277c4130c3213bc2174551883a11cc7fd454f8a9e16242a84fb180fa3ec2831c4d90a994186278842e9eab106c7aa5051869e414241bc7bb106e)) (q (ReplayFast.packedGroup 6 0x10f4813868f0dfd49fe24f84970c9a3e7a7a7c2e907c61a6c7a7527d87de067c100527b9f1616fa93cc59d24e249de7c585c0a4eb03cc0fd876b0b851d3e2e1812f0e9e2092939c66b088a12521c8c1fb05471dac2df429d85460e4414e52718776031c0f2526f9e0a35cc22d8f10a4db17ec2fe85ff0dbe4094014526b8cea129a934c3cf0df513e6269855909f1491e2d79246a4bf16bc92f526787660b9c93342e18c5e08c216ec2e1074a0b72933c27b053d499633f86fca4c7167c8c050e9a1d20b6a930c6250461497e1e781eea4ab169c92a525d87d20b6a92dc4e102ad49661e186fca3d30f0c8f441fd87ca1b940fe525780ea09123cdc3e50e0d0b2e165879b0989495638986fca4a708f41c45251851a0c72927c35b00f23ea20fec1950e123d0c0fe4fb581de3ed23ccc79905954936315822a8f331dcc3cc524b846a0b1a8fbc5a523ed492638880aaa48f0f3c37e4791853e0c7c3d58790a48b15d4921c5b10bad49062848574a47f08f4818523d8d221a36346860aa4770f643824803900614ba913c3cd244d48e606e80d7005148de1828338a46b18a421d5233894212ba913c5a7244d48c63168438a45f1954123522d8b5207ba915c07505bd48a626e8156a44f1c3c90b52258e1e4872911c10303f9488626c854aa43f037c7be521d899a176290dc4a10989486603a8028a42f1a4c37e4f519ea2131290ac3c3240547ee1f891faa4270f9438292119e8607ea907c4a12411483634d8706a417057c0f152098e0e1fbc2625207867a0ea415744b5894212d2902c17503dd480e1f4840ca40316a487c51ff8dca1c128fbc5b123ed47f68f884b0a3f7043c74e51f98b4a17528fbc5690ba947d608782dea3e7193c123479b8f361fc28f8c7e90ec947be02280a69007200c43251ed8c5e08aa8f5c4a70b2947a6389840ca3cf037c0f847598e9a1d628f1c71323c54796028900c9e830f9c1c18f40a3c70f9c7cb51e1809e08a28efc1830dc20d9a8eec5a91f11476e0068248a3b316a40f851d780f63ef28eac0cb01e20ba40fd91d3825e47463a587709fff017422f8647012e3ffc22151238c3a455286cc04504591cf623f90d88e3f01640938090869b06f48a9877900010d2e0a6804922450a4610584150e621cbc7e188271fee3fcc83b844305220a341a6834b03261cf438e84a50e3d3d360398f4ca39f191c11c50c38dbe0c1486151cda2aa04a480351cb8a121c928e4c0310252401c8d34005812e001400051c780ee4022856c033038642b427751c5805e42fc3e6884ca387012c0a250ff89e643fa3dbcf9100ba083401986110e3a10bc21684a50b3e131439487b6a38318c424090948a0701d4281478d8c761992161c3c1080d0b0630980310c760164398872f1f86209c004821f102a440486282ff076e0b0416187570f1a0a7a8dfc02f08ca44da8dec04b045946563189194a3771e1c22a836b012946e6132861b063602443bc821ea2ff013c8bf50e18c3a43828dbc5b51e9546d60a180e8a3670ebc364c6c9061d46c63188053226546be12487672105021603c8084a35b013c3178335045d46ae3ff852aa353013421b51a78c2645528d2c63100a610f28d1c09522730dac89c51a18c721184018919f8c26464a144c289075d46760198096a33718042f886dea333184c31a913b22a9430601680592181465e29f846f10b14656029843aa32740ac04a45378a6e14c42ca519186d620d4041518f838600028c6c46d2129462e3089182a313141c7ef51878c3a3fcc14586f2a30b188c24190949eab01447aa5183885e10b42cf84d3230312d43f487b6a2bf188c8af4ffb8c823fea8bfc62522fb0cb4117517b80fa3f1a8bac31922e945e603d8f82a2ef187421651698c9a45a28b8c641005a048c8b851758c36087a8b9c30506cd3e1e2788f86a2e30b148b7c09522db402c11c516b8c4a19ba8b4c477067d459e326847b0cdd4596327866ea2c701e489a516186b20e2a8afc4710871457632d8248a2b7115433751599ffe024a8abc06f014d42260358135016a42228aac03705263fca8a9c03d062e087a8a8c53f21d9453e3fc87b8a29b18bc1175127a24e20c28a5c30507da0d9a8a4c5810a99451e2f78fbaa28b0f147b5514384b60aec57c514180da029a89fc04500de44d289ec625045944ee7e188310cc5418632d9060a27320d433345898b12174a89bc4f1085d3e1e30e8ff31f0e10ba89ac64f0c4a44ce8418249045e1d9c11651318c6208ba897c1850e2d44b61d282b2a25718c4116456780ce147c2b350d3829202bc01a90d2a25301b405050d3882a434c03351279f86087a853c071214d44961b78369068e2c22891c50902f9416e145905aa1c300fc217821f09ca4382880c63b04c208e286bc05d04c242fa85ec827211241dc00f9100a113191c0348827211208e242dc14d21ae40ba281c2d510b513fe28184fe80cf019c85e51138cee444a890c3e70811447e3c9873ca23b16fc3d9881aa237196412451198aba274288bc2870c154456285843ca22702dc14451119f02197a887c3eb08191f3e30a80af00720a5c06987cf085944363b3838aa2171d347985109873e07c2883c3310a1944163298f9ea20720bc81a5101868206b20b7c16f02ad43fe30c842e954b063c22149fb93f62c640c58aa4a1fb) (ReplayFast.packedGroup 6 0x4e463c47a383b6075c1d683a70d12045c16f4003875a0e9c34482df057223141d082b303b6075c00187a3005632bc8398bd9008e01146058c151806185417c8ff3211b3f0c3cf5073852e0be43cf883b1f86424410e8f8d9f1a014c0238be29f1b2fac0228c90995f305c5fa8297008e330466e4003875a0e9c34482db05be0ae4462802b0006305465786171fe61dec3d082f9075a0e9c95082de80070eb41d3868905b60b7c46283a10566076c0eb80030f47048408b4003809e076c0ec8fcd057200ac0eb80031f1a41cc846829705f21e7c3d1883b06d642440488c47036206f494fcc5b198a45be1ad9054a11b302c22d929ea0e7076c0ec8fcd012a1cc43998f910f420be414b8c0b17fa18548df90ff085a304460c92b1254a304c327848d20b13e3660b8cdd052e3302001c1db03b23f34001908d22de000439887331f221cfc3d08f8d182e41cc66e4f8d80b6017c7c682f9052e302c5fe8c0d0c2a46fc32d842d1822001c958516f80b6017c0ed81d91f9a075c8b78f8d0352069c953835b189206f466352a780b63e347c792a70a7e06f40e18c4c9f1b19c45ff8f8d18b54a9e3388c09198a3e3614b84ad1f1945be02d805f18a233a463181bd1f1e332a846c05f08aa4a7c8b7908d19d14a7e22a908d181945be14b82f90f3e20ec8488ccf211b196c19f4caf8056164c2c685870b2230546018c9b025232bc17c879f0f4620ec1b590911922014461f90af000a024422a805f211942be0ec81d7037a06c46478c55118f0d6c0d34689918e1a24633508d867e41c2657c6330cb6193c6498c9700be18342309192965b42bc04a46898d12231c59692a304ca099c124864f17e52cb659688c71906305410e877b0f42340c0ed81d7023e308a596c689118e320c60a8c0317b209945964c9980b606c48464b2d87420eb415981db03ae326457446899802231402383a1075a0acc4638c830ce230540ed81d7165a32bc30b821d0ef620f43d090910d124ac468192a91859340e15f812505f132be0238cc119212cb60238b2d195e3242596c04704ce093c59684ad19b223a46524cc1895a2bba463c8c7190523a63278248918f076c0ec8fcd118a013c022802b07420eb415988e918162f645fe8615118e301412486330c9e304c139929e918f096446348e9852e23a4657c4ad165b1a6c59648e9852e2fac09488e9194a092432d864f199e3364230827315da265c2658cd291d30af412c8ae8918f076c0eb82bd0c82017411c87850f0e3e441b591bf1822047c5fd84bf0e3e30340d88c0f089a2ffa462c3a1075a0acc61b88c507420eb415981d9074e076c6608c15118e0b6c10889010051231e60a81d903b623a44638d03057a32bc10880290bfa0922463c8e903b6075c08f81d903b633cc10880290836231a64cc2bf023e2fea60acc99254e305264cc293052e3262679ccf3057e0aec6584cf38b2616342c38591184e0af461c4ce783b6075c08f4cc187420eb41598cc119e6301a462c3a1075a0acc4628cc1180e339c679cc8d053207640ed92b7095a32ec65b841b005208442fb8ca1087212145f3825311a5339e1d083ad056630de0ec81db2579231661b83a1075a0acc0ec81db118a0a5414b92bd1805336e0ed81d7023e3dfc15c812122dd23568058094918b30dc1d083ad056633cc0ec81db19ce231495b92b111aa336c95192bd845a083c2fa802891ab0e841d682b311a94aee1da92b987ae0ff295bc1d903b623d447b8028a563303c2568cd2918b0eb40ec83a703b6075c16c88e9118e00a446292b111e9231e0eb88f7118e4ac60818c2d095a2fea46ac1d903b6234c46a802899cf0e841d682b319e607640ed841b1f9a00a467388d320de122c951d2a3049e09945f252a3991609645f1506fa0de099c12d8c8aa0df325c1278cac99cf076c0ec841b005217dc21c4cdb82723dfa61bc3a1075a0acc67981d903b630546578c370052083c64c8293049e234a61bc3a1075a0acc6798caf182a076c0eb841b083a336c67380390c8e01a49518c99052618741278ff30eee209c87e823920de30da954c139022933ce0ec81db042200a42fa92a9182a33cc1168c98a55f017c31c8cfd8c22464a679c29319e64abc3558cfca55f099c46a52a98836107495482950c2e23dc9578c0b181a00fc9588c130c72116495ac267256744ec00452b1852a23dc95786ab181d4abe20d8037095a334c95786ab19b14abe14a841d0836333c30b863904ce0024956cfc310621982954c5f508364aa414b88f7095a08b464852ab899623c2954c22d180523a60ec81db11d2239401452a7852a300a952c21103b2076c953827317b2011495252a783b6076431a8211253e4a9601492a38bea08b2950c1211efd4a7e0ed81d91f9a302c0158045009e2f645fe846720be198c279883518320dac317929d037a08ac604529d83b6075c000871f0242045c5fd529b831607da7f5c5ab07923faa115c32f04554a6606781e4a3e3166c06781e523e24a2294bc21304220b6294ac5ad017a1652949c59d24154a467be804924bd4a3e0cd81a100514a360e6859d0f650b8619a82e0a5170a1416f52898b3612d2943c68f0d16182a942c6d70db6182a099c2f3011204ca7a7c27b01ea3d3a941c3ef0b6a068c10245fb8bf617bc36f52819efa16bc1e781ef0092))) (q (q (ReplayFast.packedGroup 6 0x49c0948bfa991f075c1d683a703b63eec32d82db023e33cc57c4c65828a3dfa5fbc069104514f629e8f9e918f099c8d3417f98d607640ed817f118e2f645f58fcd17c6099c8d391991f862fd441881db03b23f345f182670c2640d45f68bf717dd231e6388c6b04e6000c0ec81d503b63f344638c030c2600c46328831106a3f0c1b5821f253a0c440dc81bf17fe2ff4028903c98cb076c0ec8fcd1806184c0419035182e30346078bf788da4022463cbf70252076c0ec8fcd04e6231c1b588350106326c3538e1e918f00b40ec81d7000a02540e181b900ba323c62a88c719152fde13991a71f863e325f4c005181d05fe0bf8c6a8f93017c221417f82fe09cc89c817f04e633143e48f911f191f2613980330c221f2421784ef09ca31b45fb8129012a2fa402e81d51966423c6204be997d22fde0ea8bfd211e30625f4c1d503ae04a400280950372017c5f4924f02f60cc46324be998923e3c61d417f998a18445ec8be9007205fc133825b17c62f9479587c909de2f748d68bf69e5742045fc8637222105fe0bf86370c762fe48408be482ff00e430881d903aa199415b883117ba3e447e1842f09de448c2728bf717c60cc4027817e998b18440ec81d504e23cac33282b7106220d47c88fc306d633145ec8bdd0072448c21784ef17c613945fb804f066a05fa795c2711e563e3641886669e5718ec31c827103b2076c7c88fc30f92199c41a836b198a2f645f68be517ba448c1088be3009e10740144cc58066070c002929c998319cc8074c9f84aa323260ac1d903aa161c2c88179220e05da407d159101d2fce0ec81d70a7e06a25a8c6110c2632dc0298c8c92ff088c15648f38c5223162408438908309740e180968f9f07640ed908a8f4b188c2439164843b1e9410e400398d6000c640479d88ea4022069c05b03620242058c0af024a034a001c3a1075a0acc462800301622f843e7804718e20a5c3ce483998ea116463f47cf80562f6402380450086302c60a8c0317fa1f3c60986ab25622d723e7c61504ce00243bf8fc302ce20c44268c0f1822123c8048c0d05f7116481a415b88aa199a058cc010006231401583a1075a0acc09480b105f61f3c02f815b0e8230d467382b905aa32b412c86470472336c3c2845b1f86336410e8053192d1d0602f860d04e6118431c919282b7017c20a8129052e00ac0578839108233640298051192e313c1058265043a1ddc3bd877f0e2e1d041b580d102b60242420c12908b61a2241cc60d04e6118431c902b21811f3e01587cf02520a5c672827310721cc43c2879f05f20ae442080511892339c617905d0e3e329c0d881bd0caa3eb462e835b198d210666784ad08ce26ac2658b50907318342c981d90b1a161c2c881db1f223f0c10e90711f9a333c256846708591f3e09486531f76115423687cf1072132c7bf4839852e30b425684cb13551f3e094868919b209cc3d1d13921810bee0588129052e0204462802b07420eb415987a3256233c402982731c3e082c8d387770ef61dfc3d0836b05f20ae4673813f1862016417d871e8f4704a414b808107420eb415987a28f4b1dfc1b580048f4705144d542fb805607544d5897f10d64ac406280510e2e056c62540b18162000c46282fb0f451e762568b5c85f70bec14b83a1075a0acc5ae42fb84ca185c01582fb00a21e7422a848308e2473402f8ce28f3b099430b91550efe0dac04385050d56312c67781bf000a1c7c22f8c31238e338a17dc6ab256102c605880030f3a0bea3d1c3a10b0e1bfa3cec00307420eb415981d90b0e076c7e686250f3a1e8c11586fe8f470a5c6518cc504b233023cec29707420e9c1b7826f15de1aa4256840919c20fdc57540b187420eb415980b104de0a5c57a46c183b6075c16a811e8163000c3248129118a004c00a83a1075a0acc1d3850304920bec31280b10c021e72344c4ad0f9d0bee3558e1e8163140c324801503b2076c7e68625201e02c46158cc5095a456c3e740b1875616448408c9e80072314009801507420eb415985930b1a0e9c2c383ab0b223cac34482db00060bec132827304de1e8c0588c9b19fe1b0466547a3875616446018c1318121b06312864f21023e32058c5870b2623142c685911e560eb41d3868905b6000c17d826504e609bc3d182df0056004c00a83a1056604a43608c7f016212b49589169199d02c614b858d0b2226ac0588c91198a333c3128f8f21023e748b3854c81630a5c0eb8aaf03aa29ac0e58615212220fc420874302ce1e9405884308d831b0466c8615212212b422d8719907e059c21646c18c7e105414b86710c9e2fcc6478cc50c4a185484884ad0c1620e447986c10e312fce32783ab0b2241d48408bf30c4a3e363058c9f84561b325f9c58d087e16442a98c9118aa327c256852916b11e8e0098015075616440298c97191e193c31190810c161b3482c84831c3d0bee00183ad074e1a2416d85870b1a164c2c88f2b118a004c00a83ab0f460bec2118f8d04ce098c5f98be90c9e188c840860b0d9a41642418bee85f71e8c5ec829707420eb415988c5074e1a2416f8c830056072c0ea81db03ae2fac30a9091095a20fc4208a6b155e1d0c0b387a50862045c058c5a101de0ae409080d305f602c41eb83b503f61db43a687b309da078a3d1c3ad074e1a2416f87a3195f) (ReplayFast.packedGroup 6 0x334a6cdc9d319f71c344e24cf799d2318c658883919f5339e66182591961337e7a383fc9993051408d4cb3997e118465c4ca388ce11a466b4c8f80fa45723e1c7930f85100e201898897c72f8c65d4c6598d631fc12d8c68989b07640ea9068988b311465082731959311612c8261197d30de06889a498233cac60942f9918e423417c4c0b897e326a5fac103153d242e1378ca28f070af43c18ffa907306e428f8ffe81a3000c6358c01024a04a4611806b17c1000e00180d118f220e4426c629008e121421c483998220e841d680d118160114156804300562fd44858c7918d630dc6008c71187a0a4c463877b0efe1e840b3884d18fa123c576883920123edc6418d03184530de0228c6698230344605804517ea31ac1338c66981703440508c7901a2132c0534bf9907231c25facc7f1217242c63c4bf1918e184c89d4bed98260a4c64b47338e66302a5f4c61f0cdd2f96633826318d92d962c9858d0b0e1644606829320e1267e64582bb184925f6645906f20ba325a486c97d133e033c4cb48e7875a0e9c47347338526324217ec4930cdd09260228c3681a30eb41d381db03ae243417e8ce30e6633d406882db023e12fc61840d1921a0344678864f0e660eb41d3824918ca0b7a399c00301a224343518cf085fb034463f80030c3e2d94486858d0b223f1c17e8f8f22ce42042a6927f10ad0bf685581db03b210745b282110052243463580031f0611ec5f286af22ba0ae46648cef04de323c01581c317d21ccc3d082fd07ee33da5f5cc4d038631125b2cb6517cb24345f74b65921a31ac5b28be384b232a25eec09520163fea5b2cb65121a303a5b2cb6521562f725efc05d210e3fea5eecc6b121a323c5b280030d4600b4654805d012a1cbc4138ffb19e92d9648680d119e12c9e09e8998921b034463f890b8d62000a473c2db19cd238e0168033181521ae018802d18051e7e132912285c3013c170473f80be4004842417f8a321f22068c00301a21a9c0bf444d88aa4024226846908ce11847c6444d97da11645f5417f97de0e841d681db03b205fc2f58fcd055a034422a8c6b03ae11a41398461191e33bc6078d9b1c3e338c1058293234e471c81b87770efe04fc618853f06d621ac4c680af00b2317c897871e81a305fc0ec81db01a211347e685eb97de119c669444d81a205fc6358bef03b2076c234827308ce11846478cd319de303c6cd8cf51c3e338c20d8293234e1dec3bf87a106d60be415e8ca90422465c0148c5f00a2034c62540d182fe11546358003075a0e8422682ad0bd611a4233846101a230446018c0b181a00c431491e5086a3edc5fe850519662fec60c8059237206c47d640d197b2320c7db82730f3e034464a873f18651e7e648873f185903467db827307420eac31488f300a210d4282833d01a230fc60e873f8526469c8468d0281a30eb41d38fb705be04a4016827303aa03441498c25015e016415f8a59019e2d9439f815f21151cfe067815d1216243438e40d1825200b4139879f0e7e3f0c4638c25015e016415f80d111c6239c593815d0e391e7e094802d0e621e7c0698d0305f2307c8cb8cf297b309cc2c9858d0b0e16448388ce90c26469c31a92ac8bd711346358bd917ea2f8c31a861304ce4ab48d3444d82fe115463583ad03b20e9c0ed8fcd19be2f645fa8beb0c6a11642318bed17e23edc5ed82df089a096c8ae8be4889b076c0ec820f083a00a40278bdd015e3f345f580390c22104c823844d1f7a3eec5fc8bdf0a32196c030814917ca19841a785ea99c3033c4d34cdf83b607647e68455000611a4233846119ae337466786b319c21074823870119bd3ede1d683a703b6075c08f8fb7067d422e3988090a0e7016402d8c33000e307a7c6ccd70f3a333a682c481165b141421a453d97e6316a0bfcc6b17c209cc0bf8003165a323c7c6853d1a0a41cc6628e1ea0e709cc2c9858d0b0e164483891c92332017402c8ce9194e140c6174f9d999e33146484d05991e09cc0ec81db1f9a334c01692af19c514f60bf8b2d19de000c635817f17c22cb47c68c8f1f3a319c596800318d62f840bf8f8d20e6323c20e827303b2076c1078fcd0052013c29e8cdd188e020c016883506d6341229ec41d005a09cc29e883506d6422c682c0d317e6317a29ed0b5208618cc31b853d1a0941ce6478273227241ca845c1d903b6083c014804f189541ce01690c1012a017402d8bf318ae1b0460f4f9d84e60a4c8d391c90ef6016402d87a105f20ae45f98ce7183d3e36647827318223e347ce8c03006241cc1b5883504e6199a839c09500b63eb27cec2731f1a10740ec81db041e18ac7e68029181600ac0278bfd1f3a034c7d6cbf317fd3e76398836b1f2220d487f90b52086306460b86370c7619cc60d8c050d8e403a7c6c1d903b63034795863900be3f34605803319f9323e0948c0e965b2f846358c8f165a04a46004b2d80061a9c63582730b2616342c38591165a3cac7c69071233233a27c6c02d04e6017c66280952322326a795cc03181a331602f91a0965b000c3538c6b04e607640ed8fcd198a302c60b8c0d006642d402f8b2c998b076c0ec8fcd04e63cac66e8ce90c723312795c1db03b23f34139863518e233160169043106a0dac04a805f18e9323e6358be104e605fc63e80030d4e31ac23a8c8e9967)) (q (ReplayFast.packedGroup 6 0x18ec0c988e3005a00bc6038c0d17fe1d1460b8bfd17ee21143078c09013230620c9c63b000601cc02b800d01a21a3464080950e5e0dac41388352202064c15e8cb918b220e465d8cbd11e6410c65b41938006015c346863b01a202543978827218a3fdc39883ad074e01d416d807301de00340408c810396075c6748c6319ee105422185250326046c0a288f30f6e3372408c00300ae034465f8c13195a33fc0168bdc8f47000c0068b270f462f6467247a388c21e8a0c8cc810ce6000c082807300ea190402b800d01a21a9c408886b19c6064415c8bf50d1a000c02b8641020a01d40398ce311b6304c60287450c7244043638827183220bc86348db8006015c068868d005a025439788270006041403a805718fe4404634486b8006190400d801d01a202043468c8103aa182c314862b0d2212645938c1114be2bb40678b1690233204353865119c61a346408745005a21ac5ec8cad18c22044680486b88c2468a3a2cc1317fe301460d8461102106460828c810d4e02040eb8cc8820b1904082819119ca303461787450f47115423387d1199d1d1634687a2832306446408745005a2fec25f8c0b182d1d16001846100ae034434691a28e67184421647178c8e204a0c8cc81193e30d2082c6410006015c068868d19020eb41d381d7202621ac59380950e621cbc7e18ff716ca105439982b905b208f416f8079020a32fc64b8c13186a318410591cd052602bc38e85dd153e06442214105882a034400180570d1a21ac04a872f0e8a3fdc31c8443181e30946018c55015e04140c8819511b61c5a607c0d10006015c34680950e5e3fdc31c8443082a1d14398820b181e30a46038c59015e1c740c88104981f1a3464091c918171a9c6074b6599ca32e45b2800919252c9e001800d19662c9c5fac46117b3302c6784b2799ca303467186a717b11cce809864100060034040868d1902075c3998c37188a2c9c6058b65185e2fd45744c0b88c2117c22d8cf911e63362593c68d01a2190461b85930b1a02042c38591164e3194605907098cb3114809800300ae03440eb8c1123920a4c5fa8c349817302c6124c45997230a425f8cc2986f020461b4c2b8d4e3202399c68d1855190600180810d1a01dc615800300fa31141d38077075a0b6402b800d0d1a32043538bed0c8232b46458ca1180a1ccc6524bed88da4032320c00300ae19046618cff1936305c66e873388ce4722320c86b2026000c02b80d10c821e1c1b5809518ca0b145748ce70e66119c5f64ce7997e119c65b46418c823fec11c8ccb858a30a2658ccad196242d46524cb588da1f42632cc3508ce30b2622cc65197e301c0018077185201f4650805701021a3465a9171188a330a65ac45508ce1f4465b4c6580060e9c03b83ad00fa0b6406880810d1a31146798b26988b000c03b8c378d1a32043538c2b827e30da5f1cca9057630c2346cc810d1a2f8c6228c2b1482000c03e868d17c630ac5208003188a01d46328273186a339464fc4bf19fe1a9c6784c658d1a2f8c6228c2b1482000c03a8cb9185212fc6618c4d8d4e32ea615cc2b197e09b46464c2b84e6099464b4be384922f82485c4550fa11a36351824917c21a344858cc304de332a485c249189a29045f0868d0006242c03e8c2b00ea12fc5f14c2b997209bc6634be3985609bc614468d8d1a09245f086a318ca2f8a346c68d049231345208be1000601e403d80730d46339c64f84bf197209646534c9f98520964613468d989a29040018249075a0e9c0eb868d0c9a193c324807f05b61ac4664490b993e242c6504c9f84b2097465a468d989a2904001800d227a187c117801d04922f841d383ab0d1a0d9c64f8be38d622f8a64fc3ad074e01d412386a305bd1a36107861f0756164419786cd0d1929060258a40989b092462686b117dd313662686b11c3d31361328c4c98cb0eb41d390cf24564202626c6b11975202e9518ca1191a094c5f347d98c52106c64a84690422164c0ec858d0b0e16440ed8051210a00a483880790c7231540dc851f00ce1f644058fcb08792f960288c4c948318ac155822c84933194634806f148231ac001824917c931965208c6d04ae31aa620d01d000529065208c4100d601bc038806d18ae316460f8c5d04b6318435184bf18c5310652081d903ae000c02080a70f9e09246208c530352069c1af8c64988331040428c5518b2099c630424985560922632c58d0b2211fc249854894832904627c00d0082000a520ca4118f131068378cbf193e328260ac48b21752906520813b000601bc3588c64948321340c1858d0b0e164405480a108aa123c248847900ae01ac037854b182a143c62091070c5608b415590d319b2313c6728a4119f1434e106863b04b630a46038cbd1972434c62151078b22161c287858d0306152c8839111225e290464a825519f144be672825519254446648825519b1441e6278255187d31062c885870a1e16340c1854b1956329c6528c411483147c27881b5148143068b79128a15706fc42a423784b20aec0db83470e3e402c11b508f809a4072846c3ad074207540ed80e501d2012c157508b8276421e02080a4a10b07640ed821100fa00a2803c61d007e401c7f9506983aa03a2800c62522cd3ffe12980949f5b1f3c7dd4f8d8c1a09843314f2b80ea047a67ec5eb19fa) (ReplayFast.packedGroup 6 0x329409b828b055618ec6168c91102600c47a980088323083c0258028820b31fc04c8c8103aa076c0828191005600cc018819301d60d344084191820a0264640819103960b043ec8c81083a421402686a719a50b0604c81050322072c20e868d058242140268049009632dc3208121024e3dfc61642c1813204140c881cb0d1a32040ec81db05823f341a68e1f19ea32ec65486130e890b0665286c100ba32dc6168127058202521a6c62923190b0665b8cf30f45072e64080c30d1a072c0ea81db001a015c03e807701d6407440a82ab02422fb46488095194a0b046164191820a02643468c8103aa076c211834d0322003402b8077102a1a9c80e80eb02420a2c1558095200e32344cf87a2902b32ec40a8ca883230d3464081910fb31a9c654805d0fb21a3431d8c2b19b62056618812711aa20523eccc4d190106461a686110846041420e80990d1a0eb41d382db0322328465d8cc300ba1f640248c43238a32f423a8fb719962be23ecc68d03b207540ed901d005203ac090820f0516401c64641918d8233cc0c880590f461ede09380948f471cbc1b58827106a44046584191984e06443a2c05d10451b0604080ef1efe064409081370c6a32a402e8cfc869b041420e809900fa42140248745024231ac093834d1efe30721a6c6c102421074842804b0cb601f4308868d024e06443db8635106220d482f8fc306d613c41a680971efe1e8a360c41d210a012c024807d0d821f6441c8cbb024e30c241cc1210d1a07543ce80e9051620e402c8127238a32f241ccc251f0e30ca3eccc43024e30723a2c099020a1074842804b009218443468c810e8a1f6462590b50d4e31423ecc68d020a107484280990092012c308874500fa02040ea87d90e623f0c41c86c11856387c004828b236920e603e83ad074e20e416f8c8e907303bc3db47d9883a4214024804b0c221d1432d807d012a000402c81bf0f461b043dbd0b503211e8e02c9073186106462c9858d0b0e164461c819119e91d1600681d7106220d47c88fc306d610bc04a800100b60d3461d916f17e62faa1a6c34d215d19060eb8c91188e184c66e86350cc620c441a8fc306d63fc4069929e869b058c10f419394823242082c099190204140c9834d005600cc018802f0f6e1a3464081d503b61d1407582ab1c3e324461f8629087a23cc2858c950fb232744be9003102d0d360ea81db069a190409080e48c830d343468c8103aa076c3d1805f012a1cc47e180eb0c820a2c00487448c831a3402f80950e5e209c3988fc31f22320433980c303aa161c2c881db01d60a2c15580090c82387c4be8c910422195420d8629087a23cc3ec86d90a211e8e3468c8103aa076c671901d026e03ac617828b0556016464980950ef200221a6c34d00960124006868d051603743d18fc30012319a3d1c7a303b2075c39887d7012a025c0938c750c72110c28c8f7f035230740d88c1e8f47076c0eb805f00ba01646538c2f05aa04521a6c04b00920134061868d03aa075c07481210f461cc404a805f00ba016c6678c491926329c62e8611069a45bc66347a38d1a3e747e18f910d1a3204308842f09ca19046248c9321fe087c675831102c6189c00086df06d61b1c41a8ced0c6e410a320c68d0396017c31c80950e5e3fdc422844283271a3464081d503b632e402f86390326190404a873106d63f0c41a87a301d62d4433147a38d1a320414582ab00123232320c1d503b619020c9c05f03aa076c0908193005603920c9c12103aa076c07281210c72030c34681cb03aa01340258b51196e3234074828b00121ddc3bf8ff702ce110c21684a12315041604c81050242064c65c8cc300be4074015863901861a340e581d5009a012c65b8c8d01d20a2c00487770efe3fdc0b387a2832704842c9858d0b0e16440938193107230e480e800d1efd20e631c868d03aa20e480e80e900560134025828b1922184c95948398c72017c061868d039600cc85a8831105e3e447fb87a3888612ec8c541938d1a0754674901d211e03a4015804b199e0a2c64990b51f8a0022082c0990d1a07640ea81d7020a08440c987a319d218d441c90b50c2220c441a8f9106d610bc04a800109ca015c02d8c5d034e0d6c66381bd20da312241cc68d190207640ed8ccf0836013401487b700ae467a3d1c68d190207540ed805f0c720254398872f06d63e447e18ff7106a110c41c886b0f46002414580ea908b1844422842c90d7030c0e5804d0096337464d861122ee2116250918290731a3464084bf216a33143a2804d00963e723a2c1d503b61d1407280eb026e20461558e1e832708443468c8103b207540ed802b006600c43d187b7097e1d1403a80290836064c7ce47b78b2607542c685870b22076c0c990708f4707540ed819319351d160ea81db03263092320c02b0c81064609b8f7e820b02641d683a705b6041465c8cc3097e06446144641806232340c9c2ab01d506460eb8cbb026e046a082c1050132320c02e868d03aa076c7fd87830f0e0a2c1b58095005603aa082c0990d1a32040ea81db194e331464582ab009603aa04cc68d1902000c068800d00ae1904082807500e606443d18811013230146538c57005a18e404a8ca90e5e0dac7fb883500ce32c44798caa81331a34001810500ea064464086410f462044039805701a2)))) (q (q (q (ReplayFast.packedGroup 6 0x336e1e2806d0142088c66d4cf580da06b2203c3eb080d33ce16f82d90caa33b6037908298ff089434e869f18fd33ae22a866499d3010c19d469187e23d62112c6910449339e07082ac99cb15647ae4ce383460d9a1a8c18906a1337e0e38183040933765e4856317a930e62d68c3899b7010c19b4cd9948e0e045924cd7865e0aba5d5cbab174e167c27684a90afd334e62180f323a51f0e52c87c324cd32466488810999f41f44084ccb818e3632664ce531c3a0a646c749fb93f62f52663c3b51021331617b8b2499873d1461bc3d71885219e61b886699773ec42a74cb99e8607e265bca5f23be07e2659c23f1ef532c63cd8fb503f532b62568ee6995731ac3b34ca980d60292653c11b1b6532960ec83071eb11b3608986cc994703c41f081fa9943499c64fc7930ec93276111901e99372f5c2ac8bd4992f05ac0b88028991708946454c9597620ddc5234c938fd212d2648c76107fd323e7a383fe991b134c40a4c6987520e7c1d68c688d9b0444014430986121b32645c27f078a3dec16f9145055e084405a8075211a088c8998f590bfa320e183802898ff0f147ac8f6d0612182a3cccfe507c21e624c1c06f130531f6520833c98eb0bdc17a8af298c30b6c63082de98e3013424f4c699eda445c1d74c6787ae0f4c5654c6585de0bd45994c63809644f262ccc591709318603a908298bb07c40f780490de5316e3b0840098b308d41768e2698af3fb471d4c5586120eba628c0f103f5313e54b8811179530fe1e28c3e989b337c7f34c499e8e0fe2623c04d0879311617b82ef15f909160378244988703cc0fd4c4184460ac261fc2af18770c8c1d74c3982ea07ca57cc5ad15f130de3e383fc986b1d344084c3387de0eba5fdc3c717f530c61c08400985f0f1c0f74225878a0894616c27f055d04ce065813298571a7434f860a98530f848ea4c2784ca4732612c03b23711d1622c8744846f017411b4c1f8c763e3260ec1d52529306e1dd91f090830174420421d806e087239fc45f0e7d306613391c8982f18b421a424d80fa0932160c61b0581034e01780d28d1304943444c138772482a002c02d0009304623490d6981f099c8cc4c0d84da331226bc03d226d074603190fc829707440a541d38832135a059c1d301652d961dd8b6498170f7c8ff464180e21902604c03f22ed301e03491ce845718bc1154c0588ca41ea601c03d21fd2ffe036902e97fb0f2c8f34bfb8b5a48125fcc625045d2fd603d919697e7096c82e4bed883a411a3d1c3eb1d391b2631587a286530ca4364453d8c5a14f25f5c05322552fa61e1925497c716bc934485980fa21625eec3e51e8a21745ee4bdf8eb617025eeca5f03f21b840c1854c97b3166c2e04b658b464a625a8c5a321964a62593c5a307fa1d8494c4b1783e24a440734af983de07c405a8fa495db05cc0f94a5f87ca1c1252cc3b305ea0fe24fdc5a124e126867a2885d03f20d2438248118b4620422a1c6570a8611424cfc70d0b7d260e03582dc92fb062479748e78b3a16fa208c41103f1238e1cd82ae91b707ec8e8813091b3062c0fc48d78aba170a46ac7111f2d21ae2d988558e2a175a422c5bf10731d6c38248158942167c2bf481385b60b7c05a9218902303240f247d98a461eca3e7c6e5178d1e8e02582ab04611d563138cc08e8b00cc30888550c72184481a8033106220bc7c88ff7085e15643e4424d8cb63e7c2da824d04091cde018861310a91b260a786c88d830174880464188f2422a154c62b055208b22f5cf911f86438229ec0512229113e245844e889b00fc30e842e869b062c0c78acc868f2bfc1778b14832307640ed819085830c6c10f423b8c52341211cc00d1f75072e8358fba8327435411c4105868e08ea068c073023d001e0038be101a232bc0828c810326072c03882c1190204141a68cd7109a33ba1a6cc81020a064c0e5806f00da01c41a6884d08990d362c68591020a152c1d383ad05b21a34671834d18be147c57d41cb88aa313c00187cf03963d6c7dd8ce319a6115c677444d98e20b0663e845718e9064e0688c4f020a1a340c98003039631e20c9c3ad0b1a0e9c2c881d700e20274037806d05b2152c57c89fb032503466278c41189e0414346858d0b2201c4037806b00da152c06883a7075a0b640eb899912d2262c4d0818b0327316462b82bb183d04160c9810500e211f46278fac820b001c5f08c79189e1134160810519020eb41d3884d0396000c037806b05b217ac29e8c6a8bd701ac611453d80de2fe48a18c68889b041463f434d97c632ea160c193091e31e2082c007020a124c5f041cb827640720c9c00717c1057601f861d1fe50416082864b0c9e320435186af0d62001c346815d17de16342c3859100da154c2eb857682bb239c62288e7075a0e9c16d800317de33cc02081d903b6235c46c8028820b2fa464040d1a03a0342003cc7919021ac40034099813206f439b877e813318748a94091812225bc0b08982812305940b18964800f02043468c81075a07541d38099020a11547ad8ce718fe118423385eb1946333c0c9800d00560124025844d188e324466e8fb705be184c6168059024e0afc52c81cb01222f7c398872f194a3f0c3aa865b10b23e6c10f80070a320d040ae819718b5072e0d8853c832710743468c8103aa076c842901d01d6) (ReplayFast.packedGroup 6 0x497c948817ca22f03bc88b510f8782443a88fd11f1735333e6678c429757008400d8baa8e930f341d7412f8e9204ba847c0c3211d05961dc8165219d459600f801902311d461dc81cd0ea145760af83b9039a1d4418e4f859f0a304a840c3b902be4204609515b8d263ed437c515987da3dea433c3d910cd454e23c80a2a287007c0724cb19e8a2174658507186e60c72648c3b519212a5e0b18a9682cb0594838513b82f605846ed513986160d9a89bc3eb225f0efc206472b8e56100252ccf4514b144ae1cf9006a23f2f041be8a46a22f060c37086971ee144560748d8ca22719fc92c51119f0a077a628c2e91b190c5e1f78c5085370c5c18a911f05350c4e1db8312a21b03d4415510787d623523a8c7ab0ea129663de8a589b5b36b43b1510187a62962189c75f0eca1d5c3c9839706260a6a146c28d073143fe1b98bb0a1fb08f416c50e186160eba86bc2af21a7012c5fc4cb79e8a217465b83a91961433e1dc85a102ca078a85dc3d307f932c61f28cb0a15f010c0bb508f84f20aca842c053226142063b187ab063941ee13c8756a0e70fa420450719f0a0c7a82ec011003202827dac2b3055e33fe025914c8f87008400980e4848f048412387c307923ed418283ed19fe07542d7905c9c87012c024833699ff1f0c8168247024203a47218cff1b193ed63e18247205a3ed2837cbb120db1b945eb506b9fce417e83e8b649f6b33fc1c58fb4a0bb0ebc823c285162d40b61f488d4a03b368c6ad81231b95404e0068178a01f3fa4508500785be0b6c03a901a9fe3005c00680e693430f7c4d0875e9fdb0f940fc4fcd87921b742d586fe9f970f944d04fb787ca07ea604c4551811337666e8a469f6b101c71a4445888a12727d6c0e703e533fe63a8cff16993e5e34b80ef05b933fe1798b12993f01e416e486790ce1c1a635c21304220b6a632c79b07ca48425d5c117252d284619b8c9f0459067e0cf8199005127ee1ee8c4293cb0b7c16c865521051f0e1238c6506de2eac4f28305070631ac1e489fb0b5e497c7be833101861bfc33f9113075e0f443e149fb848e2eac4fd8a108f872f045c287c316c532ae00681189423390c6c649fb848e048407449e59f2e1c4463283c9048e2eac7f5897f170a27ec6558a1119962792655cb8513f604842068d331b1a0fac65580f119fe36ca7b9c00f014127ee0908f73081a34cc1f589fb142125fe4bf8be293cb27940448a649c87390c5b14f97871631927b9ce190082005c0714a11942202245794eb38cfe1be2721c0c720593766270859499c70c141f78ce29b930ecc1ff4dc78ede36b622981c490071b94605855909a6063c4014c65848e31943858b851e9e2d8a65bc3e51e8a217465b4c9f866e18bc19c4c658156327c1238c651b59327e0558bc085970f8c07a869b09420b2a619c305186531966328c9f16e935664328708993f0bbc1748b4c853f327c14f4d0180e6069a628c5b5034608224fdc3e315ce2a74628875f13f531467a28c5099b3327c14d4cc584d63aca655cab3018e294a64ac27b05a52eae5d582e905da2bca5d5cafd05e62cca097c0f5025d25fe198925e91bb1d841fe47598eb207222f0c5a112fd091e2f088dd048e2eac33f800722192eae2f0827f11ba091c61f83ed0715178634988dd078a178451ec5af24be0cc437f45e1848e311446e836f078a2eac2f086f90dfe1c2c2cb85ab08021efc3a68a3d153917861238c4511ba0e2c1a08e41078a0a2c188812106621b5c36d832f1bb2386c01d861704421ddc3bd8827107a390470d8617055e0a0c158828b0d0e178433890231c860054020900f1a66389c129805d21892eae46e8247078a04845898a31151202246998c950dfe2edc2d580c9177636340b08e1900822eac6ec4c9586621b746ec81611775313e33586b8947b0ed462781e31022058451e4c8b8c1a1a1c331883d1065101e64a8407162531b62d083b512ff05840f148dd848e04846ac8cc512fe23743b38cab18da2f841378cd9162523760908d59198a25fc1238d01192a38d463682f70d2623746454d01962628c46808ba092ff09fc4bf8cdb80d601bc16c4cc59ab20e8c1f883ed19b632546628e3499b7091c0908b1314622e8466d8ad49b5b336471a432787520c9c1574d59848e311471a8cf799b22f02622cc4516260bb45ba4c3f878a30fc1578587065e1bfa673cd591d6a094c7534323878a0c8c7cb424791aa091c1d284050d260f1466bccd70df1091e7b9824698b30f141118ce6975700640bc440799ee2ec20d0c5b503420822123c3c5080e091a34ac3c50db61a5437c424795ce091c0e783c502421c443498feb0812491c37c83a507a20f9c15782b316d62c2c1118335234a03c462882ed203e36b43ba8dc91756371a123c34118b2091c917864f0e221a4c35b4f9d8192078266dc08903120de46f88cdb1a69071e0e3876e98b33164592441189a610424bfc3c51c3225fa63fc4591ad1237646e8c7e92ff25fc0504f9b860a0d8a0e3c453038d3e5e15383ae9f1b03941564f87840a01cc7a54f7f878a05c407081ea9ebb028470c804303d53d667138db3058a390a70cc0410141341603681a69a0302241bc8d3499ff01ac050800f022933f682a912899730f946058195197133e667c826904ba386267ccd3104a234ba67bc379148d)) (q (ReplayFast.packedGroup 6 0x13b627687b489e713cc63c932b1cfd4cbe0798fb6a65b0fc410251fd819247f2995c5cb0b8e3d82994c7630ff213da8e2c3bd081932261ec83fc89e7173c64485c50b923d82218c4f3086131c60208c70a1b7185c8e24b0386ae436a531c13b1c31296e0b1815f14c527e65818a5b02c227e2854c06f21512a964138ff7154a43127d3c6130cc5203e7d383ed11d1016e02d880ea64f0f0490153259c7a34f40938dbca61f18549875323a64637cc2908e70a647147c28e8dfaa463143c9188510a6433a0471e82711c9d4c7e2d285d29c7f4c7c71f826b1c694c7e13382631ca14c7601f842ea5df169c977531b89ca469297bc519024242f28b6c56f23493fbe15e86c09f030964094805d22da4bda277c4ef1f023fba98cc1351c314c3e01c930e8acf06ec2b3531780be00bc0de8096a2fb013c8be479d80fa1e72955d2ab10d94c5632c86eca6271844233907ea62318ec02e882f106a209c7fb836b20ee110c0c7919ca61f12b4216519d88ce4672986c59f10014c2e3068660a3af14fc8eb515188fa4542984c5ef0dd93d4e323824f03a23d4c0ae52ef87864bba983c2951fe520de41b8bf28327018c12d82bb0325367614a8d9c8a6f172429b4f498c5a3d2217dc61105f53566326866e832718ec0c947738d361dcc6ac53058e1a267c25c90ba9b5b05846d685e0a6070f5c7f1530181e6486297fc5b307d6081297ec0330c2a10ba110c03b0c3608828e2c29504ca471297dc32f19fd1b4e03690a88bc7178c36952f984a23ad2859c02d04b242ca7ffc0311ffd4bde02e82590129405e32390168e3312b401c8719212148ee70e8e2904a634d25efcbdf2475404e00c9012a5eb07847c585bca5e70f0c37c44f98b3213e486685bca5e306241ee82a2a5df1c4c37d52ed8b5207ca7a4c5a50ad23d22975c59d13114ba6326844aa5cf01d44744f9d8b463e7239bc26d0e6d48361f1920c858300ec160529387724a4a972c3ad000e19fc1d082b2a5c700c470f429180d20a42936c5ef24d942f603990bca30f00fc8c3481398d6204a892c1832249216e039885a96a30eec5a8416f886605bc0144eb1876a3ac2404c8090b7d4b86509855d16c14b7e00f8178974b005c00680ea8f9f1f3c5d24eb191ba07926a9cd5304a63ac296ec62d08794b6e1eb88d8a457206c2e051a7a34e48ac68a81291b014b667f881f09f5f3ebc2a45295a52a36ea54fc991153d4b5e1da8fe2953f359454f8d7688a317bc22852d587921bfa41cc8390b814b4e00f801101cd4b462568d909a9b093c1328d4ca233083c88c4c9d878a0abc64e82b2a59f16bc37f52cd87b23912965c0bb075d30e61e38c3882df13740b752c99a6638fc1308e26a58f119c7814c3383ae30ca593c3bb164d4b163498fcca587108430385fd0dde1522960cc9703dd4afe1da81e493232644785845b1e29446610982ae953f11646b5499188c2119c77f498b9322262c17b911893172a7c4c552bd8cfe001a4e4c59b0b3227226d4c295052636a262ec5af18b94a969528436a56f1b945df52b38b3a166c2cc8a8e864f0f1419352b18b3616644a852af87760bc45a852a987924a1437f52a7874a0812952c3c702e201340f54e319c6238ea951c17914214a860ea85af0b294a7e4c6897b16ca264a524c0c914914a7617a82ef11c94a6623e8142860f2ab45b28a4e82df0c1c0b750d98c56436294ace3b024e34ea88cc98d05e226422adc55b0aba15945e34ef3a23225e2656ccad1de549a65dc8b4f16ca2a2a933c0eb028149560758144a49f1d345b2524d9e1e3c742308d70a40f0f149034c478c52311a902cad7240a2a9a915c127024a34228f3d08d0005477e6dd8d91024634ea61dc76b03f10a8e15181f886570cac61d4ea3a3ce29142ab8a429c6336440948d3a981f39ec73b8d91181e387a641c5610aca2f12595c07300ea3e6a54fc2f5153d2ba61748b72933b2ba44ce4af79eda320c1d74aeb80e2050a4d8c2bf057638c24d4c7bb0b8126764d889a9133a2baa4d8cb2b15ee0bcc4d84ae995d2477a55cc9f30ac22b8a550cab905de0bdc5504ab995720bb45514da19b420a64751521987ae48462e0876b03f5482e05a804101cd26465518aad05e62642902c375159947fe51985611779267617282e9133947c61eb8390946f0e041bb899a8ab729142ad8a36a3cf15742b08bd2a3bf477c4d382f113312ba617a82ef05ee2ba28f2c55d177d477e17382eb132d26a617682e5135147562d68bfca227181c2fa86de8d1b161c889868ca39f16ac36c86faa39b062c6e388d89b0b033c6c2518385fe460a8e4d04123c207aa1a9c3af06a60b620e3c18b038d02660198098a38b025c3bc8ff2a37316b40f851b580e606a27d6c01f00223eb208ac1151a01361e2d6850e9a1f343c6d381bf1b0d3dce0358f73022d469e6c68d33024636ca655c00f1955468e007800d022d0c3e11780190be60c3a8d0c0450141045600f80190229467e0b08b96a2ef47b492686f68a1b03d48bb43fb8b561bf2189c5ab0a190a6e1fd8c0a83cf0734189829b03cd2bb62d683cb01c22bb254bc15f152d32de1f68cb6a333030c7be51978432386a8c9cd8f208238728c8c3b1063d46367be9291162e1bcc945518b809a1bca8c1c27b076e1cea1a8c2ff06e60d428bbc69b243545c61b9831ea2cf) (ReplayFast.packedGroup 6 0x35147128e571bc6017c134809891030fec20e841b071a0e2c2658499092e2204357814502861c3c00e801500460f247e68a3d0ae603ac941811f04fe0fb461f488187f60e34265886d12c60054011922712fe4952436c3fb273639fa434c3fb1289148e07789b11eb1098e4b1855504c610742aa88da87f7148c43482e1002a4dc4349871124b24bcc35d83fb0b564e049d183bf20460cbc0554523a6e2230c9b888690e220f0c291886912c64dc4449937510f616f440d874d24e22204436937725ea22a49b088f88a47258c44d856112b2148c2d5926491272574434896311960fcc494812126e225442de881b0e9a224c44092ab26ee23b49b0938092a3232c26585552699224e1dd8b6503c6224c0ac895102be4d7c454495da6e2230a2f0c3bb0bc124ee43d932f11a1236e96193728e9f15843a7470387ca2362334c89b11a2062c4ae45b781120bcc46d426392c617f430386ef04c616d49b983951d0d098e20e8027003a069c2a785b684a319a4128826304ce093c75c42518e0609446624885a41a221249bc4bf1b752426385921491ef417c7db48cb90d2258c9b885230cfe0b8438886ba916f0a641498eda90db4cfc43648b38c2a1c62458c89b0ac22562438c3e30d3603d490448698e26169c43885b110d2478c2fe86070dda22861ca8e7c90e712fc6e248718bae21a65f4867f26aa17149ca48019002107473448019b760b8425f8e7a872b24c4372895c871f387c6a68d5285c30e3c4b183950b524d542fa8607244e48ec1e7870f248e17140f786fb0d460b848498e1f1c7e2382301c80119c90e563018395071e258c9aa856f0ada21a21cac38f12c6133400e80150046489c07583951166029c9c448699186489c9ac47079d363a8412c8d488e073abc12a8ec88c07008c00a80e5071e258c1ca860310e621a4067922710d9180e1c789630c0622dc063922711ed180e1c789630192032c4504395a6aa36442e485c518023d821c7c6970e064dd43ec8697072a4e64301870326ea24dc458939b1c8a17041c78c348e074e649cd8eac8c0721cc49d88708a4725544618c1b12010e5629186030bfa0e54385939b0e060fac350810f24cd1c0e29183950e1a4e6c494870b0b72107420d93711136230c46887030aaa4d2c2b0894b12b212542d586a324b11c0e2de9377103224947a2912126f90e5634b8ead26ea1c0c3ec83948e071c443834395a6ea1a5c72285c107ca0f8c38183951196242408783169d5b4dc49d2493b8b361f62494d37526e24dea3ecc70d25991c1e73f85238d5a1a9c9d3939f0d2e148c1f28e448e070f641ef8928872b1a5c40c881b10ba1fac3838703072a0f6449b893b09421f6426045239d5a1ab435393a7273e1a5c9668e450b8224dc465839507be206440d892910ba1fac38184a1098a13043d980ef0a460c5c49d4eada7520ef47565121877a44829d4d3a90d5a1a9c9d3939f0d2e39142e083e510361d344aa88d1221e230c5b283fb12014ea69cf93a58d2e4e929d3d24726e94e964aa89450b364b32756c6ad0c0617f490186a09d3f3a9c756825b1d3d4e8e265894aa7430f7c72248f191e24a4a9cfd39927354e762b092f4a7371c344a253998c0617f481686a0a72f099c70f4c6581de319299bc10f266d4e560038f60a7272f8c284925e87ff0f541ff52d19cba4b4473c4c35986a206a6ebc1bd1bad4e462ce93769e8f4b6c7a392b8a71f107420d8e5d1cd2116473b4dad876a36b29c6c59d076a4c0a508c305142110460ca8410928f106c4a38e66917716742cc88baa71711846b15389883a106c7348e5d08b634ea9c3c5e102c21d629c2c6cf0df11dae2ae876b25b54e0e3f29288a70311542bc90cca6ff12e41fe524fa49e206a1fdc3cd0df21a4c1fd9112923f499460d48a9923e23b45b288a8a6fb3f9c49852679f320054011912f24cd4dee2cd8936a6f31dac7f253778b7a3e2c949476b8ed616f29bac59d0b3622da9b9c89b0aba25729b8c71126df235405583e712fe0e229b5c5af079e4dac92346f9879a1a4c37c5217879a485a9b6c21905e23a829b5c693162d1e6613d81030f314da62d593678e224d963499258a6c709fc5814c2d8d2630b29b0c7111fd5361e20d84211b0d44861c1912086730ef419c535f8836108436e85ab0a294d7622d8d3ea6b7106c21085ab0a1d48ee0ea85af1ec10ce618283830671251e20e8e732666116474848f19f16170a459c8b3128e033c478495192a205844494cf999f248ea97ac16125e91d6e3ad85baa6b307344ae890112aa25642698b650ed220529abc3d716a1228691388a0a6ab4d3426393538e1e17629a8c58d0ba94d0e2d3841f08424d0a9a7c5b10a914d0e0eb9342a69b43344a5534b92c6159444d50cda19a4d2c22e845708aa17f42fa841b0cde39828dbc3eb236d4d2e20d934b083a396a9a5d0cd08ae118c20e93331cd94d261fb8e38a68f16cc9a2c5a90ba94c1e30b930682bb0a540ae53438b6616529a0c58103dd433620e8e6b08aa17f42fa866f08363a0422c8e5e9b570a4c6d54f01a19a13da4c8c99108be11a42328f009acf115c22e8d668627106c2108312a67f228406488f6a67b118c6b6533b866a0ac299cce5f1cd6116c69e533787e23d2a99ac01d002a029a999c4550bfa17d4337533182c2377a63fc46718fd))) (q (q (ReplayFast.packedGroup 6 0x2843558e309c4f0844713820f1c36004c00d8253014234ca5d5c12105ee0bb447788e507d22eaa7a1c8bf018e23f276dc64d216d35866b38d609d930b7c63586cc9d73005c00680e49d5b0fac8f447f9860a48fa2bec5a302c221ec21287650ec61fa43fc84b10afa13da647c3d705de323c6514ea187e23a7264bcc970ebd3a6e0c5855d0545390e1f8810f040134c61f88d308e5b1cb49974e3f8aba16fa6ddc3c10b5247646dd81ee9c5f3d2c7c3894a9b8f030c09648e78aba239a6ddd2ff18761e8a6c3c70d083d32263868c889aa7466494445f584fe17d26a6c27f1f4617d616c8f6b0bea0ab26a4cf451e5d34c62d98e9d002a0812662cdc703f133061e486fa992f3d147f24c8987b2211263cd0751f1e1252634c35b0489316e12c8ffa987702d40248014986b09d4615c465231d303e7a58c01873607c2595c2f518b649c2471c5a70b660f3c0f791d925223a7410280b500291d5613f88e31ef51b5636a875489e31874278931c8f6f01643db4b0780ee3ef257cc5990b7d2bde269852c94b730ec2de4a3d826e1bca33ac67513f302e42534015802a3d320b7c01502dd26c600a92c092c70054954495d802a2bda4acc015239d255600a8c96833f00540cf46cd802a1b324a8c01518d1252e00a8af8902700544094755802a1d524a3c0152479251600a8c2a927700549474937802a4a1a498c015250924a600a8fa4924b005491c485b802a216a48dc01520311b6600a86d8830300540c0460b802a182a014c015005109a631d805d0c2609a4018891b218a249404b8373224e1e32492c6132055246e31d861304d2435248acfbb0bf2129a480cfc1001a457a47cc1391951178e30785e3218d23b6027913491c3238469c84571a6d2386232845f1cb5236e3879393244923462169263085d232e02384369187217490645eb829a010c2f548bb8092461a458c371217522a6021806d029a06b4825817c914301747ff489b8c723e9a449c041014d223e30a803f052a4ad217cc12505f105460a88f65073607ba442c3b50b3a49dc0f2488186fa3d1a43dc16103c121b600a83ed04fe0c143b38ca503b64b947218029165643f2434c05317d6451489842f984ce0a4c17c480184320a723f3c01501b63d5a38ccdf11a6a06c46ed4669940a2c1c1be8b148c0f296c4fc45f5802a18ac6604191802a064400144f38022414a210c70d17710fee96483fb1a7e096471743fb84e6096c698431387620dc49824263a41a3d0c7f2405b86de32da013c2f70801008e17a8dc8803b1fe43f3401587f6005400e939b12c500769aa805b003a008c9a180270b8a045c40040278b4e00543858f6107424af437e4015802a258c2799354802b005446180270aaa098c45881751b0d098e434802700b64dcc131923b0b6a24ec49288d11e8a0ec43de92b8804f0fec4a2801500b6230c43d889b03aa009c4ac8599133e2064412885d0f8e10841d883b3124a24041898f2d12621d9c90689148843016c43d889b004e25642cc899f104a1f1c00a88c303aa0f647f083fd05de0bd41318377122a24043b3893086270bdc4704027802a230c1ec842104c624941d883fd0f8a1eec4cf859b12a900561fd81dd0bea0054473881b0e9a25142fe8f3104c605649af40158aaa009c00a935b06261b740bb45fd8b3a267c25c82e08beb226c2fa816112b117d643488b10b3a49ec7984539a216206a210c17526bd107e1d8837d07f910761d992b888371a6c40443ab87e247d209ac5b5266d016e02d894b07f604d44b1939b128e016c09a90cd270216ac1d583cf24be428c37f93330d664e3a1d5c13512c64e049a588c307f64e6c2e19333104a4e3c3e386b31f9a098c1fd82e1111e23c448d42e1876a322209ac70f05c213349aa805b002a008c09a85b10aea489c9c99254826b133409a42e180b64cd209ac5a70bad026692f924117c5016e02d9355099215b49a18027003a06a43348df480b7026402d845505c217d400a802309960eac09a84930d7238ec349822d01d6303a09ac4cb08aa107420d84950d5e0b8420e841b1cf639a472e8e3b1cf2185438c8d91026a24da1d5c4cb05c210747be83a7826a0e5673d89371cd102664b184cb10d9016e02d88810bfa107400e8015083e181c20d842100461bb41ca86ef2506098c26584970a7205140a192a1023e03ac63c876680b70fec04c89632736016c0fbc4cb1cfd016e440809900b60e5413183fb12c64e6c20e801d0836008c2658499092e1abc2aa81431f9a03bc2b992b1250616fc08f881922963d140c181f711a10e562658e4c84c70fec44d894506fa249202dc05b099639f202dc3fb0132258c9cd8881083a009c00e8015083e108402d81a7035a16d42a482630ad6132c95081791176050c2df810f103221744428d3b066f39340de8ddc80b7132c44084550242107420d8e691cba34ec6fa8e4d006606dc02d4099910217f4013801d0c0e4d54264856d268606a4376809926560eac1d38367114102662fe860726aa15b426486ed004e00749a181a90ade2204011809922ce050c08f914b114102662d385d70b1a17f430393550ada1bb4013801d268606a420e841b093215bc22a801502f2026437d91131cfa0e541b48305226a0cda04cc5fd0c0e1bb42fa841d002a106c1ce839b1fa60d9c1ca8e711cca) (ReplayFast.packedGroup 6 0x1b0673e80a51a8a1b046cb80370c8239c2360c063014a351401b8e71049e448c3bb88271ff639f430bcc271d2902964478e8f014a399401880371ce2185c360488f814a399430e805d0c76119c447882317e33a4c450ce950d4e39f2052c05d006e39c412780a51d1e18ec4508ffb17e63a546e291c7154b11b473e48a180621e144138fc31d86231c98384551b2e3d6c74946c19b8a45a473e40a5814a39f230bc2bb049e185c9838e930d823a3c3c1c6b11cf91b06127863b08ce1b044138ec28c2f01743bb88271ff62fcc74a8e8f05231aac73e40a5806e39c48b48dc5049e113c8c291a71b2e0a4c0e880630f0500de1278069014a0a4401b8d4508b639f473291851b2e0a4c09486ab0f063a5201bc291014a185c73284571cfa3a1c01b904c8e2f1ac47494617982a0292148c0a50522351473e8491006e02a2148c0a500d239f41488d97183604a430b88a11d261a8c74a42918062029412791851cca1874148872f0eee1edc7f98dc505163a32148c069104e3fec0e8c6ab1d29029674780a50c8e39f45f88290814b3a3c323824f08aa118422c8d451cfa399401b8291008e0294463806b0eee371441381d085233a3c6cb829108aa118422c845d1a8a399474380370082029475c8ff1235216b41e5850703dd0a466cb86130c8e01a41278c851d6235140188ec3104e1c5c3608dc5057204dc05a811900e637ec5528291012d3b0e309882f0cc53ac6309824f22063a7e413908917e6371201bc647049e04ec09c8d971b8a0a4c01b81d11ea61e147328fc3182a002474748a19142402c6164e8d947a04dc94880e8856f18e417d82b7105e378c7fb88eb00ce37ea720c1bf0372378c61d8dfa8c430f3c967461f8c42187c37b4c01840608042c08c00865f0cbc8a64e2388ca42b26f3c011001a06b20cbc149069206cc0cb4dc3808a455a5f8c26717e1367e0ec892525c9362e1f692971b1536361eb841e9a9b0fb41ce830b061a24946a64d8b87da09fc16c823d079a362c49281d921c1362e1e683ed04fe4b947ec8d4c9acf0ed43de87bf1e8a1d3479781b503c5352e6f381b11ab922de45b8d9e820b01940824af78aae2bda440c3b1110121ee2d0887a8d23075c3484431807a10c2665c45f1acd319602e90b298b718d498545d18b4a1742616c05d18b523ae021912891c723ac471431b892642a2110c31b044125461d28950984f11e48714291849e0a420f3c3bb03cd0d4e1f68352820b097c0824233846644924d8c3c71361306e01b8c26927b2fec952435187ba0d42499c3e711a9008e1eb8022921f4dfc2df4235879a08d2483c8fd120e0f3488c49078d2623f2482ce23257123ee108821305b60b6434b8c6491eb3edc15f879a8a47148c6e148ef80ca3fec74a90511d19234e2d18eb0917b084474f88bd1d6a095477148bd849e099c76148ad8422083c383824f04ca352a452cf4d0429227e1b882ff2321039607283cf0b5e04840108b17046b1a4c88c40e59c8208d40908013041e008407282b501c622947a18d8d041e0484009802101c63d0c6c5889f05ea0a544998c1b1159227e44f88f511de168c663870d24ed229609080130042038c49e88bd11f60bd466542b5879a30b2072c121002600840728e41046a0ad44698f8d121e03d448388a5120a4a741e9870d1eb1243e07a890e9f1b0ad4090801b00423d0c08c8d80856b084c10783cd0d260ad2720c12100423e3472082149f1b1c441e185af26ca2c5a6e1cdb11b860af46d94f598b3a4b5a45fc3d9117d3d5e3a6881b17b125361dc8810917f1c347f14235824200842d38235079e489c58b48b5917e225c4a688fc90ff13f427147c387da0db211acf8d244e1f0c0908013004a234c7ac8f5702ee08d41c38d8f1bb621fc06380cb11693d6638785a70242006c010839b0dfa3d64108820f0d623fd446f4f598bae16cc7ac4f57a44e004c109801b00420f247ab895c9f2f1a9c16e4f8d8f86084c10783c3055a08523e1c1210f853db61da85a303c53abe2c393509c471ef47a2885d1351386e2b685d89757388c6ca8e1b1756362a4a6c3b516a20fe43df874d18da25326ffc3b511ba31b24d4cfb71f2e1e6a496c9a90f8917462d885690ba1245e108821307e23aba466c56115f10a3679a828c910f16bc0f64235910e245c493837d1111085610a83e7125a0fa41f5801b004a069c7b6821111be23344898897046a06246ff4f6d922623f417288de925b24b410a4ecb8422083c75392f91d9524b61f3892c83fb1a6c08181fc842b004c109801b042a00841e188eb075e03ac0014f658026006c05384cb01413abe08782d89d3f08441078e9e9a9f353c1298eae9ec30dfc44b4f59822e315a7abc013003600840ea80e300053d361098215077e446495e83ae9e8f15849984e41877e004c109820f00423e32470c8e12671389e1088215200924660e7891894b32964621491989424602443c88706e60dc44464887910e0ddc48c4bab852a3632475c1d5079e3db2472c2f51b1921fe475887f02be227a469c1210026008472088d31756038c4724bab824239044698bab11de0bdc7134e4191be04841798e26975707545d54e239c36388c1498e409c370a6414b8e1a916b3df445a4bab87ce0f047b648e58242084400982130036083c7fa8e2705da2eac47283ef05b6)) (q (ReplayFast.packedGroup 6 0x388c398872f1d2e3e447e18ff7235a1f2471285dd21b6113489184e711a1002600481050da5002603788e90c9e33b41f6914b06ce0024082c4911cf90026021821100de193c676830b005223a4643913f1c4a0c6c74380051cca3aa40848d4d0f4a10fc22b854f16322e3c10c8b52800b00146a281391d1e002484d8e328013391c082800902723a3c3d88e87000a351424586d32646153c6fd80371c4a45fc72b8257046504e60028d45058204e2082c0051a8a113c23981391d1d020e1378e46800b00240028e8f00a2188c21c84831cf90016004813908aa0014719825f1ce218e429e8e971cfa120474380831c4a09b439b8817038606e44178e571bf63fdc03c835b02fe3f3a041c005055638ca002c00506d620d4130813908aa002429e8e970c1e1e32002c26b027211547238c651b2e083c0048005065a1b24749860d0272115472381931b8a30ec6fd8c1f105e3fdc31d91a50a0e3a1c03386c0800b391c09c84551cae09d400480051b2e0414719863b04d23194712836b235a020a082c13908aa097c738805f18320aac712400582721154004810504be0012082ce571c6609a4712820f235a3a5c3078105032637ec61d8dc4800b39c472b8211000a3a5413a81390a06371409382d51cfa120474342ab9c8e09cc12f8e7100be18e4108813908aa0024318917d1cae0afc6cb802d02520aac04a42bf9ce218e409c845505f237ec15f8e872636159a17cc273001230ec6e2812705aa3a1c28391a485ab39c431c813908aa00240e1800105570dac29e8083906a431c74b400584e618e409c845500120afc74381c3010620bc41a8ff706d6019c25f80051bf60aac6e242bf8272120473e42ab9876365a12fcaa5027108ee1398e46827300240288f551d2e183c11d825f02720aac6a287d11c4a00c48ba8fc310620afc91a8e9318b63a5416a90351ce201f480442d588d211847438e710f3a39f215fc7d11c4a097c0048f551d2e08ec1558d45006245d47e188310efa212c18c84e50a0e178c2348e86855704e4004805122ad04e671980090272141c8ca826b807e389209cc0090476014474382ab08d211746a28e711cfa01c44268c271d263a5462d88330f42028c84581391b2e391c6e282971a05097e0048e5704d6097c712426b84d6351401f8e33055611843d242ab84762c6a135c0092152095601f8e328477002411d8e5704be389413682551a8a42a4719425f8c6245f211dc27504d6097c6a28e25043b370c71940098012391a0b4cfb11c65056e08c81ff259500260ad82c100121dda0adc0091c4a08746e281691bc63514017815b047639c44858e331a8a3a3c73e82bf0556194c74a423b9a8a39f40b48e8f08c2056c719805d04e6378c01780091c4a08ec16a8e93183e1d0441a812908d90b566f1802f00a605a474788f321563a1a11dc1691d1e378c0ad8e330c1e183474b8e9304763a1c608836b106a2082155c63b00ba014c15e88231f0218346cb8e93055628f20adc1691d1e09cc6f1802f001238940ad8e930c1a0b5474a863505f239c4230874100be198c09488351cfa11b66cb836b238242fc74342f9843a371432d82bf1cf90b5610e85031b890afe236833e82b705a474782730012389415f836b106a056c3e842bf82d23a3c13980091c4a014c6f18e7d196a1f444798e7108aa3a1c02f90be801308746e281691d1e378c01d8267057e1b5474982d510623f0c46380091b2e0a2c0268a3d1cf90b566a28e8f04ce0b5417c8e7085ab00dc7198e8f04ce196c24288370cb60b5433986a08dab351401b8e331d1e099c01d93071f8620c417c8e710cb612147d386350149121622a833e85f3118444d42bf806e38cc7478267057e3f0c41882f90ea639c217cc07520c10afe13388c70012416c6cb421d857e08746a282c1890a39f210ec2bf08aa087471280371c6605a474782671bc600ec02c81270f6e306417c873106d6365c7498fc3106a311c1608e970daa20de74a86351f4d0afe10e8e25006e38cc0b48e8f04ce378c01d82bf1d264c1c7e1883102d23a3c3d287538c2618e433042f982d23a3c10e8e2504ce378c01d93070efe0dac01b8e330f6e034c60684691bf639c45fa8e86857f087471280371c6605a47478de300760be415f8e950caa0ae431491db08710be601b8e3305f2365c3a987a59f6239c23a9c63904ce184c7ad8e93255a4c1a10ecde30c62087401a802f1b2e351473e84852129087610e8d451cfa12143e8421d82d23a3c3e8821d0d832a94738421d824e1d0425f8bf082d3378c3608dc51c8e08747388471089e3514017812722f638cc01b82591c4a014c7e3919500f613946fd81b10292034c398875302d22fe210ece471bc639f48c284831b2e20dc7198c150fa2351471287a5043a3a1a41bc483006e1dde3e88e248d831b047128e7d09061f42360cde3007e38cc7238e7d230a45a42418d971ce21e94743821d1a8a011c47c421d84ca06fc22f821d0e2d02962818e94807f391c01bc0a51a8a00dc738803f1cca113c747863b0c26093c36088371b891b060528d45006e39c401f8e65008e11cc19f85ef087100fe0528d450d82371473e81390d82371401f80a51a8a00dc738824f22d2309c7478e95111e00243bb8fc3104e20c447790b51bf6118c8a88e86911f0a2c149920b1b2d) (q (ReplayFast.packedGroup 6 0x365c8be879f1c49025e2cf803300be1f2404a84bb09a604a48c04093807e00243338e8e80bb0014732803f00123a3c308878d010635140028e6500123a3c73e803d012639c423a8e87006e3894107805d007e20bc41a882706d62fcc8ce8c651b8a39046cb40938106351402e80091d1e18ec0028e65006600fc049882f106a4c444138ff706d637ec5f987c9012a4bdc6e2409380123a3c01f863b000a410c7324083807a002474780830c72025a041c083007e001473280091d1e18443318e7d000a39940048e8f0c2220c47c8842f09ca20bc7fb803f007a123c23c8e871ce213bc26b80671d2e378c6fd85eb029a1c947124083807e00f40048e8f000a399401c8d971cfa123c23c813b1d0e0adc738403f810600fc6a24083801208ec747403f80123a3c04180931d2600fc719806f014a3a540048e8f190e18ac02290d91c8e08bc89982a9054e09c432d8e571ce20c8c58184bf048a0b446e2403f801200fc74740a59c8e00247478c8704e6096c13382711a8a38cc7128e57008a0aa4125409380123a3c0028e651c8e09cc12d8d451c66024c6cb8689116602946e2409380de024a04bce7108f239f2049ca631cf900f60048e8f007a351411d80971c8e20d41b5882f104e024c73880051cca00f46a2803300123a3c3db8dc5238e0cfc74a865b1fde38ca049c0051cca00f46a280091d1e1d1417d8e8710623e4498984e50125025e0028e6500123a3c30890350cca39c40048e8f0c7605a2049c639105e3fdc3e485190ae900f658d80091d1e00f4041ce2504ce391a01ec03d0439018e13380a7008a389202cc30b24b500f60048e8f007a00fe12d8e46807b00f474980091d1e001473286111c8e00fc7388bf7114100fe01f8e251c8e011402c8dc511f239f202cc0051cca0024747861100c639f44118616807b0024747863b000a3994308866310623e449878d97007a39c43208e7c807b001473280091d1e18ec308866310623e449878d97105e3a7c7234009801238cc13580590c923a5401e8d45214e39c40228e7d092223e44394059a2d600f40828d44807b002471980051cca00f422d84651ce23a1c72380372002389201ec0091c6600f47238c2d05223a5201ec0091c6609ac3c3836b0f0a3e440048e33007a395c0028e6522fe378c6018e9725f6365c6328e46807b0024719805d000a39940198c8504ba01647128083007a1e143c38f9106d61f6c42080971d0e06f40db8de31bf6053482b91cb1ce23a5c80b8619085a41fc250859f09d6180a041c0051cca00cc0048e3308b611947388e871cfa415c8b480831bf500f60048e3304ba01740028e65006600f43e587d31fee1ce44208097012a3a1c0db8121015a37ec82b8e71202e146485e403d807a39c40498dfb00f63f0473e4093807a39c40048e33000a39940198e7d22d2020e72382371b8900f602c8e25001238cc12e805d000a39940198c870faa301c83b8dfb05720d0404187dd0e72210401e80951d0e378c090804f029a472c74b861920fe13940be83250666024c056cdc5024e391a049c07302b60452041c0091c66097483b8343180e1f5402c8e25202e020c74986a31d2a30b4723408380ba00147328033041a321430a92fd085a134c2cf84a101061ee43988727108214ba041c4a11bf6083c0028e650826321426984270b3e1ee4393852f09ae378c041804f0e3a02b407d80151b89020e26a814b102901660048254807b116c98b40099c8e024c71280591cfa02c40418d45000a39940048de3007a049c6e291691ce2116c02f90db0e2d024e02c80831a8a321c7238129024e365c6e2804b00ea44d202cc0b1010635140028e650012378c01e8e470272371402c81670fa61ce438f809304ca116c2328e251ce2400474341679c8e39f438b80831a8a04e46e280591cfa02c40048de30c9e00147328c870c2a46fc743848d20b23a5c2188c03184a12b422d8e251b2e39c4025807d226904e673e80b1010635140028e650012378c01e8c8700ea140c8b48e951ce2116c02f87831d26436c4598e251b2e012c89a40b1810635140048de3037a06c472b90751bf5020e0048de30c9e321c89f8e250106365c09c8dc51cfa12443588e931c8e0a640028e65095a00f405887430efe41641108e968273020c6cb80051cca321c89f8e250c3a193c0048de30a06391c74a8e7d09221ac474984ad212220fc0b3905908623a5a041c06f1cfa124484540099cfa00240028e65190e07446a280330272115424684771d0e39c4991805f20ea01e472b88ed0106070c71280970e623f0c0c9413983a235140048519190e216473881391c4a23b403a817f1b89074600485190636124439e8e870da64c8a004c00922fe389473e81391a8a12448544193800a39943588e471d2609940ae4139800a399430e86b11d261aac74a8e470ce2099414a815d0ef620f434340099cfa00246e281390f4a05fe25f81d0801300246a28e57000a399464380750a0623b47238e950106389473e91690d6239c4749845b00be18fc0ae8ff9088504e609c8e7108ee39f209cc0091a8a017c22a8e57000a39946438083027201d428188ed1c8e3a54712863f0c3a110c60d87d71cfa365c7e18137117504e66e28e7d0012351422a8e57091a3a1c0e1805f000a39940198c85097a391c093826f1856) (ReplayFast.packedGroup 6 0xc9426485550826106416084f489930c942d885a70e261752192c3251285113620c8415089912f63878fea864b0c944a944bb8a42297a248c44b1f7a17bc0068438866701ec7dd432586660c949a94333864a0ccc2d9847886671334467887907b20cca242c95b0abe22620e8c3cb1e6e03640f780e103a111e62d38478890710dc21a800d228d0cce079833288f31c3c2ea427584ea46aa235c413082a022c235446d8be2129a1a1c34108d90c96192870f0685103e21a8fc90c5a1bda1a4d14f09ed0d0e20988cf244e23fc056887905ea0d0c4609393250238da192c555064a1c2c1a4840f12ad0d260e785550826106420b859f0f6a1d7c3fa84f50d9e489c5f188ff16ca2302192c479090611e419285a30b3e22e2192c479039e0f642aa8419082e1ed413a83250ebe1ef43fa886114be104c20c88c112ae3db45b282e1219e13d40ac88ff06de0d2449186cf078a48dc497448385f6104c38792471f92399a23cc555081f15a444c895b05ab0b5420792da88ef0bec4a4444f876a0df48658c128747169c00242fb874602b426382fa885b16a41e58f37041e07ba17dc44f085a15542b782fb12ae226420984190b4205849948c6c85f715b417d88cf12b6230447183ef125e11b637886e50001113e17d844f085a21e41a18952889f233c81088c0889b09d43ff852c886316cc2d485d6885b250c75683a385f6233a1b5c0c31f110d0e2098417198e168c8fe4333882a105c7d981fa86370f9446c855906350bee17d870f0bb20ccc26488788667105420b80f309861fc43ba8fb6864b073c20c84170afe1dd40fc4323898e001218dc76f0e4e0b5218cc2ef19210bf61da8cce84ef086413b42fb913215b42aa895b05f30b5440287750e050b5620c8415031614b2160c6cf25dd0afe2da922085730ef480a42a5854a0caa15bc14d04110aae7e686dd18f90aa618291bd06790a9e13f839d06160abc7b5804b00510a664068668852b3d1442e88f4852709142bd887085232f647c5894c84eb105c20c87b284d70ec40af88dd03bd09a61e785af2319097e12f837306ee2e3212fca2506e228ca12ec17f2212030212bcda9116d0956024914302f109262d98153040905460ea81510b2909161f1869b1c8908ee1e78c5c846f0ecc45f423584f60ba416542339bce4502117c5210a3a3822110c02902ee05f406c91b883e30f2c0f8421d87463dba10ac10f05b9084e7048e0f0a3a3832108c267043d004e0098d9e841f004c61d41d1802634c20cfc0131c5d064e0098dba8303004c436417f80261f9a00ac013002905be009816e82d3004c4d841678026258a0aec01312b1056e009895482a7004c0cf414d80261b320a5c013129504e60098946824f004c4a24115802624ea082c013126d039600989308163004c49440938026249203ac01310b501a600986d880cf004c0c040658026182a014c013005101760329078804b014c197401380d2004c01286b51c75009602e802500261c2c46f890701620414179886f122e0454464405d8126084446f820f04a2004c02e86af0d52389c635875507d201d447e812700cd024e10888df041e094400985ff0c121aa402e8c6b07da1bba033c8df0422083c12880130d6a3b1202ec21111be083c12880130d6a1abc489805d1d8a225c46f8213041e0e047b0894112423cf410a405d91be0b94483402580261014452402183d607b41cd85810409006e34d8798802708d410a894111be006c11a8215002600940588ecb00ce0e347f5833117c605e200dc01b046a08540728093244a21da00dc235042a237c02e81390422083c128838b04260e341e48f650d7e092435e86050bfe004c00d802112ba0fb435041398bfe17dc17e40b191be0bc4483405d846a237c058813900ba0e0444b4139846a23f40098235042a237c1c683c90426006c108820f101600844ae83d11fd60dbc05882f112fe22d2093c2f1128104561c583ed11f501d646f8075124e0de4446406991be083c1088ff480cf379446f8211041e339c76588bd1d6a3a9c2ff85f700360094337909908aa124c23f8ecf1dc23b5c27880690c8e1f2c7fb80670886190c7038519212e3b92082c90712820b9c48940b1842a2502056c5b3014b169c2669038812f0f2436f409392821c344af4083819e32845b2407586ea0e04444406387e21d2202ec211041e1c1c4568d4e807f06ec0db8d3c807b2fac0278512806f42947d740098d7a19cc35f40058ada4122000ce47006e002474780051cca00042338d4508b239c4038845500c500de0048e8f000a399400084671a8a39f422c8e71184e3a5403884550c22422c7238d9723de38948aa803705261dec71987a10cb6340c19f8dc48003391c73e805d1c6600fc0418d45000a39940198093106a0dac3db8dc500ea20c47c88fc30422321c000930f02ba365c71280b5026e406c025811907e21b3480f80e7059a0f2c1d78153029e4d04102400180ba38cc01f80831a8a00147328033012620d41b587b71b8a01d40048e8f10623e443999313105e3fdc108803d0c22321474984cb0d4e3a5431a80971ce211d47438c0509ae3a5c6f18627000204a46cb901b18760932000c09310623e440028e6500123a3c30884d71bc600fc0418d45006620d41b587b71b8a3f0c02e8e330422000461a8e411cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad47b5852119fd197e1498b828c8f03a43018d988c870c2c1b6464181c200a231fd04f001512be05884ae8c7710ac74446318b3a166c548462d9d4615cc77044b989722f62313d03d1bb500865c18bcf00422a6a30cc611177d182e17b82f3169513d627a860a8c2f2e0c1768b228c230bd45b0460b96620bbc5a545e3973e1bc495b80008b7716ec2f1460997062d845728c29179d18165ec8bce8c07180c06580c914d9180e5ac80c7152117fe0778ea08a5b03cc29645f79e8a2b941eb85ed98862b922f5c37d173117a65d7818915c9179e1f68cb083a30f5c572401d8b520742005c01d0015179600e87228bc700743f945df803a20a22eec01d0bd916ee00e87208aff007438e457d9e7248322b8c377175d159e1e584e68aa32b947f28b828a7b03242b1857c8a5f1ca4286412d9f6e4744096452da3a63eda295c3c709cd148613f83cb07e2075c1128c5518b2049c6528ec88a3b0bd411b45158a1a1fbc906451398aa1bb2285c377189913be27788188a0f22149c68125243113d617a8ae889e33a8c2b98e3c89df3d1499744eb89d62cc41798afa89d70ba41768af0813316cc23c870f20760262273c5a923b207bc024824987de092405a8e9c89af497c1078f7c899304e415344b78d36483a259c5af26cd12c64bf80aa895f030c443448589423f94081869b1ea111de2b98e8888d70e341b4441987b20ecc90682e71e7508a634d87d8807b08a48f6803c882f1c549934413a49e2f62160c5a307ca234c4d092be803b0b04209801d0b3a106420b928d2455104e00e82c10b3a105c20c81cd0f6a1fd42358769090a254c385841316ca23fc9b386f90b561b3c4ab847709e9122e1d288d480d316ac03486f6890b0b04386894288d70074160859d039a106420b857e882b0b547a5431989be0c22010c3d50631007600e802112c10afe1be83d714b105ce0f481730672083c0a58077057d0dae2da811504110086460802106d611da1fbc46b182e0fdc443436b8042121444c856512920f3c2aa8413082a497c7be902506d6030c467848b1cb6111c0a5817f1b6e03cc43c448b8832142c31089530cfe166c48c448986d6497a242c95b0aba226223bc8990ac2255a226c04d204d0dae2da84d902da05cc19c8c1d022a00a422382be867316d426c85ad03aa080c60790b9022909d62da82d504060ce460740218042256c16088c1089a0e4c4678953039e16bc2098419082e166c13a87b50e161f8c923867f06d612da228c2d50405113616088c108a211344a1446b80a23d5491a8620889b0f643868159003a104c20c8415082e11342cd85bb1032206c3da87e5095e19fc310853d19aa3334668850908ea15e2226c891089a170c4a7882506921f1c20f891c88a3497c460444d882610642cc8f0115f10d2626c85ad06921b747e6817518723d6c28a43f7988e18821c9c5b5236e0fac7be925f041e08121a4c5af09b21b740ba856b0a210ce606a8114864b13840cd816b21e10be660082d58216041c01440218042226212ec2c307de16b41008f4b0332162c0bf825d02c50b0e085927c84eb106420b81cf223900864608275031600844ab88cf031e060c49790f5079e497c0a580770826105472d85071cd509d6160827511820b0c38582d5221e233a16ac2c300422304385841324be0b545f189392726142c72f42d5882a106429688050eba497c0ac81c525221c2c5f183cf08260fdc8138e3685870b0420a84190a5a1c9c40e85bf0b36254a13ac415083214b4402875d0eea073c16a844d0b2e166c46081f907a224d487c8159038a0dbc161416381624282010c2c100420be42cc84e50a3217a420984190bca177c2f38415082e0d2413a844d0fea13dc27a81630362447438086d11092211c41e88310d0a0c9419c84550cbe0e4c237847308e235da1c9c3931ad6121c6b643938912122c78a4339803a10542b883391e2e35ac023923486730ce46bd8d79206e003491a433980e211442a84325803a104c20a83250ae23c3477f8d6500e240da192c4130bca177c20a84550cbe0c9477f8d6508fe3c2a192c01d0ae50be62728519003a104c20a8c7b18e60be463740218b32104c20b8021018612c43f290de80430ce40108325115d0ce62cc84130832105420b870d07b216f488e881910360e4c3fe87f7121e14b40d984f6864b166420984190b7a206c3fb84f70637056444342fb8e1a0ff2010c59905f600842dd870b221e2302010c5990826106420a881910361ff43fb852b0a5a13dc27a86e5030605640b186cf004222ac19c88a685f70c6c7be889c85f311bc2b842c1803a258213ac419082a09d200ec325003a0bec4a4895b1132121417c8ead119d0076264856912ae132400e82c10b46155420984191132058427b87f5039a0d2620c84170f690b0600e81cd099215a42aa84130832105c4a788910b4205841a4401d92a623041608325099215a42aa84130832105c2d491dd21f2030c0ac846b10ea167c258801d09ed11ae19287130b5216c426685d68583254c23b8325099215a42aa84130582225423587df0fca135c45c91dd018612cc33f8be889af104c20b80c90b4612c2160c3250992155420984190b3e135c3fd84f702b2480416088c089af11dc19284c90aaa104c20b87e10fd211ac25880c30192477443e42c18b42) (ReplayFast.packedGroup 6 0x206440d8f450e9a1f943a08c43149e13b4567463183ca4b1426189c50986005495985c11032206c3a687e505262dc453884ed16dd125624a80470939141e13f83c5228a0abc64e86b71d72088c31844c38a0e130c0f28015078a066c06192eb0b82206c3a692bf1311141e0f292c509861a2400a92eb03ca0f14349850725061c72283c3d925d6170c40c881b0e9a211428381cd076a17f495f80c3056609e43ab8345137d141e97585068af713642a4807b20c5130e0f292c5098616740f283c50b82206c3a692bf0186066c26183b50b3a170441287c707fe206c3a68cc716f9130e00a92b32602295400a81e5078a075c261827f07e2089462a812705be1a4c64e44c3802a0a4c53c41e583ca27140f284c30da620943e386d489871c94261801503ca4bac2e0881b104a1d343e392930c8215ea392c1e5002a2622369c01503ca4bac2e0450784522602261c9b903cb141c26180150da616741dc85c110361d3439381e48da700542618a8a8a0f130c5c644ed8b3a073406484a11f3a13b407643ff85de0ffa261c01509861b4c2ce85070b82206c3a68cc715bd1b4e52a87332601130e261845505161c9439c92830d661ad43568057070e38d472a8e511ca60bdc33886351915130e26189c5002a130c975873d0b8220943e386d28e7b130c39e89948af74a0c4b844c3802a130c2bd8a8b0b3a1cb22bdc4c30e7a2b5a261c0150e8a0f5c93a83cd0e860f5c5468a7d260203cc62183b10af61dc4647874b0e5229e4261819b08be371a3a2c0150e7a29541da859d0b82206c3a6881115bd1d0e2ce85068e831cb4568473d8b72133c39cd2830dbd018e13f80628e6f1674399c59b15291c9e5dc80c915151c96941838700ae3962391c7230e4a11649ae47259cda119c69c47239cb639842308d368e4307646ec4091812226144bb815f136d1c7e24e84970c4610f238ec9c5132a26d408191f08e2f0f2c0f747079fbe46a40f546df80ae0e1c7264443a336188212fc679048702f4253405780ae07c612f8ba280af097c02b41a5834a0674014405794560df45c4401580ae090c02b81f1002a0d2449686d48487166c4e641f180ae1a2402b89c90dbe1c1c0f88243137e110c4da89c9133e0c4e46188188487267c1a0831313720ec436c41f18c321b5c38386df00ae272464486e10b5e0f2c0f781f102d60cc419a86170e2e06941b4917304860e9409c8f3c8e2f26fc4bc92f113291c1e36f80571392267c41287c70e0e1c5c94189be8e2f0f6412f82fb076226e2383c6df00ae2724290822913691b7e02b89c48db30f6440c88251f961f1c17d46d5938a2654369c9791b1a26e2368c58322911b362bc8e888d131a244e746c1860a0db2344c56112f11a161ec8d868ce749bc63f938b1df90ade1f882b68ccf24542ca40c18b0a0302332c01f09c247aa320c3b111610c4e56283131599185e06c864088870f2c0ea827f07da3f6434982b50c4218bc36f419b8d263daa02bc19b0e5a165c0f880d901860f2c0f783e50c0602c493a857b0aaa015c1f2851901e64cbc6699213025a48243b886e10c7a1ca4261843f08be110c2a787dd00f201cc3c48c2d1b610c2e18587488c0716642cd8bcc896f01c48a9419b83362b5c25b8bfb1572185c4cf88250f8e07544f98603159a1d9c308c293157d180e1bb8027154d12de56b83d915be12e4110c9f3083e2b120cdc19b002b4a0c2da83cb03aa13642d68bfb204a2bb43018c1d03de088400a80770b2a154c25386010bf21bba0cdc4b70b6a066c7bf814d0cca3df406180d9022a080c07786110e9e0bdc1a34665829a0a4c50f419b8b6a066a30cc6930c4112de2da8f7d252203640a68115040a080c1e880ef096d066e92f8f7d2522459c20580d9029a066c30c414d8b6a0fc47a582050336053230cc1190405185e2cc859b15b512de5dc84b716ed18461498b808c170f8408184b68c131f5c221460395da0ce22ffc4f500420f0c34986f90bfe3dac83992fb056917fe2dc802126ce16ac4e8861709e117de1dc8cce8bc729149498b9889eb1c4401042fd804216bc9b3902d05fa18244e8444f847e0b72205c019001a05f2144c01f029e0a221aacea317ad0bf62d780211f1243e41f581d507861c449b3936b04763fc420580b721ee0ebc1aa8fce8043008491389d10bc6113c27a85f705ea07445ac8a6d05fa2ac22fbcad301e6182a27ac44f13a2008491385e30c0613d45e792270c0617fc66385f70ebd17fe2968a5089eb14b4569444f8042274422792270c31113e01089d1244e178c27a89d1244e180c38785a7179e17fc33f86fd079217ac22783d916a22a6a2ffca9b198e168c6498764889f29b45078b3b07b2113a27acbb516962a1c27a85a30bfe20aa305cbb516962a1c47b8ad289eb13d45da8b4b150e2dcc2d1910c8bc7008491389d10bc602643088ae516c2182c5e7465f847e1f0a305c0cb0a59178e010922713a22ed45a580cb0bc62b4c296860b1621178e47183ef0bc517ae2f58a448c0b0fc4471444f8b46113a010cbd70c0a0082318d13505b904be0978cc68c0b1c345df45ed9d4611da010c021177e274430283d9104a1f1c3088dc916c100865df89d1079a1a4c2f686310b82206c3a680211ed6030c95f8a9a8bdb2efc1ec89d10c0a20647a285ed13a21a4c31083cd0cbe)) (q (ReplayFast.packedGroup 6 0xf0c9b485ab123e2ad207fc59d1529002e005801516fa09142ce920d04c621943dd85c301fe27bc1c989e081ff167427c8adf0c06122454a40af9b32032c52440399c7639ec15e8e2a8017074c00585df0e82287a005c00b0626170a005c0150e22074c2dc800b0b5e2f8c87c90a31d11002e00a81d3220e170c40d87e50e9a206442e87110786166c28c856b09ca16ac9b093690dfa0c5433f84a1251248cc01c85fd0bfe073c1f28a5f2422296c88e86c5015e03fc0c2800a8bff292c4788ab68bfb228c47889028ad716e436645578cd61af2184c0e50611074e00a859b0ad6155c1c985df0c2226d2005c1d30015155e2b58557077e00542cd85c110361d343f285df062a16ec944867f24b216ac2fe85ff24e229e22ffca6910f62cba2fec7751301177e2cd82448b7716ec06480cb14d116ee67089808ad707dc2abc711002914e60d9853889f70c6c27cc565178513463868bde85f70f6417d44898ad61222135c37d04d50aae1e482aa885316746b34427877218c220cc55715f10846309821085330fcc14c42b987ce0ae21a1c51906850c6e38685fc83370f340cd4229877e17fa0fcc06b2631065e2ae84f883030f140c04149879a1a4c37f40f987aa0f5c55d40ed86ee2ea201ac3c901ca1bea00ac0350e1a2ddc01a870d006a0054062c4850841005600a8ad680c318f43f281cf094203e434c87b30d8a1b9c18d884f24661a0c2ef4035845200d42cd8b7c806b0314268842707ae08a42e088250f8e107c5b4822916fa00d41a48427018a134411483d70b8220647a281f9030a4864030881b0fee1f945ef87d90c7a073c25087b30d8a24445c0856101d903161148a1e806b08a401a859d0b3629ca01ac5190452134421383d7006a170440c881b104a3d143a687c703f2106453c403587ae286c44189db0b362f7c2e092191032206c4128f450e9a1f1c0fc8f31257e0b840a48061032e00d4062863e884f08a400a8abe81db166c07c8699063648cc076867f0186188444386cf02b213ea20cc3b51e6206cc95c4229802a08a4131859b15bd08a61148418863710a421385ba838b186406f933b110d06760c1819d038a05fc18d460980b205fa2cccf2d159913565168fe7173913465bb8419977200542cd84190b8110fe5278c131581106640c8f451fca2b5a1a2c59b0b3228e217cc37705c103ee2cd80fa82030b9c50940cd85d630c200ac0cd0e1a033408080150eee0be45be8419052626aa17cc0cd02021ddc17c859b068a08dc17a89b4868b040400a8b3485f309d4066428387aa0be2080c10116fa2a542ce824482030334141859b04ea170440d874d02010c565038b6513b50be61738dc885070f342cd80cd0b82206440d88250e9a1f1c349827505f21a4c53c83cd0b6a075c95f8c6d01860acc1408283094e1b4c5c042f993b607341da8f31257e0f645ef82fb01861b841b782b304f21d5c18a8345142a338c50b42758b3608a2080ca7916ca2cd2066c0cd02022dbc00a8b4708421ddc7a789c082032ddc0668777002a271411a8b4e802b487c00a40cd819a2ee207dc0cf273903365bb859b146616d4545869b019a2e8c18b80ef24361fb4394874d103e49a460985bd0d262e347e691fe819b166c1f1869b1c8a1c2c54581cd019a47fc2d58feb242e2e345a7926907720bfc64a40cd8b360f8c34d8e450e1612840e6893f0a3216e42de93771032206c5c6885d0fd61ed43a68feb0e12486c26084d1177a1b8437180fb020210fc2a4887b09aa15e4066857f08aa1822060c5b5064a030406d80d505aa045410140c18b6a0c9413a82f9022a0b5406046758eb6483213ac3c702e207aa0a8c5b5248e16bc7be92910cea054413a47778b6a07542d783cf1efa497c948827502d640940a886650cea110a3bacb65134d03067a583a50182303a3b7c15b110d1d760948d34899309fc264430f861e279239cc0070e724b923a9c75313291d5634d8998877f1d5400a83bf225e02ac1d2875d0d26335a3aec755002a44bc1d283bf22b51d5638880148ea7040c4da474f9cee4e5c71d47459aea38540d88dec865f0efc34986f905660ac41d2832f08111d062b28b788da713642d585948a9f1b4c2a740f581ea03cc55f473d9eee194483244c9847a13240c883ae8e7319fc84644c9861a08fc26447338b3a4e72396ca050ac22c82393c1b71c211c961d4815712351c766e581251b451b562f98f788c231cb430846d389be1bba287c4d90a1e1b4c051450f808e010c28746d380da01c49104059833a0162315d0d7056517de7408e2d04b638f22c3c1b71a3d06be0d78d1f1a6a070469e44e983b21e02261ceb9210d0ab635e80090d4107966f48d71036238420b2c2b30c560ab200ac5b9002a366c00a870b02ca130c34986f9242e1a547f592470dae161c2cb842103ca2a2c5de8b770a1a12843f68729251a1d3440f8f9d09d216f20b2c0150e160f3434986f90c82130c00a870b0d26491c2108165171a2ddc5458ad707c617da0b2c0150e161a4c92386f9242e16ac94181648d132ee45c6894d151505963678b8d17462a2c5de82ff00ae0592320c27f1f6918c617f815f22e113b623484631ac5130e386801483cb049c283401583ca4b1426189c50c6209fc26181e5078a0054959819b0d263ae48468c9d0ece27941e883f10b82) (ReplayFast.packedGroup 6 0x1b0415b885100961bac072833c883b4a0c01140bf8e2216d40eb85ab017e496434586648803008c2da933700150be62cd82f90766166c2e0881b104a1d343e38b6505f60ddc54142f98b8220943e38a6f05f22d121a4d27724d10186049819a8047018401189f2863b170440d83198e9a0572011c02300c20c26005870d205a28ca0aeca1316ca279a011c0610bbe05741df800b07ca166c2e08e450d2e0c2418c88250f8e284c51983b300461b644b84309904a1f1c40d874d06122d944b2802313bd0c264b589d90e86282a0aec00b0bbe01840ae859b0b72170440c881b0e9a2d944f3805914660ecc36c8a2a82bb284c2d6819b0186166c2e0881b14661d3495f89e680c301840ae831d0dfd0186030831d061205741df83350e1a0f9458a80f30b6d0cd63868b4e863b002c484815c8613057403085df19f506760bd8d8282bb166c2e0815d03aa01841df800b103e20943a587c7033a177c2d783cf1efa2c5c05b899506122b5c2cc82f515690c2612083090266262c18e8aa286130c24556431987da09a20cec061033a0572120c3ed202906767be83cf077e16bc58b80b71032002c2778f451fce179c4df40af815e36644bd80cf131905762cd85c100c20efc005881b0e9a057494f902d060e331c52a415d80c20efc00585df0bfe206442e879b0d2e297c3708f451fda060c7db80ef1ee208fc1f685b90dce32c41c6828701ca0c6408292d51f9a160c2c086d10aa615e423d84750d7101860ce8061066a177c386800b0e16166c1e792470d1616f42b291ff1766057426582218d3e155a0cec061066a1c2c923867f10361f946a9406180c22f620c2c24105b901860ce818500c20cd400588250f8e16b455a83b305f60ddc5664185830a2f620b2c3ed03aa0f2c13f80df1ed605947ec8139024e32ca0c2c19d104a1f1c40e845300c20cd40058221243e0d2455c818484430f64110431d88020df456243098d0a2aa20cec5df00c22b5a0c3c28705b506161e785af07da0754182860910a206140b3810509be1ba41844185860a0fb434f86eb05ba1b041b2810d06de0672030c3350bbe002c18e85ad0c5e2f641eb8819103620947a287c71fce107c20e83491e8a3cbc0c2818707ae07ec7f3885d0a321e6c52f859b00c1107602b841d166d18be5ec85b900b22062304c1d5079e0fb418283af050a21442d7823f047a059c072876f02b60aa634782a880c32eb4495806116890c7619a85df063916b606f819a80b3217452f86e10f361a5c7a28fed03063edc07789a907da16b465b823d19624a2c1c6839f02b601640bf81f30b06160436885530af211f423a813e8b5b0fb42d68f4510ba32c44d4839f050a08f4058860903e50c76005859b0b720c748ff92f10b7e20645d1843f996e1a641c6431d9efa035492f834901620c747a2885d1f6e1e6c4d49253047a01f402b84bf1c9510a61da843f08524ae43af81bb1a9110fe79883b50852070495c43358bbe002c3188741087e1c2c37f83350e1a2e8c2449268866b16e415a819b0d261be490b862f0b561d6c02b83350dae049c35d84cb027615e40d7443f887e1b147ab8ab516ca2952362c43f0c62177c362443f8e8218c42ef86df087e4b14902875a887f177c36f859b17b2206c412874d0f8e2b14342843e8dbf002c2ef86310e82066c061859b0dbe4b143ad8bd903c3206440d8f451f961d347f681b303c22a0a3adc5b91c9a132c2bc8c831c9d1b7e005819b01ba0ad42cd85b9229a05242c185810b56170436f8819099615e45ee47418c62177c1c546c597b217fe40c85ff1e8a2a2c4be8a828c63002c2ef86310dfe18fc3628f57060e0e0455347338ece18f237fc70d15ad1b1655a8ad714aa0f6459346318016177c31f86c50dfe1b342b2870b0e1a1b8c5d98feb162a132c3188e4c8dff2f64373ccb710311b16005863f0bbe1b1438586e707191b3638586cd0dcf3fac371c70d169e2a2c07d8bbc8d9b1c34545939117191b1600585df071a16e418e869990ba3d141f68cb11fda297c4d4828703061b84166823f01ca0c6408281671f9a160c2c086d10af2154c26592988c7f0fb413f83cd0336362c06e80d7021a00a427480588c7b19a4318c37f207d184635682dc8bff206440d8f450e9a3f9c5b28b448bfb1a4c61f45dfa05a002a2b5cc1316ca2cfa18ec81917b1088e0a08143008203aa00ac71107861be434982b325f60aba005c22316fa166c00582230e160054883936f0e160f0c50f8a79157e15ac59a80cf16ca0eec3af87650ec63d143c987ab1fce2db41f3912108122bfc5b4836f0432057c18e8321072e1b3c75982a08ad70f9450f93691702158452d939103122da48908b6c8447002c38582230c063fac00a83130446166c2b592b28b8729bc0648732853f2d94067829e8ad7002c00a910715be28fc385856a8447002c1118015220e2b7c51f870b0b862f342b093788b87441c56f8a3f0ad74d845ca8313152a325c94944f9890a27a2244d07d1fcd088e111800b0e164dbc00a432f87c6460a189cf9907ce0af61c480aa817f0f0c2da83eb03ae13649b085ab0dfa1bec2ca868b094e02f405f83172365091606580c914dd088e00a8223220e12144f94223802a002c883848503a71c2c52a81d315722b8c9c880fb0e662b1455a80c30d260ac4111832e83a7))) (q (q (ReplayFast.packedGroup 6 0xe0418d8a74849b0e04591418d804609345ec88250f8e1a142cd851d167e2f6441287c70d0a002c1f981210042166c26886e517121a4c5ec88250f8e1a1440d874d198e166c00583f3024200843b58a7d0c420634562424d8046002c126828b1372166c2ae8c890dca01642cd899f104a1f1c40d874d17122b141538b3f0ad60a0c53e813d16d10a9e90f8a7d05320c6a145cb99049b12e434240af9fd611da011c023015e0a2c5ec881f0e962d3c0998b1483c340a489c817c839313a40be411384fe0fbc1e581d51ed60abc06c84c9075e0b6408982a68047002c01180af00422f6440c885d1816072430c8ba30016166c0f08021031b16bc90b8693079615742cd800b0b723df4948925f01b2113421581531cbe31ec73a8e831c7a37dc254911d0d5a1ad42678615031a14947428e8108aa208c735824d1c590a2e01180af138909c610283ef137507260058023015e00842cd855d0b7216fc40e845310361d3414582bf03ae271416283cd0d261a2496285731cea3a0c71e86ad0d6a3a1474086710c1a18d4343883b106209c499085f703924d8c1c54271961e198c29e8a5c839302241768271039229c40b08b70858b3a2473f85770ae611d4240848f091a11542728e731cce351c74886390112419c98942bf8b3607860f08020815f008c057800b05fa15742dc871117c60a5631d925e815f008c057415b8fee1d342ae859b09a6058443d928d095613da057d1070b36002c14a805902b603a438880ae82b7002c14a859b0aba16fc40c885d1816206c3a680591266056c4c780c910f64da4564429593a213d41148646827b043c09e42259efa4a4413b80d502a6390a100d2b7174504f61f78f4b0402160409e419f869a2b343728e16827b0b0c12e819902fe20b409e804303d90446948902924bd008e011859b0016044481691e50b7e206442e819f1c862efc6058f7d252203540a98ba2833f002c088902d177e166c0f041118016008c0cf91e5044a487c2cd81110b7e206442e8c0b174609de7be80d524be0f3c2d781d507de0b0c0bf80b102d20a243458442822316fc40c885d022108962cd800b033e0784569848516e5078602c8ad6833f002c883819f0b3615742df881910ba016460589331599067e5ec88190e2239245c1829515c9008e011819f205a2a2a0cfc0230016067c0f0859b23ca16fc40d874d1826043c1f881d724d209fc7d18b8d044a0f1462a812683c3441c0cfc0230b36002c81691e50b7e206c3a68c130e9a166c5df834300b22b1c560830703030fb413f85fd0301056e02c8c0b149901661f28e9a8047166c0058059004504469068b7280b3166c0058059220e47942df881901db21749068b7680b3166c02c80ed11ce20647a2885d0e06302c56640ed8b722ebc5728bbf1fce4bc43b683550e9a4d842f140598b360164473881910363d143a6870318262b5c7a08ac480b316e45728b83177e0f9c38883c3224210245cc85e306de2c8c3af87650e9a3d1442e82950f16206c7f68fb70f3618b42df81b9058a4da413b92e0804729e454d83e30aba106a005c2f90bbe008c21081e1079e008c192811101da0afc2da800b07e201641df89cd17522d7488087c50f7623340cf8bcc82230afc02c832503c2008c00583170226044407783bf02b627345ae8b950a3a0bd41be8603095e1caa15fc059077e0c94011834900160c9402c83bf03c2075401185af079e2c5c1428241139a2b7c5ae82bf17290166005813500460c9402c81e1001616b41a4cb5d07662b7c5d4816587ae142a02cc1e10046002c0b28b5d064a0f640f085df0046002c2dc8adf00b21ef46e482f116390c962ef8023177107860118a950046177c210802303c20efc1a4832506d64a0c2ce80ed139a2cac5ae436b877e264c93c8aae8693177c0f083bf004627045a3842124f22a12192c3b50b3a0f5c21485bf121e14e415141e18bbe008c21081e081f7206c3a680fa83c3078400580230bbe0dac41287c70692043c18b83250b3a2a142008a6a864b008c1b588250f8e177c192440181da0ecc17d4349804616e400585df06d60d2456f436b81fe17021a4c8191e8a3f9c21f8ba8864b0d2454a80ed05c10786005819b01ba035c0f083f1021e0daa0f0c00b0bbe066c06183cd0c7e1a4c13f838b03c2165c959830982924b147da41e18bbe008c2e08adf103207847a28e4d09aa3f9c26584fb14fd0be60118a3e84d30fa43888f9881f72a546098b94817f28344ba927913c1008e134830901f6002c0118269080202fc67d80cb0e1a1c2c2da83f10b360be492383cf0cfe4a243f2881b0b7a067c8ff42f9877e09a4385802301d21b8c9418feb00ae0e1c6c740fb817e10041df833504d102fe17c8401004609a438580bf221e166c07d8989153215842de881f0e9604cc53340fb8b362d9407d87650e9a273c3a5881b02661cb42de42f988020efc01182690e16443c05f89af0b862d7a134c40104d2166c19282f90a3a25e217cc401077e284c134c59b064a1f6434b82f908020efc005802307e209a217cc32508020efc20e82f887274e0c40d433d8d4a059a192c3250046002c20e84010726166c1df83f117464e8434b8268864b10041df800b0b3640b41a4418784be061c253415b879e0c5c0898111034616d41f881d7064a0c14304876f02b6) (ReplayFast.packedGroup 6 0x6c04cc5b30b520754387934701324dac7be823b017214ec101401b803627a44b5821b994614bc3b8401b84f60b9c16582e70036259a097c0af12d62764177812e82ff169c01a40f7948e02b407b40fda19e0dec86540f7948e03dc5168a0d143604044f740f781ee169c387817f13e6289450f80fd07921bf433f89e70106284a0bfc70f0b4e133446d92470616029492f8f7d0bb24a0434580350b6205ac2ba817f0cd60274224849882030b9c00d40f786220c2c4f984cd01ee287c1f0821b020228ca10dc21b1416277c067827b0b46079a10dca1313ce09ec18340f78e1e03dc50f810101fb282c4ef8c9716c903de18981cf07c20c5c4458a0b13be0edc13d8b65053e0c243af8f350cfe1a0c340821b07323d1442e87950d760c0c1808fb70d2e03f407b82c90e12179432285dc862f0f841d883f906321efa189ca19140e4d5c4ed430b8e1e133446d83cf248e2f8c8ec925f0bf61a2c06a840b0d42287c08f82ad11d2148a184c0cf19b22d92183c5a3019e079c5a842f98e264852170c0af1b310b161e6830885870c9c7da42bf9e0a3c742328d72854f3eec19f8aea85430e34120838a852b291413bc34314550976583815a83a709fc1f6830a838b2a7c4c88d6082b7194c7d882dc81ff0a6451940af815e032c06489d8815f2594067896a80b34b4c7f881a88047016430180af02b6008c07f800b179e07145fd8b950d0a1f143dd88d682b702bc02c802302b61c2c21086031fd60c4a0adc00b00462f3c2ae85970b72180c0ad8bb903a60aac962834883a72b7c4408b9482b70f3c38882950df503fe07d842080b3016438580af00464dbc2104059815e008c07f815b0aba016471f8c89104a1b943e38adf1752067c4e680271639067e90f822481ff008c0058bcf01fe067a0e2c02301ff2ee407dc711221d02be0058023015e2a545e7855d06360e0458e40af804603fc05781c50046441c21040af8046056c07d8bb9001616e42ae80ae81f703ec71f41c582b6008c39b8adf0aba0b12057c711015d067e02c8ade82b7002c5e7802380461c340ad419780ae0e1c6f84163831e1b94672414b85860974083814b02c602c41ce80db02fe054c914415b832e008c385800b02b6067c8878335177e479438592470cfe166c2dc81c51b36032c1c985bc838b3df4948834301aa2e8c0a98e4304ed067e005802302b6166c0cf86ff23ca0b145df419f80461c2c9b7415b82b6002c0118197033e157488386cc833f441c5df415b8016008c0cb81d30aba1b340058023032e074c00580230aba1c2c2dc81c526c244842b982a7069a1bc40cf8e170e061b940ad876c838b15742cd85bd1032206c7a2874d0e0607120e9cbbf0e16166c5b08ae515362d94067875f0eca1d8c7a287930f563f9c5d78b2307ce0eec1e1912108122e641b7821902be420419083970d9e0a8433f92f2832f002c01181d3057e1c2c90b85ab0df21b3c349924705c22a2c5de8161032d0b86011870b226d0afe3859137177d074e011870b242e16ac3499247001616e47518573057e074c37f818b1bee13cc7f48a8b1e8e2ef20e9c0230e16485c2d5800b1d461c2c349924703a6166c162c18b07ca296a15fcbbf205a2b942428b8285570c140ba82ab18710aa60c7818b131d0a9e1de81ab09e60c141c1900e842b16e42f641c594aa304c562418d850a09020c0c5af02273df406a8168819b1a4c08940238016008c0c68181019a07145ec88250f8e009c2cd851d15e907165ec88250f8e009c2cd83f30242008426886e5161a2f6441287c7004e07140ea876715fd07162dc82ef17f613c2066c02303022f6441287c7004e206c3a68cc70b3614740668a56804f0e0401340cd80460fcc0c0812117b2206c3a68cc7001600842cd84d10dca2a0c01183f3030204845ec881b0e9a331c00580210b361dac0c68305019a29543488a78819b2f6440d874d198e20943e380cd14cd06060118181038a08542cd855d133e20943e383d9135e372417889a4842b008c2cd81c50aba267c41287c707b232243728181031a0a9c10a82a91b920bc458642a98b3615744cf88190ffa322437283d9101201645558bfb1682134c13a8b29021e390c0c184a115ee447425f8c20842b06340118181038a0a9c2cd855d133e20943e38c890dc2016410a828307660bec1b782a907da18247eb42a984ee2afa10ac18d004606040e282a70b36157402c827507b2166c4048697166a2ad43048214854f166c2ae899f104a1f1c40d874d07b20a9c6e48b6505e2299a153c59b0aba267c41287c714de2bd41c082e0838b0604011800b038a12e45b083b30ae20bea0e2c18d0046002c0e283c70b3616e415387c50f76267c1aa817518723f3436e82a8854f0f645b08dc905e22c8a145c2dd09ae1b020e2c3d90b3607143e287bb133e2c8c1c08a9b164e4b820e2ca9b049a0b820c0c18d0046166c0058181038a157464486e50516487c4df428b8b3607142ae899f1036322437292c502b72a0c0ad8bac838b27442dc92c50d2615c41aa831b038a2a6a0c0c18d0046002c145859b0aba267c41287c7030207543b3921f136a03344d24181a58a166c2ae899f104a1f1c40d8181054e299c0ad8b20854f03341c0831b14f10a2e4e8859b0b724b143498355133e20943e38181038a16e41aa8b23019a)) (q (ReplayFast.packedGroup 6 0x35c13f83ab021e0fc40318c550bea0b6465280dd0126195403c8139056e0b0c2c092d481af0394883810901ca487c07e801b079a33dc07c8feb0d261be490b83270b0616040a8810b0716043409b8153074a0acc06b811502ae11420a9c1d70e92054c1408114826f04dc5d8415382ae0b54104410da35a3fa495382ae821705446198281021a042a0a8c0dd1881042e14083ef0b02160c0a9872502160822086c3ef235a0ac406e8153021904de378906d0ae6326c77d40f98036042490f870b19ee03f496280f916ea29dc1808b7e821b0c14198817922e604341b140f987c605445e040e581ca005408440e5821203f407c81d30d2a09fc349819b0df2485c36b8585024e19f435b86bb01ca193c09b82dc83a707ec20380fd03f603e4112801b0e1604240cd92c501860c640e98fe70eda3d143a687bd153a21ec95d8bba8517194403241d39742319c0e941fb81fa04240098f4101f1043600c911a8027362c3b3810d002503e607e801b021203e47f58225242e165c54e828b018607ec573428b866a2f420fdccf703f62dd45dd8c9710f507ee1ec83b5257e1d7c3a68f450f7e07ec1fc831505d62e1207cc01b021203f490f92c50e1633dc18c831b01f20cd4061828b06490cd607e8109258a1a4c15891a525a2132c2bc8cdd1d06397c2568d92864b098c5ba431b84c629da18ccad514a62b84180c3d91bfd0a2e1ec88d281f32edc07c830081fb03f4816828a8627168c840428b81fa0c645cd810900364d9c2cb8693079a43fc5c283e305162ec417f83128633042407e83e7062f1c4489742c9801a05da07ec10901fa09fc00d86930b5a018488f838705720b22189c15f0772073484081e3042e1d7c83d82ae81fb2f041128b9b07b22e1408483130e16485c54e85ab01f90c4e1ec801b0afa107a180cdff17950b260bd83191bb6467c53d42c58e164e120e9ca8111a62e9a030cd8b021a018400981d2857316ac16240158e2202ac245801485170ae40844225a43e04220a8ca9d1bfe2f52084cb63059204249b091070e22448400d84b115ce0c045d8410997820424164831300360f64112840717a20a2c7f58bd502a21bc48378bd70ae625fc2ac8efa844b0c4c084822517a22a745b292830ed20b247f58bd5039a32345eb431382120f64189870b17a22a7467b8b2686270b240cf80c1058d04260848bc086030c4c54e41098212101c00d8ae718ce0ecc5d88b251fce0bc4624410987b2042467b8bd105172c949578a9c82130c5c16485af05162f8c36d86d7170a0fb4304812702120b74086816885170c5c3858cf703aa0b241ec83b307920c441fe87bd10ba0c6c1808abd074a182443387050d2e1b84145431b87660b245c286091209056e0ad8fba82130424945431782022b9a164c2c916c50c4e244831285930c5c164801b07861c448838325063616ac37d86cf066a29ec561906b17250cd600d8a9d084e1e9c3d68f451e6a3f9c5b28adc86370c94883801b153a0c4c3af8f4506350c9638891071f3216bc87c932717c602ac1e881590d9e0dbc5cd83b705fe0c7c3d38b8504f61d5c0e78ae6862f0c5c5d84321876e1ea4928873a86373f9c573431982f62a5c6ed431792660b261648bc086070bc41738afc85930b241c68cf7148e2d8c5cd8a9d06062c92164c38d19ee0b245b18b9b26da2c9218ac10315f90c4e2f08b6517950c2e00c800d25450c0e0af82190606376a183c3f3223d0c0e8f08e1c859f0ebc167836c86032af41208ac28597427c1b642c9879e472207ecb85164a03f45ea42c78de241bc00040fd85d603f214dc3d9053503f61da80fc8573487c54e429f8dca28aa14ec5f10cdd08ae2d388548037291c913801a83271c5489b417f8e7a0002078c3bb199d006e00d80f1148d04ae33f84b481e30be451f817f032603a450980f117d219fc095822b1d5a27aa115c3bb04f608ac164412b9d5a2752078c1f5060203c409583150ebe3d14165412b815e31444bc40f183ea0c041f280af0e2a2fa433f80f1062a276c4b689f70eca0eec34682f30f260a7c400827905722852078c27b059203c41748ca30eda1dc43a6878f0e961e5c5b2829d02560b1c12989d6859309ec4b2896907760b220c9c17f03260c0450f823512f10c0627c8a068597285c4fd896c84570ba414f417f8e2a3ccc8f1817f21ce10341f589f282ff478c0e782cb1e660e2438a921d099a2fa497780a526c21a2c072822b0b6215d433589e714261af45b2922f0ed23fd40bf42cba3c63ccc1c4871512fd0b26172829e85331694288406786ea28aa00dca47244e291c00d8a3f00ce28ca12ec39f208d019e509806704ba03a405788e512f1041636b810484bb18144f9806712f2079e06582f50a59019e51f8067146503de12e844a80cf284c03380f682ff280464689fe80b72d943af83d900b62c9a07bc5a70e1e0f648fd84cd13e6279c0ae875f1e8a3edc07780f705324abc502412f820a1bf207bc3c90df61bf436d86d7024e041435e80838c9e0b72033c70f248e1a2c05285b124be3df45f183cf244a236c2d484cd0aea08840bf80670696102c0008f9f01060bc450240839bde434471c401b948e03dc51f8a1f0036282c11a89728037006c097801b015e08d4173827b07aa25942d3870f0b46020c5a8867f03ce1bf41e4896e8037) (q (ReplayFast.packedGroup 6 0x4412085c10d02164b1c15f4153801631d20a8c00b1791052e0058bb0827b09fc12e413980162d8a031c00b048e274a030c00b1735015e0058b848047002c4e9401580162f02009c5af0292033419480628017004c00a805702a2005400580230e9a206c5ec8b948047008c0058b95171a331c4dc40238016018453e400b802a015c09c8229027a0054011800b13a249e4507413d82720184011800b13c504e609c8061002a14642ae8ef30296279a09cc13d002a04e42ce85bf10361d34949897902970a4451f413982ae0186011815302960f3c2d7801300c228fc2cd851d0272284a0a9ca3302a340b4030414b827a25e209cc6930c820522030c153002a015c09c8abf00c20054149413982720054131413d802a015a07ac0f50ea503164a6875f0fd61432030c9b5132a12144e6405b80da06a200ac05b205a016c00a80c5004601845128a3f13ce284c50f8a0504320b9413d8308821f17bc85b40618e164dbc02dc70d0449015e02b902d021d015e1128023147e043c02d85ad00ae002c0118061141e166c15b82f11401018602b859b07ca073c2e0883910323d141518f2f0a4e128488e405b821e015c009800b004604f44ee8a2319722884030805b141104f602b800b004604f44f181d31452018402d8a0e827b015c0118cb9033601860308a2a821f0c5402bc02313e6015c81680570016008c104819f02960a5202bc327021e015c0058023027a0a5202bc0231466015c0118319021e002c0a88a1b1476283414182e70f8a1eec20c8a39029609ca0a8c59b00ae008c50f85c1104a1f1c0a84057821e475402b410f864e004c0118209144a043c01182890337066c011828f1425066e39b802313c227645ec823710360bc41aa410f80260fc408782b51b16018c0cd804b05c10a265168a0b0826277a0a8c02305060542139ca2d04e6289a0cfc00b033e4cdc721813d0b02379c87c80132051067e1f580c50782497c90f916709d20a2433b844280af487c062800b004616e47518573033e0c741c3805709963bba193c02313e5082639b80230412279a18ec0c500ae1bc41c385b90aee156c7638efb053e287451782e7141d08260058023027229140118a3f0d3619d4104920c863303140a989ec84132184431872904110ae613f869305710c3e1f690e886130eec18442018a320802180c3db064d042e2aa810a80c7075c03142fb82722d9a170c3a9061d07660ec866485130764144425784ae387a160c2c1052f368414b8d9c85833aac6d58ede856f0ecc98142ab873644aa147c59d0b82206c41287c70e9a4afc79881cd051d0a8e7a2885d09763fb20e9c3b503a50a6e7e88402851f0edc1ec8237051e0bea13bce031db2147c768427387620dc414d426985ce0bac52b421592a219f20edc5af248e1a2c01a41d38b3a0ada0caccc30f7906360398c9e82bb3ba42948ef6815f076c0c64013815e03140ae801306d5057606280af02ba1ce43b3415d815e08a40118276815f05743858023001602bc3868feb032a3d045194195948a16e42b98ea313e61bc40d5829f032a28aa0aec00b02ba4b8410a8023015e03149b08a3303a60aac4f98a3f00b6279a0e9c023042a4d840058a33015e2fec13b831904d228ea0aec1d3042a0aac0ae41d3815e08545fd81d284d3278c50782c11451085601180c5015e002c7518215146605741a283d913e609a43048809108a0e4488b82a284d3002c139859b108a0a7c522421580163a8c062826902bb008c10a85bf10361d340ae427587da08f436042738046002c19a827483a7008c10a85bf0046206440d885d0e9a09cc0e9829f14bd074e005827503a6278a139c9ef13aa2d944f4423b9ffa46d210ac59d0b3627820e2ca9f038a2644665933c83ef3ee485b416784de09cc72841378142468467440bf8366161a057c0c5015e1c348168224815f0c0428c81d7018a02bc09b821517f6008c13b876703ee03a417080be815f075c062836b0ece02bc087823b004602fc2cd831c815f03140eb836b0ece008c1f88f4b067a16041e48241050a059c11180e9017e02bc6c841678d5a113c0b3433d878e075c1f8830510a214842d78609067a0b721aac74d06a90cf634f833c86d7008c13b830082bb057451f41678d661ab40b38287850e0b7a0c2c69f030901be03780a086ab275c4fe8b6513e90b0e2a7854a818b0c0409c8153018a008c1aa870b0a324d8475189f307c2448452182c314550d560628f4102a60c0401189f3197228aa1a5cdd71a590d265f6807e866b32e4513430180160c0213ac02314750316062870d062a09d2062c2750272031409c82750c162ee213ac15302720cd413a8ade866b054c56b432784f60b949254325816a00a218dc145028201ac0534319804627c218ac26302710c060118a4485871b9420842c1819e0b0215bc6d90b8106560ca8e16856732ac65442818dca26fa112c0231465054e0a98023044908262508208844b441c5194209a51a146c260415382a604e20fdcb8306862db20e9cb65141d055e01189e682a7008c13a8a3e82a309d450641398046287a09bc5b90ab615dc744411587c2488a086cd71021713b415f410980e63f5406840fd9bbe37440dc8d1e81f335cc926845d1ad10396028843881bb01ec0d440d7813e0274014409382120f3407e80e503ae) (ReplayFast.packedGroup 6 0x489c5aa8bc302a62de40808ad9015a08d44e3410182a2489c5aa815302022de20a9c151244e2d540a98ad90c0a02b45468403138d054e0a8922716aa169c38581650ebe1fd40a984cd17862d945468be311b6497c3678bc502b24894921859f0aaa3d7c5e341659e8a059461b89c682cb3d147f6815102ca4394052c5b1014905960a884cd1e8a3edc077922716aa169c3858b1b05e2059434f869d006a2e448bb919682cb0b7435e823f0c3e19ba0a9c133138d031e1228a8f018e2d5a07ec0fd003502fe38c80bf0379052e0c58189161105262c585d4826b04d41c0837f065104d615b837d05c1002e0058335052504ce5e18151244e079c5aa40cb85ee2c6a009c35b00f2004c8414085894e19e4143403788723d2421b4013806e032c83a835b00f2111432d865901f202142da85490b0616d42e98013063902160d381550a9216c40a8403781960d6c03c8c69010a00dc2c0858d0b6a34148608fab1f520e241c5801f07d20ef487c8ca5075e0b34111408586b601e40658c6902aa069c09980cb09b202142f78f8f20ea125421e8c78826704d405440cba19241d4099849d01960d6c09cc6f10f9e0002099c35b19ea31a40d5905d019f47ec04940cba0ea0d6c22a823301f10316049806280c3004c193405785de015a009c3b3018a004c00a81d300c2074c1be8f668027031409c80130196033c17b82ef029204cc15f414983a60b82099c3d30d260f340a4821702660a220a4c2ff07a61a4c1e682b5055e0ac4131827901861d4413582c5084d033e34983cd03a60e441518329039a0ee40af837305fe033c12e83db0266085c15782b104f2030c16981de82670bfc1b983b922ba423c1d640cf856a0d1410b83128197074c06580cf05fe054c17382a3076e0734063815f0519004e009812b82a60052067c32905ea0cf2009c5af0292485c367870b0256033c099801324bd04ce0e982fa819f0c442d781490126497c7be819f019e004c8b291670a1205ca095c36b06ea0f8492f81d302b20dc444f8f63083d033e0cf92910b6a0ce4088820281970e4417a8318818b1c4404980630272032c25986f926ce1b3c2cb80c5226e0e0c1b88f85084d031606584b3205a0ecc1c98397073203141ce40cb819e04e488383b3205a032a067c3b3019e0e4c1cb8319129a1d943a58133057d033e0ee83b3019e0cf4184894d048a168c3b287630fd21eac21386cf02564bca067c0610776024c0ee80cf01d20f0c17f837302be077c3b187ab063e1b3c37d85ab0339032e18a838306e20dd41bd83bf04f60ba406583b7248e2f8c92f82ff06e619fc36781590f2104e60a58093004640b403181cf02ca3f9c3b6874d00ae0eac030832f129a04e4259819a82cb0e4c10d839c8297024c0b2814b031207d40318307032e0e1c82a8061032a066c9b5925f002e3ea20cac1dd02be189a0b2c1f50e161c44049816507220f5c1f081d3072e065420f41658e16005401181d300c20ec40b2428d87be0eb414681de891b074c4a68328853f0d3414f448ba5a22eac5ae44899f723eea240c17b09fe47e21d2c5f326110be617c80928597169c049429589e6029a148c3ed0595033e14a83a5019e0a4214ac0cb018e0a5223bc61d043d11d606789ac885b16a42168b1687f343742ea43d5946e271217dc2fb05de0ca2139c34505de09ca19ac16106690ece049802285070fe41d983d505d60a0a235ce0b1ab606e477740f981f24934234845f1e21114623e90ec889f160c2c4444d871a1132215c42b1629113631e871888771b042354005a096001421d422f845e3bb2123c17b048d10fe6fc843f1a81110e28292dc887f06c46f0437987020de45d1442b87020ddc58644298ec231b2210c1c31bed03f607e8421036206fc6fb44219a7a06d4693441d96460d0c586441b85aa43ba20cc5a71981104e02690b0880f169c2e942bda38a0af21d6c15f2222101a1a5cddb1a6a417485741239a8236540918dc0837b1c6469381bd1ba107061d6834b0386070468e43ad9a5238340df8dd2874330f45f081b118a5000e0018191075a0e84003867f055e41a2208c933071110267298d41037a3782203c2ff02be41c2183c01500c60c1a201c0c705ea4452200c6230c521afa069c0d30e6a32621fec1dd2275002e0058a96860f002c183430380160c0a00dc00b00350fe60058c4487c7002c67b43e18016319a1ebc00b13790f5600589b2878b002c59943bf80162af21d9c00b13850eae0058bd0874b002c4e5439d80162daa1ccc00b15010e5e0058b868727002c5d3439180162e821c1c00b14a50dee0058adc86eb002c565437180162b0a1b5c00b15a90d560058a30868b002c5db433d80162cf219ac00b172d0ca60058b8a864f002c523431d801628d218cc00b16850c560058ab28613002c5ad42e780162d32172c00b14050b860058b04858f002c57942bf80162c2a15bc00b16250a8e0058a88852b002c5494293801629ea148c00b130d0a3e0058b1e8513002c53242838016268a139c00b16f5098e0058a7684bb002c5ba4247871a19a43038dda846f01ec0368498845312748b68498844b049c4a882de8193032452b80cb14c1032606380c915dd086671a875d1b1d08261cd912c83a7002c123419f80160b1a0cdc00b1539055e2d48c2e8127002c049410d80ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5642aa824d00ea2b942b88cc502960bc45b04075a4be1c3c5f18f7d01aa09e494084cd04a209ac94883cf015a07541698075013a035c2498bff022649b40a786bd100e08d415640759efa03545f1929124be09e4056814300ea0b5c42f866b06d2076c79582d103c10b5e35e810d02a1093638783f3049a38d4169c97f071909361268a4485870e348c942b98bde11b400b8fba85473a0c6a0827b014a0a7c7458e63120239ba147cee71ab60afc77841138b52044a08ec11d21920d92076c0ed0ebd0a266a08e63052639ba141c31f164509ce1578d3a84c732b46d1425d867234ea128c5a70e1e4914135424f9a7a0a5469c42199e3e3c240528d74840334fc19e8d3c839346a44658144838b0b4c2e682e11ced04d67348e5d051a39da095cd7505263c4a034c27f07da1d9c0e4406387364272005c4c700ae131c26580630016006c09a8e35098e132c031838c8017080400584cb098e008c00d893300c60a0c1f6812b019a04d413f8f7b1f46401c8d1806f071a0862030c7112405002e00584c700af24cc030400b8d5a1a9c26584c700ae1a7c34e83e300c6006c923806902f6002c1c68dda80af132c263802300ae132c263802304e6131c12e84cb0d5a1a9c011850d0fda1d340e292470545057e1f6827f19b503360af82f705e603345a7415f962a0bd457a80cda44e033417282f706a9033609080630256057c272834502ea04d412780cd05120e341fe424f85ee00520afc24f05ee005412782f305ee05d41f78121244e2d2450582630112238c59c863d071a29bc0af834a849f2c5417a8af5244e0d1409582b9051d05d61a381750403131c030417582ea0dc40ee4175871605d20c2c3431b9d05d60908201068a0e2c2d883470ada05d40908067030a028470c91a10a2e0944023839f04fe49cc9768ced1c3e3adc6d1824f01910616035806d030a01c41614251868e15b40ba81210142011c9398ced04a20b7416d83f1234509460ba81211c320e2c033825105ae1c72128c175068e15b409080a1008e49cc676838b23420dcc85382511c32019c181902106ea1a9470d4375856203246d143738ada011c9398ced0b6212541618cfd07e20b6c3548e1a82eb0d1c1b9856d00360e2c94a8175035e083c71842018042019c100437380ce0e2c090802104031bc477b831f05ee08021b8c12100c60e121a3c38b068d04ce0998d3686d745a41a8c6ab05b90d1e00d808b00ce34d409080a8868b0d1c17b82ed16ed0d0e6e6851f1b5d0cf615b8d36867339dc15f8e5c820b041412243359b720abc6df4329a44e2d3a193c28504fe038a190c6cb0dd904a669e81291b250c7e3728b0c863b188c6ac4319a0ea06d218ac05d069e214a117d0ed160e050a109c213045e3bac2948efa845f147c11743138af63eea184cd351c9e06e46f843039ee633ca180c1ab09e640bc50842ff811a022c172429b81d20a6c68442fb8152022c68442ef833e39a2175ccf923e63882104c2091f450ba62ea86ad0ba50a2e363828a85cf03d465342cf859e39b474082871cc10b8672e82b71ce90b4e7448e67056e3a42167c2cf052a0adc72d42cf9cd60a3472f42cd9b4a369c28f8d888597011c21b82c98b4a48c20a4c58502910b1e1d290fa812b115404a42c588aa10ba052c46501490afe23380a4856f118c052408d811a029215ac55f01490abe23080a4853f117c052429588ba0292149c45b01490a3622c80a4850f115c052427b88d202920d0cfb903410716663848c806b071401a427991b6024a135d2250125098e25e80c4848b106406240ad815a024a11ac3ed059d061e05e818683fb0df41bb8b00808716a474c80431059070e31180e480330064164418986060f1417582c682eb070c23541638ac6029204bc6fd012e1bda08ac5b107f1040e081834305f9040e2d4920117fa0be41a086f101f606ac1ee8189039e0564081811503fa2df459a84a1046a05d45c0816309a64c3211ac3dd0312073c5b482ff06a20dcc3d783211c0904565c187730229040e3728b611706045408187710f2e0c04591408b81160292002c5db000905ce76281731ab508ce14f8d28844701b414a41bd80da33d475281a8836b06bc00d41b3836a06cc0de41e580e6246a0efc38b03bb019c72641c18e66019a0dac1c11a9606d40dc8d20838707740e18726837f07940ef81b5037e34aa10dc497042f238405241f58cb6193c0a841e7a44e024a0efcde91baa06e4691410b8216127c05241bb9f36019a0d9c1b3037606dc69241dd9ae206ec69541c58596169c0314101a48e04020d0d0c9216e0b620cfc441014903de1f88fb9091203dc19f81a0832f065c7de419d880210f20cdc28113a1065e8828c4f1f3d0656609815f0eb105ce0948da280cf05cc1bc8067146505ce2158a04811f023c05240f9893a03e4052416580f644120a9c7230149054624c8673014904e60e280a48267109405241019f2605ea078cdb3085a37ba065c4e7070a34d2052c1510e1e032c4e384cd014a2ecc0808e7e819703c454680a5176604041ec8bc301963242078c0a5176604040a880f115b22f0c28a860516f103c605281331765029605281510b4e4d9c7568bc316aa2b641f2813901e22a3209cc1510b4e4d9c5aa8bc3014a105c11a8b78814b271c0a888d507ce029409c410182a2) (ReplayFast.packedGroup 6 0x2314008800d0036021c21f840904020ab40d6907509e60d6417081871955034e0fe82bb0b2a080443f85f30869025e12480971a820afc74540979cf21ad404b812125d20b44326833f1f06320409180d3049a14c406980170b2a0a7425340d383f23ae204bcc8101a60a8c97482d71f06005c16881fd0a62165425386010be2025a069d2e905ae0b4428c91791f063ec4326825904a22fb40fc8e932026350475e8e131bd60d3c06982530cde189470f422384461242124ce6309223204111c2d109060a1c26c8595057210e4007800d122907be1c188f283b70b0c07241c5838a35bc14a8d7e838b0a7c13d8f1a81b3071411190ed01b2024c0ed81ee81b3071460a80d88447071406c88cb01260b520f0cf1f1aea0a7c78941c581b2024c0238145038a088c85880f8838b0a1c8d440d983c2024c06c8259038a088a117c09304b10786049812f03c1088e049824905a208ba100c287057613f42ca41cf9b720a346df419585a21b4a052c201014a0afc13d8e5e80f30a1c03c8cbf1aae3b7414f81951da901e6143842300f235545f382951aa206567dd849100f60b442a2906280f30a1c13d82af197a01e476982d10a8a0c4a072c25905520c0c06a88d507ce3fac0f383910446006c17c822f01ca0d340cf8df281cb15445c18ae516c22e645d7876d039e0cba06ac25906060aa406a8bbf04b20c0c154822f05dd035673f80d504b2141414380e50ded035600d8259045e15541c980d515363fac2f58b99179e168c72e8e69052606521c9c3f3033e4d247258feb0719088e17c81090446050a1c8c26f04b209441438574870f13742ba4383801e49aa0ccc3ef033210521bfc3fb05050df60ec800f10590c766be8f29055e3c62052c0a504010b2627980fc814b3a040528e60849f093c13d82af1cd50396023900c81bf0c7411c849109b20b4414380df0b2a0ae421c80e5001a0b2211cc087086a232c21b85ef047203e21bdc0a902690de616882870a1d08566db8dbd056e36fa032c065024e08521bbc2b109150dd6311800485930a1c16480df06e7003c33341c58e1607121b8cbab135d07860f08e7481b3040c12c401d81b20072062c0c500390d967ca801c81ab035400e40d781ae0072081c103003901d603a801c838b071400e42e985d20072194c32900390b26164801c85970b2c00e40438086007214cc299003905260a4801c86ab3abc00e4115822a007201bc03700390d2e240801c868f490c00e4005800a00721a1ce1b00390cf6227801c8673101c00e415782ae0072114c22900390c8e191801c845708ac00e41938326007218ac43100390c2623c801c860f0e8c00e43038ba2007217fd31f00390bde97f801c85eb4bbc00e42f38a6e0072178c7a300390bae5f4801c85cb476400e42e19d3a007216bd1f700390b56825801c840f081c00e42d3a0760072168c5b100390b0e2e3801c8577171400e42ad8ad20072154c56f00390a9e2b6801c850f169400e42798e1e0072137c5b30039099e389801c84b3176400e42518bae0072126c5d5003909262e9801c846b173c00e42138b9600720fec5c9003907e62d4801c83e3169c00e41ef812639d20f0ce69050e39720edce69052a39da086c451021a050a0e9d0b721920b720e8c64d1f620cfc16e41bd98121f340a7419ba69e007207fc63d01fd0626916801c82ff00840d586f1042505d6913801c82e30a041548e0e8273126c09c416b85b6043416c403f81e200fa0b3d0c902a1056697381428277290463186be825f193415340db8d7e0fec86c8ff480af215c00690b0808f011c06d401d8766015c09081d3060e0e3400e800b1c9903ee0f681ef0796411201fc03f1a5903c60408309036e1082070c35d1975037e6778cf104f62fba062c70f0189036e026814481b30ad40b189d10b6247dc9a28984819b024c00580a880471bc401140cb939a12144da40c58b4e04ba049c4cd012503060478d2f1a7e099c699403f807e357204cc07702a101e676684911da501b62ac89ce8047066c000401d804602a417f8d34802b0054062801502ae05ac0b8801d01820b5420d81bd0195007600a815702d614ac1e391d9003603ec03680cd0132007430b80d900f243bc077925701b638d469981b701e1036e0ba83d51a6a38a46f8825913361d541a7817f1ca901e600e806d01f6083c03c80db02ea0f546da8e290576266412c8d3481b703ec0338e34819b00542958158802b006c07d8015019a036a00ac015003603ec06dc38d03a238d200acf7d002a02b401189a5018603ec132826f01b6038416140db84de0994124838502ce2fe470e40cf85060002065c4cd028500567be801b0196037c06780db0312005206dc0df2082036c06780fb0b52092409d83851a6a0bac0fe81f08197006c07d802300da076c1e58567019628dc0f841db804603ec302899c827707e409d820721de22a40f741d181f618f2036c1d100da23ac70c8e9883a316cc877820500d60e6c7ae401581f600520acc0fb0715053e01882650129044e0898e5c825704ac784414b8c8a1b0c18a4135826a3c0c6b1829f1df904d609a80a505263c3a09acd69050e35c2089cd3b052639a2081c1350b9e0b3a06bc4cd148a16a406a8bbf0e2a21ac1e0840d15ca0f9c0818bae81ab0fcc52285a917fa02b492f826b03a2)) (q (ReplayFast.packedGroup 6 0x24c02a805103fa0aec0018037019a032c00591d702a61aac358818d23ce16547df82dd22c643cc04bd1a704120dc203cc051001601842ba84df09c6032c028800b019a01842ba8533010a000c00d80bf07160e3413a807900510216270838680f3032c142859105420f241c64065812601540288235000600dc06680cb0016407c0ad81530d561ac4155405580a207f415d8003019a006c04981d5040a07b40ab8017003e02e42ca844d0a6a06a2028c0cb019a00dc02880550126063403281171ffa340405d83ed05b60d6c0da406580a2032c066803700aa063400582dd02b60c6409c405580161aac34f83330271014606680fc807f3e8c16f928b073e039c0f54003819a000c07e80030126468c0068037019a032c00d81af22de002c0ad80648007024c8d1800d001e032c15d81fd00a200fc82a853507da02140018594807f014415d803f0126468c01b80cd0196006c00580bf07160fb400d83a1001a056c1488553071a08fc8d784df02ae03a4112822700a90146005829a807f024c8d1800f019a032c005803f053607f415d801b0a66150405f83a10b2a129c7ee86010bf219ec37783ed06ba0b8a01fc093234600dc06680cb0036002c01f8051036641541b0854700cb0d4409c40518126468c0068037019a032c028835f20a9014600582f50b1e150c26f81390d561ac403282dd01c21b5201fc0cd059100de02881d5019a032c005809305860fdc21c81750be2030401b8501007e0b440ca80971fb60b9201fc05100160fdc04980cd019605d406080370a020b0c21c85f1004200fc1728079012f0e6c04981f9027a0754174859504860b7a03cc0cd00a2024c010803f0016006c15a80c1058642c48068439012e17bc0ba83f70fa2162c03c8297025226ba01fc00b00360ad42488093019605d40608037058642c40fc813d03aa28f40f48ff1205e00fc9928353038900de1618037110e016407e40c180160fdc04982bb231213f415c4051819a002c060867f201a3f24003800f00a249ac10040c18126002c3e880cd0196006c07980f5086e10e414380610be204541688037018207640bb8f3f01d203245d582fb132d04560108491056a093c74040f5819a002c028823503fa018420740518126468c028800d0022032c00d800b01fa06bc27981a722de0d7c308835504460452079c00b0d6a021c0e190b1055e0b5c16440cb81ea03cc0968aa1019504b60cf83c104ce10341f380ab01e6002c00d80cb012602a41c48bfb127a2b7c0998ae281eb024c07a80cb003603cc005808b02621d1c3f58adf0a1a2afa079c19f0196006c005808b01e6466409640cb8126265404980ca833f067c04980f4833f024c08d801b0016067c0e7808b1846345411184b721da01c4853800f042a245417941cf833e024c08d800b1846088c6db81cf1b023ae42618fc1063a0afc6df41cf8016308c1118db7012627347d884ad1b821a9c29181750b75067e18d81cf0126046c0058db90526067c4e842939b720a4c68a8335053e021c1568dbc8527232c1568378839f073c049811b001636046dc8db709860a4c68a41cf8126046c0e7831b819a0c6a0e7c9cd001636dc25681cf0d62370218ecbdb0016088c7dd8fbd1f82345c2fc8d1b13f20adc1798d188637002c00d808b0126046c07a8d1481bf042c06f80f8856315d406c42638562098a18bc6a30d52192417582488627024c1a342cd81260392131ccc904c5048e09182c1988e0aa47ad422981d62e947ea4123809a050c05a8073041e06040758443240d03760308093028a15d4049822909e601ec06e8181003e048a0c3c00b030d09de25f8dca824b0d342f4406d824a469403682c0830b002c1a14125a3be09dc23982cd024a061213bd1df08e609da160c2b105810c26158914517f10aae84680e904fe141c155862a850309bc18441c58de20a040e2831c84a3024c4d2412783e20942032c1270106019209ac135082603e217ac2d10a961c6c2a642c1858226ba064c0c912190bbe10f8fc519d50bb637886510dda1b2c1b142eb820a0d92170c1f906450b5631b866120060172163cdff15c509ce73482731ced081638b80e7110d06661f7819904090b0e0268051110d04ce04581328547468c21b429b80c215d2146c1f1068d0a269b380e883f72694046c3811389018614482a9011a0abc154828901520ab40308001058e2fb40a9406185520a240548061046a34ea030c28d05520ab414480a9050e018469989d126ce40b4275406185520ab414480a9051a0184924838907ce103418b83c1053501861de912100460c7c0308d3305da07ea146c2a9051202a415782ad051a054c12e82351a8e43ac3808d42851b0aa414480a9055a008497482a2811b0a34046897885730a1c0ea90a10e2e16540268fda811b023450242af8a0a0bd4154828901520ab4010801b051a1244151c19f1a710a767918f13055e35d2146c08f01162692129c093028605040388892808b094c02283768513024c13c80e484c7098c5ae425381260c6a0edc09303b508c60498d3a821f024c0a1817b243e4984118810f0451053e0498e3a806300c49838779029d09261758093071a061e07f8e4c8247079c07540979cf2025c6a081231cde0abc7454123812e0a246a08097024639bc14f8e8282471ec431180931902) (ReplayFast.packedGroup 6 0x17604982a50275011e028800f0102024c0a8805d012609bc18a8143028a011c083819901d644dc1c5405d8102024c0a28df500ab00241548c4704920a9c04980dd0245014600d800f012637d40408093028605141078336801f024c007801b036e3932007c00f029d01268dd9076801f0204049800f04ca387c8e1800900a20aa41538093001e099470f8081003606c402440518126003c1328e1f0306020402a400f83060204049800f00564b8c017805100ab03e48bf81bf003501460408009054e0aa4024c00901263774196810e801f006c04981b91cea02040498145036201140498ddd0186002415482a700be048404a87311f863e44049804900a209240bd817d0cfe311c364800f028e31dc72e8e1f0a4a18740de820b058a167c2bf84a323010146004809306220cc41968e1f0422087c30e861b1e42121c7834045812639a2004c0510126017403280090d520e9c028806500121abc02a80930089019602e80550126044a02ec093025e014606c805d0012084c14d805500a2040c12980710a6232bc1b980a680bb024c12e805581b2024c03081c880a3036416881db056100ee77482771de900260f8800706260152003c051045e024c15384930d7a1afc33f8a41000e002405588d50786092c1f3808e801301e4056822f0926024c35f868f03ce0a9c0288a411c3e19fc003801b010a0aa404f809d0aaa017403280090622060412282eb01d61b5c31980b7083a430c04383d100762a9c8e68b22801301e4056822f0926024c35f868f00121af400d82a9054e0174032838d048e2f8c03a811105160a0c0928e0e80f30144049822f09261afc520874e80a3027c049801b029e022c04b8099006e0504077822f0926024c35e8503013a060411782a9054e155402e80650102024c05183f500a201e45e981e705d64e1c134822114e901460288a54814708bc2aa805d00ca0204051807915ad028e11782a70926024c58881e701b5026604b838b00ba01940498e4c812f022c042814f003608bc153809305f23d048e2814124ae0fac37880010356024c141812504b63802047c6f11fea033a045c08b082202aa045c38d030d021e30982ee810b08bc24980931ced00ce02e80a9006501760498e7e8067000c04280330cba0a7402e8d751bfa0afc7848bed1e4e021c0e58f24810f0afc7848087232a387c13685750a323ec40a58ec0810f0c0c225405d8066197414e80851bfa196c32b8d75057e3c247608f2700ba0984792860f05a901762f78b2c806735d40428f2300661ec43a2801a8067006c042812b17da3c9c97483031f623b047c18f09006637f404781b70e8a017477c840b0f0a45fc1888fc308ee387a042c0030083078410c80411e3e3c8c13d8d7480d7012496f80e280af01ac04c4041810e0c0c02b4011802201040214079838e4a6a032c70b01260394385807901260dbc05582b100ca1af4056817500ce03fc182807505d60f24328865506160c041b440798e16024c14640658cd60bac07f4055859a0ac2028c1cd07e6000c4f98ae500a21c2c06a8ae318da134c3b4881515bd01461ec89f304d62a9c0308381058d00de1378198803b0b741f682db07520a147b4865e803308cc6af400f81ae0bf2005c1c303d5000e005801b0006022c04782508007000c00a800f0502000a007c00304de075c00581fd001e165400e801904060184271401983fa000c13781d7001e165400c800b003a0214001826f0036024c05480610aea138c941932d071632ac0bc80be803b137c26d8574801f07f411a800300160144103800f0d4e1bf2007c0930016000c11a8051003a09bc10191d70d6e07bc935800f002e028c0a9401d8006081c0fe82350d621bf200cc0030016024c13382f10032007401b8051817a090c12f926b0be217e433786b6803b27341f58267238a064c074826f03ae006c1268149050e0d2c04880a91a4a341c0b184750039006600183eb04ce10341cf826f1f0e024c17882f70156002c00c86ab22f241d492e8119056632ac05e90b1042e00de00182f703ae002c0fe853b0535006600183eb04ce10341cf91c50126064c17882f7001600648eb80370152054a01bc00304ce0bc417b81d70016034c0f7825f0d6d0066074826f03ae006c12681490b060a1c1a580370032031c0b181291aa900de15982cb01ee0b3a00ccd131a220a5415b8d0d0446342a001c0cb205a000c00c8037019a002c10b4019800600dc06680cb001602940058fb106d5000e0308019012601440fe82bb000600dc06680cb001615d412a872102f2468c027805502a61aac358809680ab002c0fe82351f623e5c08040198126014400c8003006e0334065800b0b263efc030825500aa054c48a800f25bd015604986ab0d620b74476809680a3018400c800b0aea014411a8037019a491c358815280a307540fe82bb00163eec17985f9122a27e41be4019802e08d4049936b046a000c8098feb0031000e01b80cd0196006c0058051057607f403c80550742165400180171fba129c2f885f900ca19bc0a940659f6201dc16e400380a20aec03c800b03fa033400d80550742165405f80cb01263efc0018fb117da40247b8838a8007024c02882bb00f2002c0fe80cd003601541d085951f7e019400180370196054c35586b105ba44d404b405580f2))) (q (q (ReplayFast.packedGroup 6 0xe2c1f6800700fa111c09e816a800f0e2c1c683c70046002400a81f906460fb400f8006801300241c683c700460b84008802103f2003c0578168803f00040fc823b09e606a4817835b05b2007c0f9827f01cd00260118009000608841708011001e00cc1e780010022008400a817503f200bc1b3830d018900ce004802305c2000c110880717c500be0d4902f1f5900860008021002a000c1c5806703561bc40ae8e0a8023008c1f68036801f002400182590002008c1708037047a003c0048003044207e40ea8061002210ec176838d027a0f1c2894011801200340088003046e1a8c923401180060672007c001004600240018221001a0b84010801b002a260c01d800f0716019c378817118c200bc0b9827f0de5003e00081f9047a04f416d400980020b84010801b002a008c00180110072009410d80f907da1abc354803b00661c7c004823d00fe45648c5800e806700048d1804d086601b2004c001004600541708039004a0fb4001801101f21aa401d86af0436006c38f803d007e06cc7fe8009006500f600d8023016205b414281751026003a01dc001047613cc0c6902f007d00e6000801105c200540fc8061007600e4279884302ea016201dc001004607e409e81d5071a0f1c15040398002008c01b81f9027a075401c80ff078e090201cc01b002a004e00080211be234d40c5801301122a9a01bc0010042006c00a838b00ce06ac1a68df0802300041708021003600540fc81d50046417402d803700c204f4021801101f641140f481c100d20d341508df0806f000400a8f7305c2008c01283ed006e1aa416f8983073e3d7201bc001002a0b840128f7303f2008c001849500de028400b806302be2c5a012c001004900ce61c838c8063008c1b7903100cd00be001838b00ce00ea015c29b00460e2c1c681a5069209d200cc0010042006420e4029800203a400d806100060e3431e817b203a26bc4e6898901223612013c001209900961c5806702fd008e001802304de00943858126804b008c883802304de000c19c8023002a0094545802500c22ef401383bb0651009e51981610b4203b40f1402580c2009401483b5004e281457f8b2108520ffa013c029076a00940138a1f0afa0ffa013c3b500c21554044802707024e1c3de88c3170100a60008023004a0d14014802100020a9c054801514ce3dd44f3402980c215540118025002a09bc53389e715320224013838110061f04541845307de337a012c001004600540128029005a00bc03082a7005600840c1818f0062262400083d91bfe273a018c00104de09c2017c281004500b600081fa8057000403085550046009400a89a5005600044e289891b5a273a015c001011900a60118279000202a4001804100660a6c0d1838b00ce3be2012c00112f1008e000811b0006009413380ab005207c446a83e70712008c4bf828918ad00a6012800305a208aa012c025000205d44ce402580020b9a00cc0010716019c37881ab003202240b8401380022652007c00100c2000c61c838d007a18f46648173135d00260268324800f0fb47cf8fa103420ea432f4001800e002404983070002024c04081431db6003a000c0130056024c0408145028602d401280ad0012000407c810b18e201dc6238629000a00a408f801b05f205bc7d0802d070a03c2000c0130056024c0408145028602d401280ad00120a9c160805702a2047c7d0800107da0db41d481f68003024c0408143028a0094160805700120a9c0a88fa10002004c1bf402d87da190a009c093010205140128009002600b415382c102cd00b60498145001203e40858c71219218a40024013804a024c00486af00260962015c081004a02b4004802b054e06ac016835b21920142016c081004a024c0a2802b058200241538143016a02b4068820f005a043418b8150805b02b40d583ed09e60b6c7bd839f031208a2015c09300120c1c049833d04b2050c0a28073041e002493f8c470dea0a62012c26b004a0024049800f08fa34ea012c00901020094237800e804b024c0a1802500120a9c0a88057032d0096004801388f6003e00780078462002413c8006801f0114049808100a200ac0098143028a003c012815100aa0b040eb81ff0492048c1528bea804b024c040814300e6051400482a720ea0094025913d21a60644152840522c100960498081028a050c715820d00e6030c077805f00120484971838f012a0124398872f0682209c0d68c07028e15fc252827d01661fc426286970071003e007805c8027003c0498df50126014404080f9043600ac022801b0026099c1c540138126004c040834106b20d7c012803125c600b4017917f1a1e312c0389084804b0d6404980130c460e3c842805322fe00945f580370b220554038832b03ca04fa01bc299087900ae049802b04b100c6049812100923aec39f8ebe8057014400780450102024c0238145006202040498145028601740ff8e2b00ca0d0401b802b00960e3c0244065857a0e2a023c04700a2003c03280748093017c0048121009101d61c680090cd60baa038c2a518c5019600482a70102024c6fa809302860be4084405d812637d2018c0470102024c01882f902b100c60078051008e41d40498e0318be0204004848703ea011402f8121071a0e2c1ab805d1c3e099401881051c25) (ReplayFast.packedGroup 4 0xe843b3822d20660bac00bc0030d5e0dda002c001000e0044005866d0046000c12c86a9002e0e547b991a31ffa086c002832710260fb401240178022000c12c86a9072a000400182590d5e008c7b991a3043638c418488690002095c4d7401580021abc00380e9199226bc357800302e63054131401184de0b4c005400f86de06ec07f400d800e05d417580288017000400580a90006037c000800b0006096419e80a900461aa40e8821b0136192c327819b001a09bc17f8238801b0004011801d0049002e00080a90046000c14d800d001e002c08982732346026c34f8082801f0a6c001928303bd003614d82d1004614fc9968001053614fc5f68fb100c202a40118003001e005c006807700560a440ee400f80023e0c0ad82a304b9002e001827306ea044a003c3cf02ea00040fc92d90002001c0548003001e037c7c1837b026a002a007c001000e02a400a80230006018414d870705ca406c0078fb120123e0c5f6853f043a3dc4018838b051d003e000800700c21c1c054800302250026000802307da4324004823b02ca087408e4009a192008c1f6843b2062195c190400783f2001c1918036800f008c0fc8009001e001c19190c91f424414187400f800e0024011807b089201f422381d3006e0fb4176843a800f000400481f90046)) (q (ReplayFast.packedGroup 3 0x8c8098517003200240a88be520221d9c7fe801300d6477c0164011874246c419d400d8002008c1f6914b0ff23e6c98a86c7026d00160088023002e0fc43548005003a42947bd800b00ce0e2c0068edb08fe11ec0a6801b035e013c00a4017800200443578005001a01dc00584710cda008c8d1901b061208b400b401d800a00349418eda802300140068edb030a002a006c0010016001423f847108f6001c011800304b21aa435782dd252a273403e880f25a23e8c0744005801619ac0018005004e00441ca86a900190046000800b00220014013800700360a9c00c848700c219b4335802323463ff411d8179089a) (q (ReplayFast.packedGroup 2 0xc11082ea8003002c000826f05a5000600581870002002c13c80030686008c00281ab047600241ca869d0d3e00d2002c2790006002c1a18005001a0772002c007001609e4001801b0686001401180190e320fb4004914b0ff2003c0a88659100e0042003c001000e002c13c800304b2006c0308343000a) (ReplayFast.packedGroup 0 0x240b401140018046002c000838d04f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29866 : (runProg 6 (evenMask 217) (s29866,get4 s29866 0) p29866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h76 h80 h84 h88 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z4946 u76 76) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z6042 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2515 113),(R Z7324 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,(R Z4064 u76 76),Z141,Z141⟩,⟨(R u93 Z1076 93),Z5133,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,(R (R Z6330 u16 16) u80 80),Z1855,Z1855⟩,⟨Z2744,(R (R Z7468 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4360 u60 60) u124 124),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1260 29),(R Z5340 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2171,Z6666,Z2171,Z2171⟩,⟨(R u63 Z3216 63),Z7735,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨(R Z511 u76 76),Z4754,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1430,(R (R Z5569 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z4979 u76 76),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6109 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4132,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1120,(R Z5194 u84 84),Z1120,Z1120⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6402 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7501 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z353,(R (R Z4458 u60 60) u124 124),Z353,Z353⟩,⟨Z1333,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨Z2199,Z6753,Z2199,Z2199⟩,⟨Z3325,(R Z7805 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z556,(R Z4793 u84 84),Z556,Z556⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z6975 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,(R Z5036 u76 76),Z981,Z981⟩,⟨(R u39 Z1770 39),Z6182,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R (R Z4179 u60 60) u124 124),Z244,Z244⟩,⟨Z1160,Z5236,Z1160,Z1160⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z6474 u88 88),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z2893,(R Z7611 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4542 u60 60) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨Z2225,(R (R Z6788 u16 16) u80 80),Z2225,Z2225⟩,Z3375⟩,⟨⟨Z581,(R Z4850 u102 102),Z581,Z581⟩,⟨(R u93 Z1529 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R Z7077 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,(R (R Z5079 u84 84) u102 102),Z999,Z999⟩,⟨Z1828,Z6270,Z1828,Z1828⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7447 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z290,(R (R (R Z4304 u60 60) u84 84) u124 124),Z290,Z290⟩,⟨(R Z1199 u88 88),Z5293,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6566,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7672 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z472,(R (R Z4699 u60 60) u124 124),Z472,Z472⟩,⟨Z1406,(R (R Z5496 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2255,Z6839,Z2255,Z2255⟩,Z3452⟩,⟨⟨(R Z693 u16 16),(R (R Z4912 u76 76) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z776,(R Z4953 u76 76),Z776,Z776⟩,⟨(R Z1654 u88 88),Z6058,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z7344,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z158,(R Z4074 u76 76),Z158,Z158⟩,⟨Z1091,Z5143,Z1091,Z1091⟩,⟨Z1859,(R (R Z6346 u16 16) u80 80),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R (R Z7473 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z329,Z4380,Z329,Z329⟩,⟨(R u93 Z1287 93),(R Z5357 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,(R (R Z6716 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7747 u40 40),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z518,(R (R Z4765 u60 60) u124 124),Z518,Z518⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5595 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6924 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R Z4996 u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1730,(R Z6122 u88 88),Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4140,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1139,Z5209,Z1139,Z1139⟩,⟨Z1930,(R Z6418 u40 40),Z1930,Z1930⟩,⟨(R u120 Z2871 120),Z7516,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z365,Z4472,Z365,Z365⟩,⟨Z1343,Z5419,Z1343,Z1343⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨Z3335,Z7821,Z3335,Z3335⟩⟩,⟨⟨(R Z560 u76 76),Z4802,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z7011 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z5058,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,Z6198,Z1801,Z1801⟩,⟨(R u113 Z2602 113),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z4210,Z262,Z262⟩,⟨Z1170,Z5251,Z1170,Z1170⟩,⟨Z2074,(R Z6502 u40 40),Z2074,Z2074⟩,⟨(R u113 Z2928 113),(R Z7637 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4579 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2236,Z6795,Z2236,Z2236⟩,Z3393⟩,⟨⟨(R Z591 u16 16),(R Z4869 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5780 u60 60) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2472,(R Z7113 u88 88),Z2472,Z2472⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,Z5088,Z1003,Z1003⟩,⟨Z1838,(R (R Z6298 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z297 u102 102),Z4316,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1204,(R Z5313 u84 84),Z1204,Z1204⟩,⟨Z2140,Z6586,Z2140,Z2140⟩,⟨Z3041,(R Z7697 u40 40),Z3041,Z3041⟩⟩,⟨⟨Z483,(R (R Z4735 u76 76) u84 84),Z483,Z483⟩,⟨Z1410,(R (R Z5518 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2269,(R Z6848 u40 40),Z2269,Z2269⟩,Z3458⟩,⟨⟨Z714,(R Z4922 u76 76),Z714,Z714⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),(R Z7265 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4961 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6074,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z7370 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z162,(R (R Z4087 u76 76) u102 102),Z162,Z162⟩,⟨Z1106,(R Z5159 u102 102),Z1106,Z1106⟩,⟨Z1863,Z6362,Z1863,Z1863⟩,⟨(R u120 Z2773 120),(R (R Z7478 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,(R (R Z4409 u60 60) u124 124),Z340,Z340⟩,⟨Z1307,(R Z5367 u84 84),Z1307,Z1307⟩,⟨Z2185,Z6724,Z2185,Z2185⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7770 u40 40),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z525,Z4773,Z525,Z525⟩,⟨(R u29 Z1470 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z5007 u76 76),Z934,Z934⟩,⟨Z1737,(R Z6138 u40 40),Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4148,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1144 u88 88),Z5216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),Z6434,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2878 120),(R (R Z7570 u40 40) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4504 u60 60) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1349,Z5425,Z1349,Z1349⟩,⟨Z2217,(R (R Z6780 u16 16) u80 80),Z2217,Z2217⟩,Z3352⟩,⟨⟨Z567,Z4815,Z567,Z567⟩,⟨(R u29 Z1501 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,Z5067,Z991,Z991⟩,⟨Z1815,Z6218,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,(R (R Z4244 u60 60) u124 124),Z268,Z268⟩,⟨Z1191,Z5261,Z1191,Z1191⟩,⟨Z2083,(R Z6537 u40 40),Z2083,Z2083⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7652 u40 40) u88 88),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4596 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5464 u102 102),Z1383,Z1383⟩,⟨Z2240,(R Z6820 u88 88),Z2240,Z2240⟩,Z3410⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4891 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1553,Z1553⟩,⟨Z2482,(R (R Z7173 u16 16) u80 80),Z2482,Z2482⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,Z5104,Z1007,Z1007⟩,⟨Z1847,(R (R Z6310 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z4332,Z308,Z308⟩,⟨Z1212,(R Z5321 u84 84),Z1212,Z1212⟩,⟨Z2151,(R Z6606 u40 40),Z2151,Z2151⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7706 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z502,(R Z4739 u76 76),Z502,Z502⟩,⟨Z1414,Z5535,Z1414,Z1414⟩,⟨(R Z2290 u76 76),(R Z6856 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3464⟩,⟨⟨(R Z721 u80 80),(R Z4931 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z6002,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R Z4968 u76 76),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6090,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z166,(R (R (R Z4111 u60 60) u76 76) u124 124),Z166,Z166⟩,⟨Z1114,(R (R Z5175 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1867,Z6382,Z1867,Z1867⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7489 u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4426,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1322,(R Z5376 u84 84),Z1322,Z1322⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨Z3318,Z7780,Z3318,Z3318⟩⟩,⟨⟨Z550,(R Z4785 u84 84),Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5640 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R (R Z5022 u76 76) u102 102),Z959,Z959⟩,⟨(R Z1761 u102 102),Z6154,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨(R Z1950 u40 40),(R Z6458 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7582,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z386,Z4527,Z386,Z386⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2221,(R (R Z6784 u16 16) u80 80),Z2221,Z2221⟩,Z3359⟩,⟨⟨Z574,(R (R Z4835 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1506 29),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z7073 u16 16) u80 80),Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R Z5074 u84 84),Z995,Z995⟩,⟨Z1821,(R Z6246 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,(R Z4260 u84 84),Z281,Z281⟩,⟨(R Z1195 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2989 126),(R (R Z7660 u40 40) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z459,(R (R Z4664 u60 60) u124 124),Z459,Z459⟩,⟨Z1392,(R Z5475 u102 102),Z1392,Z1392⟩,⟨Z2246,(R Z6828 u88 88),Z2246,Z2246⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4906 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5954,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2486 u80 80),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4039 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5112 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1851,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4344,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1224 u56 56),(R Z5330 u84 84),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7711 u40 40),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4748 u60 60) u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1421,(R (R Z5548 u60 60) u124 124),Z1421,Z1421⟩,⟨(R (R Z2294 u76 76) u124 124),Z6864,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3489⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4939 u76 76) u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1627 u16 16),Z6022,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),(R (R Z4947 u76 76) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1632 u16 16),Z6046,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2516 113),(R (R Z7335 u40 40) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z146,(R Z4065 u76 76),Z146,Z146⟩,⟨(R u93 Z1077 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R (R Z6334 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2753,(R (R Z7469 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u39 Z320 39),Z4369,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1261 29),(R Z5345 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2175,Z6674,Z2175,Z2175⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R Z7741 u40 40),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z512,Z4755,Z512,Z512⟩,⟨Z1440,(R (R Z5574 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z4985 u76 76),Z926,Z926⟩,⟨Z1712,(R (R Z6110 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4133,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R Z5197 u84 84),Z1121,Z1121⟩,⟨(R u45 Z1880 45),Z6406,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2867 120),(R Z7505 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z354,(R (R Z4459 u60 60) u124 124),Z354,Z354⟩,⟨Z1335,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1335,Z1335⟩,⟨Z2203,(R Z6756 u40 40),Z2203,Z2203⟩,⟨Z3327,(R Z7807 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z557,(R Z4794 u84 84),Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z6984 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R (R Z5039 u60 60) u76 76) u124 124),Z982,Z982⟩,⟨Z1789,(R Z6186 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R (R Z4180 u60 60) u124 124),Z247,Z247⟩,⟨Z1165,Z5242,Z1165,Z1165⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6478 u88 88),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u49 Z2895 49),Z7622,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4543 u60 60) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1362,Z5449,Z1362,Z1362⟩,⟨Z2229,(R (R Z6789 u16 16) u80 80),Z2229,Z2229⟩,Z3378⟩,⟨⟨Z585,Z4854,Z585,Z585⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R Z7078 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1000,(R Z5081 u84 84),Z1000,Z1000⟩,⟨Z1832,Z6278,Z1832,Z1832⟩,⟨(R Z2651 u56 56),(R (R Z7448 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z294,Z4313,Z294,Z294⟩,⟨Z1200,(R (R Z5295 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2133,(R Z6570 u40 40),Z2133,Z2133⟩,⟨(R u63 Z3017 63),(R Z7677 u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z475,(R (R Z4700 u60 60) u124 124),Z475,Z475⟩,⟨Z1407,(R (R Z5500 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2257,(R Z6840 u40 40),Z2257,Z2257⟩,Z3454⟩,⟨⟨(R Z694 u16 16),(R Z4915 u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5974,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2496 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4955 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z6062,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z7345 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z159,(R Z4077 u76 76),Z159,Z159⟩,⟨Z1095,(R (R Z5145 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1860,Z6350,Z1860,Z1860⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7474 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z331,(R Z4385 u102 102),Z331,Z331⟩,⟨(R u93 Z1292 93),(R Z5358 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z6721,Z2182,Z2182⟩,⟨Z3264,Z7748,Z3264,Z3264⟩⟩,⟨⟨Z519,(R Z4768 u84 84),Z519,Z519⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5603,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R Z931 u84 84),(R (R (R Z4999 u60 60) u76 76) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1734,Z6126,Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4143,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1140,Z5210,Z1140,Z1140⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u120 Z2872 120),Z7547,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4501 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨(R Z2210 u47 47),(R Z6771 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3337⟩,⟨⟨(R Z561 u76 76),(R Z4804 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5688,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7017,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z5059,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),(R Z6202 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z4212,Z263,Z263⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨(R u120 Z2075 120),Z6518,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2934 113),(R Z7642 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z429,(R (R Z4580 u60 60) u124 124),Z429,Z429⟩,⟨Z1374,Z5458,Z1374,Z1374⟩,⟨Z2237,Z6807,Z2237,Z2237⟩,Z3395⟩,⟨⟨Z618,(R Z4871 u102 102),Z618,Z618⟩,⟨(R u93 Z1534 93),(R Z5797 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,(R Z7120 u40 40),Z2473,Z2473⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R Z5093 u102 102),Z1004,Z1004⟩,⟨(R Z1840 u40 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2660 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4318,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,(R Z5316 u84 84),Z1206,Z1206⟩,⟨Z2144,Z6590,Z2144,Z2144⟩,⟨Z3045,Z7698,Z3045,Z3045⟩⟩,⟨⟨Z491,(R Z4736 u76 76),Z491,Z491⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨Z2270,Z6849,Z2270,Z2270⟩,Z3460⟩,⟨⟨(R Z718 u80 80),(R Z4923 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5990,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2503 49),(R Z7267 u40 40),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7372 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z163,(R (R Z4088 u76 76) u102 102),Z163,Z163⟩,⟨Z1107,(R Z5160 u102 102),Z1107,Z1107⟩,⟨Z1864,Z6366,Z1864,Z1864⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7481 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z343,(R (R Z4410 u60 60) u124 124),Z343,Z343⟩,⟨Z1309,(R Z5368 u84 84),Z1309,Z1309⟩,⟨Z2186,Z6725,Z2186,Z2186⟩,⟨(R u126 Z3306 126),(R Z7775 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z528,(R Z4775 u102 102),Z528,Z528⟩,⟨(R u29 Z1471 29),(R Z5620 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R (R Z5009 u60 60) u76 76) u124 124),Z936,Z936⟩,⟨Z1753,Z6142,Z1753,Z1753⟩,⟨Z2575,(R (R Z7421 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z218,Z4152,Z218,Z218⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1947 u40 40),Z6438,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 Z2880 120),(R Z7572 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4518 u102 102),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1350,Z5426,Z1350,Z1350⟩,⟨Z2218,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2218,Z2218⟩,Z3353⟩,⟨⟨Z568,Z4821,Z568,Z568⟩,⟨(R u29 Z1502 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z5068,Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R Z6234 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,(R Z4254 u84 84),Z270,Z270⟩,⟨Z1192,Z5262,Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z6538 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R Z7653 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨Z2241,(R (R Z6821 u40 40) u88 88),Z2241,Z2241⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4895 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2483 u80 80),Z7177,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z5106 u102 102),Z1008,Z1008⟩,⟨Z1848,(R (R Z6313 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4333 u102 102),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1213,(R Z5322 u84 84),Z1213,Z1213⟩,⟨Z2156,(R Z6610 u40 40),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7707 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z503,(R Z4740 u76 76),Z503,Z503⟩,⟨Z1416,Z5536,Z1416,Z1416⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6857 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3465⟩,⟨⟨Z722,(R (R (R Z4934 u60 60) u76 76) u124 124),Z722,Z722⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,(R (R Z4970 u76 76) u102 102),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6094,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z167,(R (R (R Z4112 u60 60) u76 76) u124 124),Z167,Z167⟩,⟨Z1116,(R (R Z5180 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1868,Z6386,Z1868,Z1868⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7490,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z350 u103 103),Z4428,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1327,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1327,Z1327⟩,⟨Z2191,Z6742,Z2191,Z2191⟩,⟨Z3319,Z7785,Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4787 u84 84),Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6951 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z5023 u76 76) u102 102),Z960,Z960⟩,⟨Z1762,Z6170,Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R Z5226 u102 102),Z1154,Z1154⟩,⟨(R u39 Z1989 39),(R (R Z6462 u40 40) u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7605 u40 40),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z392,Z4532,Z392,Z392⟩,⟨Z1357,Z5437,Z1357,Z1357⟩,⟨Z2222,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2222,Z2222⟩,Z3366⟩,⟨⟨Z575,Z4838,Z575,Z575⟩,⟨(R u29 Z1508 29),Z5733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2456 u40 40) u47 47),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z996,(R Z5075 u84 84),Z996,Z996⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z284,(R Z4265 u84 84),Z284,Z284⟩,⟨(R Z1196 u88 88),(R Z5278 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6550,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2990 126),(R (R Z7662 u40 40) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z460,(R (R Z4683 u60 60) u124 124),Z460,Z460⟩,⟨Z1394,(R Z5476 u102 102),Z1394,Z1394⟩,⟨Z2247,(R Z6831 u40 40),Z2247,Z2247⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4907 u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5958,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2487 u80 80),(R (R Z7191 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4040 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5122,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R (R Z6321 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4350,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1225 u56 56),(R Z5334 u84 84),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2162,Z6638,Z2162,Z2162⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7716,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z508 u76 76),Z4751,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1424,(R Z5554 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6865,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4942 u76 76) u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1628,Z6030,Z1628,Z1628⟩,⟨(R u113 Z2512 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z773 u80 80),(R (R (R (R Z4949 u60 60) u76 76) u84 84) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,Z6050,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R Z7341 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z147,(R Z4068 u76 76),Z147,Z147⟩,⟨(R u93 Z1082 93),(R Z5139 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R (R Z6341 u16 16) u80 80),Z1857,Z1857⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7470 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z321,Z4374,Z321,Z321⟩,⟨(R u93 Z1281 93),(R Z5347 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,Z6694,Z2176,Z2176⟩,⟨(R u63 (R (R Z3234 u47 47) u61 61) 63),(R Z7742 u40 40),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩⟩,⟨⟨Z513,Z4761,Z513,Z513⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5578 u60 60) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2315 109),Z6906,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R (R (R Z4988 u60 60) u76 76) u124 124),Z927,Z927⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4134,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R Z5198 u84 84),Z1127,Z1127⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6410,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2868 120),(R Z7506 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z356,(R (R Z4460 u60 60) u124 124),Z356,Z356⟩,⟨Z1341,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2204,Z6757,Z2204,Z2204⟩,⟨Z3328,(R Z7816 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z558,(R (R (R Z4796 u60 60) u84 84) u124 124),Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z7001 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u84 84),(R (R (R Z5044 u60 60) u76 76) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z6190,Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,Z4194,Z256,Z256⟩,⟨Z1167,(R (R Z5244 u60 60) u124 124),Z1167,Z1167⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6494,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u49 Z2907 49),(R (R Z7635 u40 40) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4544 u60 60) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1364,(R (R Z5451 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2232,(R (R Z6791 u16 16) u80 80),Z2232,Z2232⟩,Z3382⟩,⟨⟨(R Z588 u16 16),(R (R Z4856 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2466,(R (R Z7080 u16 16) u80 80),Z2466,Z2466⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1001,(R Z5083 u84 84),Z1001,Z1001⟩,⟨Z1833,Z6282,Z1833,Z1833⟩,⟨(R Z2652 u60 60),(R (R Z7451 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),Z4314,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1202,(R (R Z5300 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2136,Z6578,Z2136,Z2136⟩,⟨(R u63 Z3018 63),(R Z7687 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z478,(R Z4733 u76 76),Z478,Z478⟩,⟨Z1408,(R Z5512 u102 102),Z1408,Z1408⟩,⟨Z2260,Z6841,Z2260,Z2260⟩,Z3455⟩,⟨⟨(R Z695 u16 16),(R Z4916 u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5978,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2497 49),(R Z7237 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4957 u76 76) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6066,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z7346,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z160,(R Z4078 u76 76),Z160,Z160⟩,⟨Z1096,(R (R Z5154 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1861,(R Z6354 u88 88),Z1861,Z1861⟩,⟨(R u120 Z2764 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z332,(R Z4387 u102 102),Z332,Z332⟩,⟨(R u93 Z1293 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z6722,Z2183,Z2183⟩,⟨(R u63 Z3274 63),Z7750,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z521,Z4769,Z521,Z521⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5605 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R (R Z5003 u76 76) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z4146,Z194,Z194⟩,⟨(R Z1142 u88 88),Z5211,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨(R u120 Z2874 120),Z7556,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4502 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1347,(R Z5422 u102 102),Z1347,Z1347⟩,⟨(R Z2211 u47 47),Z6772,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3339⟩,⟨⟨(R Z562 u76 76),Z4806,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R Z7041 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,Z5061,Z988,Z988⟩,⟨(R Z1813 u103 103),Z6206,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,(R (R Z4242 u60 60) u124 124),Z265,Z265⟩,⟨Z1186,(R (R Z5255 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u120 Z2076 120),Z6533,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2942 u125 125),(R Z7645 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4594 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,Z5459,Z1377,Z1377⟩,⟨Z2238,(R Z6810 u40 40),Z2238,Z2238⟩,Z3397⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2475,(R Z7137 u40 40),Z2475,Z2475⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5096,Z1005,Z1005⟩,⟨Z1845,(R (R Z6306 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u120 Z2666 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z299 u102 102),Z4320,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1207,(R Z5317 u84 84),Z1207,Z1207⟩,⟨Z2145,Z6594,Z2145,Z2145⟩,⟨(R (R Z3046 u124 124) u127 127),Z7703,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z492,(R Z4737 u76 76),Z492,Z492⟩,⟨Z1412,(R (R Z5529 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2273,Z6850,Z2273,Z2273⟩,Z3462⟩,⟨⟨(R Z719 u80 80),(R Z4924 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z7271 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4966 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7376 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z164,(R Z4095 u76 76),Z164,Z164⟩,⟨Z1108,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1108,Z1108⟩,⟨Z1865,Z6374,Z1865,Z1865⟩,⟨(R u126 Z2778 126),(R (R Z7484 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z347,(R (R Z4412 u60 60) u124 124),Z347,Z347⟩,⟨Z1310,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1310,Z1310⟩,⟨Z2187,(R (R Z6733 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u120 Z3310 120),Z7776,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z531,(R (R Z4781 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1475 29),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6941 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R Z5016 u76 76),Z941,Z941⟩,⟨(R Z1759 u102 102),Z6146,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2576 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4154 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5219 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z6450 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2883 120),(R Z7577 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z380,(R Z4519 u102 102),Z380,Z380⟩,⟨Z1353,(R (R Z5428 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2219,(R (R Z6782 u16 16) u80 80),Z2219,Z2219⟩,Z3355⟩,⟨⟨Z569,(R (R Z4823 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1503 29),(R Z5719 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3593⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z993,(R (R Z5070 u60 60) u124 124),Z993,Z993⟩,⟨Z1818,Z6238,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z275,(R Z4256 u84 84),Z275,Z275⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨(R u45 Z2090 45),Z6541,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2978 126),(R Z7654 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5470 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2242,(R Z6822 u88 88),Z2242,Z2242⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4904 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),(R Z7180 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,Z5109,Z1009,Z1009⟩,⟨Z1849,(R (R Z6314 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4334 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1215,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1215,Z1215⟩,⟨Z2157,(R Z6614 u40 40),Z2157,Z2157⟩,⟨(R u126 Z3195 126),(R Z7708 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z504,(R (R Z4742 u76 76) u102 102),Z504,Z504⟩,⟨Z1418,Z5537,Z1418,Z1418⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6862 u40 40),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3467⟩,⟨⟨Z724,(R (R Z4937 u76 76) u84 84),Z724,Z724⟩,⟨Z1621,Z6014,Z1621,Z1621⟩,⟨(R u113 Z2509 113),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z4973 u76 76),Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,Z4123,Z174,Z174⟩,⟨Z1118,(R (R Z5184 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1869,Z6390,Z1869,Z1869⟩,⟨(R u120 Z2817 120),Z7495,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4435 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1328,(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),Z1328,Z1328⟩,⟨Z2197,Z6748,Z2197,Z2197⟩,⟨Z3320,(R Z7797 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z554,(R Z4788 u84 84),Z554,Z554⟩,⟨(R u93 Z1485 93),(R Z5654 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6952,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5024 u76 76) u102 102),Z979,Z979⟩,⟨(R Z1763 u102 102),(R (R Z6174 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2586 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,Z5230,Z1155,Z1155⟩,⟨(R u39 Z1990 39),(R Z6466 u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7607 u40 40),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4534,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,Z3370⟩,⟨⟨Z579,Z4844,Z579,Z579⟩,⟨(R u93 Z1527 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z7075 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5077 u84 84),Z997,Z997⟩,⟨Z1826,Z6258,Z1826,Z1826⟩,⟨Z2628,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z285,(R Z4296 u84 84),Z285,Z285⟩,⟨(R Z1197 u88 88),(R Z5280 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z6554,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2991 126),(R Z7667 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z465,(R (R Z4684 u60 60) u124 124),Z465,Z465⟩,⟨Z1395,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1395,Z1395⟩,⟨Z2249,Z6832,Z2249,Z2249⟩,Z3439⟩,⟨⟨Z671,(R Z4908 u76 76),Z671,Z671⟩,⟨(R u29 Z1565 29),Z5962,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4051 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1056 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1853,(R (R Z6322 u16 16) u80 80),Z1853,Z1853⟩,⟨(R Z2731 u125 125),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z317,(R (R Z4358 u60 60) u124 124),Z317,Z317⟩,⟨(R Z1226 u56 56),(R Z5335 u84 84),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2164,Z6654,Z2164,Z2164⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7733 u40 40),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4752 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1425,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6867,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3493⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4943 u76 76) u84 84) u102 102),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1629 u16 16),Z6034,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2513 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z774 u80 80),(R Z4952 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6054 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z7342 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z148,(R Z4070 u76 76),Z148,Z148⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R (R Z6342 u16 16) u80 80),Z1858,Z1858⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7472 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z328,Z4378,Z328,Z328⟩,⟨(R u93 Z1286 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,Z6714,Z2177,Z2177⟩,⟨(R u63 (R (R Z3235 u47 47) u61 61) 63),(R Z7745 u40 40),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩⟩,⟨⟨Z517,Z4763,Z517,Z517⟩,⟨(R (R Z1462 u76 76) u124 124),Z5593,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6909 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R (R Z4993 u76 76) u102 102),Z929,Z929⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4139,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1128,Z1128⟩,⟨(R (R Z1920 u102 102) u103 103),Z6414,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2869 120),(R Z7511 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z359,Z4470,Z359,Z359⟩,⟨Z1342,Z5418,Z1342,Z1342⟩,⟨Z2205,(R (R Z6764 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3333,(R Z7817 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u76 76),Z4799,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5675 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7009 u40 40),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u84 84),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z6194,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z4196,Z261,Z261⟩,⟨Z1169,Z5247,Z1169,Z1169⟩,⟨(R u120 Z2073 120),Z6498,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),(R Z7636 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R Z4556 u102 102),Z406,Z406⟩,⟨Z1368,(R Z5455 u102 102),Z1368,Z1368⟩,⟨Z2235,(R (R Z6792 u16 16) u80 80),Z2235,Z2235⟩,Z3392⟩,⟨⟨(R Z590 u16 16),(R (R Z4865 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,(R Z7108 u88 88),Z2467,Z2467⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1002,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1002,Z1002⟩,⟨Z1834,(R (R Z6294 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7452 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z296 u102 102),Z4315,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1203,(R (R Z5304 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2138,Z6582,Z2138,Z2138⟩,⟨(R Z3023 u60 60),(R Z7689 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z481,(R Z4734 u76 76),Z481,Z481⟩,⟨Z1409,Z5516,Z1409,Z1409⟩,⟨(R Z2266 u60 60),Z6842,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3456⟩,⟨⟨Z696,(R (R (R Z4918 u60 60) u76 76) u124 124),Z696,Z696⟩,⟨(R u93 Z1580 93),(R Z5982 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),Z7241,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4960 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6070 u40 40),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z7351,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z161,(R Z4080 u76 76),Z161,Z161⟩,⟨Z1098,(R Z5158 u102 102),Z1098,Z1098⟩,⟨Z1862,Z6358,Z1862,Z1862⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z334,Z4402,Z334,Z334⟩,⟨Z1304,(R Z5366 u84 84),Z1304,Z1304⟩,⟨Z2184,(R Z6723 u40 40),Z2184,Z2184⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7769 u40 40),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨(R u29 Z1468 29),Z5611,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),(R Z5006 u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1736,Z6134,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z5213 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z6430,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2877 120),(R Z7567 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4503 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1348,Z5424,Z1348,Z1348⟩,⟨(R Z2212 u47 47),(R (R Z6779 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3351⟩,⟨⟨(R Z563 u76 76),(R (R Z4810 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5695 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7060 u40 40),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3852,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,Z5062,Z990,Z990⟩,⟨(R Z1814 u103 103),Z6210,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,(R (R Z4243 u60 60) u124 124),Z267,Z267⟩,⟨Z1187,(R Z5259 u102 102),Z1187,Z1187⟩,⟨(R (R Z2078 u102 102) u103 103),Z6534,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2946,(R Z7651 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R Z4595 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R (R Z5461 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2239,(R Z6818 u88 88),Z2239,Z2239⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4886 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2478,(R Z7145 u40 40),Z2478,Z2478⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5099 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1846,(R (R Z6309 u16 16) u80 80),Z1846,Z1846⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7456 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1209,(R (R Z5318 u84 84) u102 102),Z1209,Z1209⟩,⟨Z2150,(R Z6602 u40 40),Z2150,Z2150⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7705 u40 40),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,(R Z4738 u76 76),Z495,Z495⟩,⟨Z1413,(R Z5533 u102 102),Z1413,Z1413⟩,⟨Z2279,Z6854,Z2279,Z2279⟩,Z3463⟩,⟨⟨(R Z720 u80 80),(R (R Z4928 u76 76) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5998 u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R Z4967 u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6086,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z7381,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z165,(R (R (R Z4110 u60 60) u76 76) u124 124),Z165,Z165⟩,⟨Z1111,Z5173,Z1111,Z1111⟩,⟨Z1866,Z6378,Z1866,Z1866⟩,⟨Z2787,(R (R Z7486 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),Z4422,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1321,(R (R Z5373 u84 84) u102 102),Z1321,Z1321⟩,⟨Z2188,Z6738,Z2188,Z2188⟩,⟨Z3317,Z7777,Z3317,Z3317⟩⟩,⟨⟨Z536,(R Z4784 u84 84),Z536,Z536⟩,⟨(R u29 Z1477 29),Z5633,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z6944 u16 16) u80 80),Z2329,Z2329⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z957,(R (R (R Z5018 u60 60) u76 76) u124 124),Z957,Z957⟩,⟨(R Z1760 u102 102),Z6150,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2577 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z5222,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,(R Z6454 u88 88),Z1949,Z1949⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7580 u40 40),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z383,(R Z4520 u102 102),Z383,Z383⟩,⟨Z1354,Z5431,Z1354,Z1354⟩,⟨Z2220,(R (R Z6783 u16 16) u80 80),Z2220,Z2220⟩,Z3357⟩,⟨⟨Z573,Z4831,Z573,Z573⟩,⟨(R u29 Z1505 29),(R Z5720 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7072 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z994,(R Z5073 u84 84),Z994,Z994⟩,⟨Z1820,Z6242,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,(R Z4258 u84 84),Z276,Z276⟩,⟨Z1194,(R (R Z5265 u60 60) u124 124),Z1194,Z1194⟩,⟨Z2107,Z6542,Z2107,Z2107⟩,⟨(R u126 Z2979 126),(R Z7659 u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z455,(R (R Z4663 u60 60) u124 124),Z455,Z455⟩,⟨Z1391,(R Z5474 u102 102),Z1391,Z1391⟩,⟨Z2243,(R Z6823 u88 88),Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4905 u76 76) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z7181,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4038 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1010,Z5110,Z1010,Z1010⟩,⟨Z1850,(R (R (R Z6317 u16 16) u40 40) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,(R Z4336 u102 102),Z314,Z314⟩,⟨Z1218,(R Z5329 u84 84),Z1218,Z1218⟩,⟨Z2158,(R Z6626 u40 40),Z2158,Z2158⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7710 u40 40),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4744 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1419,(R (R Z5539 u60 60) u124 124),Z1419,Z1419⟩,⟨(R (R Z2293 u76 76) u124 124),Z6863,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3488⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4938 u76 76) u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1624,Z6018,Z1624,Z1624⟩,⟨(R u113 Z2510 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R (R Z4976 u60 60) u76 76) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,Z4130,Z180,Z180⟩,⟨Z1119,(R Z5193 u84 84),Z1119,Z1119⟩,⟨Z1870,Z6394,Z1870,Z1870⟩,⟨(R u120 Z2820 120),Z7500,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4436 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,(R Z5398 u84 84),Z1330,Z1330⟩,⟨Z2198,(R (R Z6749 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3323,(R Z7802 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z555,(R (R Z4790 u84 84) u102 102),Z555,Z555⟩,⟨(R u93 Z1486 93),Z5657,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z6974 u40 40) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),Z980,Z980⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4178 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,(R (R Z5232 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u39 Z1996 39),(R Z6470 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7610 u40 40),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4541 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,(R (R Z5440 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,Z3373⟩,⟨⟨Z580,(R (R Z4846 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1528 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z7076 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R Z5078 u84 84),Z998,Z998⟩,⟨Z1827,(R Z6262 u40 40),Z1827,Z1827⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7446 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z287,(R (R (R Z4302 u60 60) u84 84) u124 124),Z287,Z287⟩,⟨(R Z1198 u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6562,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2996 u124 124),(R Z7668 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z471,(R (R Z4698 u60 60) u124 124),Z471,Z471⟩,⟨Z1396,(R (R Z5491 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2251,Z6837,Z2251,Z2251⟩,Z3451⟩,⟨⟨(R Z692 u16 16),(R Z4910 u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5966,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2493 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3653⟩⟩,⟨⟨⟨Z139,(R Z4062 u76 76),Z139,Z139⟩,⟨(R u93 Z1070 93),(R Z5129 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z6326 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2734,(R (R (R Z7467 u16 16) u40 40) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4359 u60 60) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1255 29),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,Z6658,Z2166,Z2166⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7734,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z510,Z4753,Z510,Z510⟩,⟨Z1427,Z5567,Z1427,Z1427⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6872,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3495⟩,⟨⟨Z767,(R (R Z4945 u76 76) u84 84),Z767,Z767⟩,⟨(R Z1630 u16 16),Z6038,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2514 113),(R Z7320 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29866 ok29866)
