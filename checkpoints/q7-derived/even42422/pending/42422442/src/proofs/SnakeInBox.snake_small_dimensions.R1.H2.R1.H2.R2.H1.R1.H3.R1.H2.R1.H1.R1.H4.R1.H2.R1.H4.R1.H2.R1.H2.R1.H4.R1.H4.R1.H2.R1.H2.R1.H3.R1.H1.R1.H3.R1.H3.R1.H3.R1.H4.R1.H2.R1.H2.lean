import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s14270 : Store4 := (node (node (node (node (node (lf 1106053) (lf 925761) (lf 15638257863) (lf 774711502401011752)) (node (lf 112710479093893) (lf 4362575901) (lf 65428660084791) (lf 98963563331636)) (node (lf 5972877333) (lf 48933166948361) (lf 3162439) (lf 82472499068936)) (node (lf 2751782921) (lf 135804116066455) (lf 116553870327875) (lf 91270471270436))) (node (node (lf 11074117765) (lf 134702591025331) (lf 128108541313192) (lf 954855488301465640)) (node (lf 95668115988618) (lf 1564847) (lf 1024123) (lf 963870383332311094)) (node (lf 10478164998020038606860) (lf 15772246155) (lf 3391835) (lf 9127526408)) (node (lf 1044936279962468516) (lf 1728715) (lf 819740898383806492) (lf 1044936279760633894))) (node (node (lf 13355835527) (lf 101717107957911) (lf 130307833233580) (lf 900814490990870572)) (node (lf 5704687637) (lf 125907840344261) (lf 3424537) (lf 963886874261880896)) (node (lf 1368227) (lf 12322920488879339945998) (lf 3539321) (lf 6125057700878335901710)) (node (lf 95119165653132) (lf 1990885) (lf 963856089681149980) (lf 16376070260))) (node (node (lf 9597722763) (lf 101717107974313) (lf 16577880243) (lf 918829989012013102)) (node (lf 5838725143) (lf 127008023060679) (lf 3309863) (lf 117655261069390)) (node (lf 88859811084653856798556166) (lf 134704470319301) (lf 86868935335966) (lf 9932832788)) (node (lf 855780147877691534) (lf 15638241445) (lf 900806791725056030) (lf 135253218738246)))) (node (node (node (lf 1204359) (lf 7717969971) (lf 16577781959) (lf 7822230227550390878248)) (node (lf 918820095354028164) (lf 4094009373) (lf 16577781975) (lf 900819985864589366)) (node (lf 153937533648904) (lf 110514274869385) (lf 3457357) (lf 738665111585325064)) (node (lf 7046766629) (lf 135254360244374) (lf 8322416707) (lf 1044936279626416164))) (node (node (lf 1105927) (lf 134702591025317) (lf 15906726091) (lf 783720900679024684)) (node (lf 122889) (lf 581699) (lf 2023663) (lf 954873077803057216)) (node (lf 10551816850382935736334) (lf 12249124504285601153092) (lf 3162467) (lf 78074720927756)) (node (lf 11745468587) (lf 8389369941) (lf 918820090991345692) (lf 11140792358))) (node (node (lf 1122313) (lf 135802102669463) (lf 62129856700463) (lf 963864885774172204)) (node (lf 117110136283283) (lf 125908377247941) (lf 3440925) (lf 117656066375744)) (node (lf 88255274414894044026257412) (lf 5839167571) (lf 3391869) (lf 107761669537806)) (node (lf 129753983254668) (lf 1990891) (lf 756691606333358110) (lf 135252279214168))) (node (node (lf 13624500363) (lf 12416630952) (lf 8389566549) (lf 963865985285799982)) (node (lf 118208171532435) (lf 963880284776317062) (lf 3359031) (lf 101165472743432)) (node (lf 96218610196615) (lf 134154714497220) (lf 100060793167926) (lf 828752501456273430)) (node (lf 1071961176664227982) (lf 16443547845) (lf 963857187447767070) (lf 16375513176)))) (node (node (node (lf 2483134469) (lf 12282388627) (lf 7584161865) (lf 918826688061112360)) (node (lf 3154370575) (lf 4362592303) (lf 1112522164304265398) (lf 963870381587300406)) (node (lf 1286299) (lf 110514207752328) (lf 3457359) (lf 747672310840082440)) (node (lf 92919941079177) (lf 729175) (lf 756690506821730332) (lf 11006574628))) (node (node (lf 2617434119) (lf 1098979476296319124) (lf 1941613) (lf 819749698503360556)) (node (lf 14161191059) (lf 1630403) (lf 3449251) (lf 112155421147200)) (node (lf 10671546511) (lf 112713566560397) (lf 3342703) (lf 12349177868)) (node (lf 15772016811) (lf 8389369885) (lf 85769423683612) (lf 1098986073566904388))) (node (node (lf 110512261111943) (lf 135802505322663) (lf 131407344877742) (lf 900815587818078254)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 3359007) (lf 963880278936961096)) (node (lf 99517145063557) (lf 14295916691) (lf 3506557) (lf 130851414065166)) (node (lf 7449468943) (lf 7047258149) (lf 7822203200455068467230) (lf 108864805060676))) (node (node (lf 5167620109) (lf 516147) (lf 134706483601589) (lf 918833285130879028)) (node (lf 118209782210711) (lf 1646665) (lf 3375425) (lf 15570526312)) (node (lf 127005875364007) (lf 1761367) (lf 116553870237760) (lf 12349259798)) (node (lf 532527) (lf 7047274567) (lf 918821192918990878) (lf 1062977062656868440)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 128108474212521) (lf 92366493450280)) (node (lf 96217938911367) (lf 12819292335) (lf 7852597337) (lf 918834384776822838)) (node (lf 1286173) (lf 1663051) (lf 3539285) (lf 1044936277747367944)) (node (lf 101716168319113) (lf 778333) (lf 783712101364776988) (lf 135250937036836))) (node (node (lf 11208302727) (lf 11437512784544503578646) (lf 68726792233005) (lf 954857684640202796)) (node (lf 7748434236364146507923) (lf 97926681115943860034904130) (lf 3383707) (lf 112158508154944)) (node (lf 1294492) (lf 129756131049612) (lf 3408249) (lf 1062926485121859596)) (node (lf 3020201997) (lf 876645) (lf 918820094212669468) (lf 1507416))) (node (node (lf 900812293645844612) (lf 9076653869361651925142) (lf 16577896691) (lf 963865983540789294)) (node (lf 954862087049461892) (lf 47834058006599) (lf 3522847) (lf 954875278705459276)) (node (lf 8412490009117514285188) (lf 1744981) (lf 85766403784732) (lf 82473304375316)) (node (lf 131403384971407) (lf 6778560549) (lf 810734801861902366) (lf 130855037943876))) (node (node (lf 95118293049483) (lf 1466523) (lf 134706416484532) (lf 98963563216948)) (node (lf 963870386419851410) (lf 57730333745223) (lf 3547567) (lf 78074452492296)) (node (lf 1384489) (lf 65426780905495) (lf 10939760704) (lf 108861718052886)) (node (lf 7583834157) (lf 7986798631) (lf 954849990743326750) (lf 7583834157))))) (node (node (node (node (lf 1138821) (lf 1466419) (lf 15638257831) (lf 783718698434543656)) (node (lf 112711552835717) (lf 8389140541) (lf 16577880279) (lf 954862084565925940)) (node (lf 5972877321) (lf 57729259970569) (lf 3211591) (lf 6125057697579801018376)) (node (lf 7046766631) (lf 135254360342726) (lf 117653516173379) (lf 747687704002871332))) (node (node (lf 11074183301) (lf 99517816152213) (lf 128108407095464) (lf 963862686750916648)) (node (lf 95668115988614) (lf 1564831) (lf 14020088513050675347548) (lf 100063880544310)) (node (lf 10537312397) (lf 1053954476615417994) (lf 3539291) (lf 127552476479496)) (node (lf 1044928033423917192) (lf 1728667) (lf 819740899323330588) (lf 1098979475289178150))) (node (node (lf 11208417415) (lf 105015777091751) (lf 130307833036972) (lf 918828889500385324)) (node (lf 46732801187861) (lf 112713432342661) (lf 3490073) (lf 116555749425216)) (node (lf 1400995) (lf 12322920488879339913230) (lf 3187075) (lf 90169483231246)) (node (lf 129753983303844) (lf 1876131) (lf 85770229383196) (lf 16510287990))) (node (node (lf 13624254603) (lf 101717040857256) (lf 16309182643) (lf 954858784151945262)) (node (lf 5838921751) (lf 118210990497927) (lf 3326247) (lf 8322416718)) (node (lf 88859811120682653817520134) (lf 117112149942421) (lf 94568939257900) (lf 134150351650836)) (node (lf 1071961176664260774) (lf 16443613413) (lf 918821190502973470) (lf 15570108504)))) (node (node (node (lf 1204363) (lf 12282405043) (lf 16577781927) (lf 810740299420041256)) (node (lf 918828892453707914) (lf 8389107757) (lf 16577781943) (lf 918834384642506806)) (node (lf 153937533632520) (lf 128106595147913) (lf 3490125) (lf 8560027915313891016712)) (node (lf 57727112224777) (lf 5973401685) (lf 711654507326717980) (lf 1098979475154960420))) (node (node (lf 2617319431) (lf 134702591025301) (lf 16040943819) (lf 810742498443296812)) (node (lf 106505) (lf 614467) (lf 1958079) (lf 963880277192015936)) (node (lf 10551960965571011592206) (lf 12249052438445024641036) (lf 3178857) (lf 82472767504396)) (node (lf 11611234443) (lf 6241820701) (lf 85767141982236) (lf 130853024677926))) (node (node (lf 335881) (lf 100617327796375) (lf 13503521126143666995246) (lf 94566322405420)) (node (lf 99516339626117) (lf 117111747289221) (lf 3473693) (lf 8322416704)) (node (lf 99517413531813) (lf 102158438002440724053245970) (lf 3416479) (lf 9530179598)) (node (lf 1433647) (lf 1925283) (lf 774706001621647390) (lf 1099005864776204392))) (node (node (lf 7453250302387237781643) (lf 12416614568) (lf 8389566517) (lf 95665834033198)) (node (lf 118209782145171) (lf 1035937878814244998) (lf 3424567) (lf 10402988040)) (node (lf 127005338443943) (lf 117112082825364) (lf 109955995164736) (lf 90170020102166)) (node (lf 8781505959233624260750) (lf 16443547813) (lf 86868935311390) (lf 16509747288)))) (node (node (node (lf 4630618117) (lf 16308953267) (lf 7584161833) (lf 92364211748904)) (node (lf 5301854223) (lf 4362592287) (lf 7986913385) (lf 100063074844726)) (node (lf 1302683) (lf 1044945627757707400) (lf 3539279) (lf 8560036922513145774088)) (node (lf 101716168335497) (lf 5973385289) (lf 774704902110019612) (lf 127554355527716))) (node (node (lf 4765048839) (lf 1098977826827436180) (lf 68727060930637) (lf 900814488306450476)) (node (lf 12013723795) (lf 1663171) (lf 3482023) (lf 954875276826345536)) (node (lf 12819095695) (lf 130305886822541) (lf 3482023) (lf 9395961868)) (node (lf 15771984011) (lf 6376054863) (lf 85770228989980) (lf 13289062470))) (node (node (lf 110512261111941) (lf 135801968320663) (lf 62129856946281) (lf 918829986595995694)) (node (lf 810733704834072708) (lf 8412670170696942895236) (lf 3408159) (lf 109959485194312)) (node (lf 125906229469349) (lf 16309215443) (lf 3539325) (lf 134149948997646)) (node (lf 61026049777679) (lf 7315693637) (lf 783713204097630238) (lf 13154058308))) (node (node (lf 5167751181) (lf 1564851) (lf 134705544077493) (lf 98961281515572)) (node (lf 118209782145159) (lf 48933166964805) (lf 3408193) (lf 76974940848136)) (node (lf 6715398561535624495238) (lf 65426915254343) (lf 117653516083264) (lf 101165136805910)) (node (lf 925743) (lf 7047274535) (lf 954849988058923038) (lf 1099008059235991640)))) (node (node (node (lf 11074084997) (lf 11363716799950764785684) (lf 128108541542600) (lf 92367298756648)) (node (lf 783713206178758790) (lf 12819292319) (lf 206716105818200) (lf 918834387058524214)) (node (lf 10478020865789331144716) (lf 5302231115) (lf 3359063) (lf 1098979473275912200)) (node (lf 128104447385737) (lf 761939) (lf 783712104586002460) (lf 1044925280483475492))) (node (node (lf 13355786375) (lf 11437512780695877238806) (lf 130307900154029) (lf 963864884029161516)) (node (lf 1220629) (lf 97926681079912863791333380) (lf 3244301) (lf 117653516173376)) (node (lf 303139) (lf 129756131000460) (lf 3424633) (lf 81373390077966)) (node (lf 7315234853) (lf 106994141370981130044981282) (lf 954848888547295260) (lf 15570763880))) (node (node (lf 109962438189190) (lf 9076626847213796245654) (lf 16443662547) (lf 95665028333614)) (node (lf 954862087519248516) (lf 98531217785703672605851654) (lf 3178789) (lf 963882477960216652)) (node (lf 8412526037914533249156) (lf 64327403610181) (lf 89620667564060) (lf 90169885884436)) (node (lf 131404458746023) (lf 15906709733) (lf 810734802667208734) (lf 135253084520516))) (node (node (lf 112710479093899) (lf 1400987) (lf 134705476960436) (lf 98964368523316)) (node (lf 963870385950048390) (lf 48933166964745) (lf 3195205) (lf 828743704423596040)) (node (lf 2751782949) (lf 103367511432038939215151126) (lf 8322048064) (lf 10067050518)) (node (lf 925741) (lf 6912794663) (lf 963857189192777758) (lf 925741))))) (node (node (node (node (lf 1204357) (lf 3691421747) (lf 16040911047) (lf 783718701655769128)) (node (lf 112711552966797) (lf 4094074909) (lf 16577880247) (lf 963869283820683316)) (node (lf 5972860937) (lf 57730333745161) (lf 3293511) (lf 828752500516749320)) (node (lf 57727112241161) (lf 118211594469526) (lf 7516831811) (lf 12349374500))) (node (node (lf 13221666949) (lf 134702322573461) (lf 1925227) (lf 92367299149864)) (node (lf 1006739465) (lf 175926223028284) (lf 14020088513050675216444) (lf 918844280247222336)) (node (lf 86321998758028) (lf 1679437) (lf 3318163) (lf 134149546344456)) (node (lf 8560118005452542083208) (lf 1663131) (lf 819740901605031964) (lf 107763280150566))) (node (node (lf 13355901063) (lf 101717107859607) (lf 130307430383788) (lf 94565516820524)) (node (lf 99516339626131) (lf 125908377215173) (lf 3375389) (lf 116556554731584)) (node (lf 1466531) (lf 100949364644899552838074382) (lf 3219847) (lf 91268994875406)) (node (lf 129753983303820) (lf 1925351) (lf 6346436652957855711262) (lf 127555697705048))) (node (node (lf 11476787339) (lf 12416630964) (lf 1108019665060905138) (lf 95665028448302)) (node (lf 47832447049751) (lf 127007083520135) (lf 3391797) (lf 116556554960980)) (node (lf 88859811120685952352403462) (lf 134704470319253) (lf 94568939651116) (lf 1062930883168370708)) (node (lf 1071952929991475342) (lf 15906676933) (lf 86866653610014) (lf 15838576728)))) (node (node (node (lf 7158066364012550996100) (lf 12148170899) (lf 15503777959) (lf 810740300225347624)) (node (lf 918828892453707908) (lf 8389107741) (lf 16577650871) (lf 100060793143350)) (node (lf 237595) (lf 128106595131529) (lf 3359055) (lf 828753600028393480)) (node (lf 7046766601) (lf 5973401685) (lf 711654510547943452) (lf 107763145932836))) (node (node (lf 2617368583) (lf 828761849185206420) (lf 15772246187) (lf 819749694476828716)) (node (lf 10134659219) (lf 680003) (lf 16510730430) (lf 109958679560256)) (node (lf 10551960982613777399830) (lf 12249124504285601153036) (lf 3211625) (lf 90169349013516)) (node (lf 15772000427) (lf 8389369933) (lf 954848888547180572) (lf 1044926379995103270))) (node (node (lf 598025) (lf 135801968418983) (lf 16040943791) (lf 810743597954924590)) (node (lf 117108525670533) (lf 8412670172896167502018) (lf 3490077) (lf 109958679609416)) (node (lf 95119098552453) (lf 14430150867) (lf 3441021) (lf 127552879132686)) (node (lf 3154436111) (lf 8929278100447367282850) (lf 774706004842872862) (lf 1108013064030961768))) (node (node (lf 1155085) (lf 516157) (lf 7852433461) (lf 819754095744565300)) (node (lf 100615985488007) (lf 8486466154191170060422) (lf 3522871) (lf 127555698122856)) (node (lf 100616656707719) (lf 134154714497172) (lf 112155286855744) (lf 8781397859094644441110)) (node (lf 385069) (lf 15369543845) (lf 86869740617758) (lf 134156257230956)))) (node (node (node (lf 4630814725) (lf 16308920467) (lf 108807456308923179341512744) (lf 954855485616947240)) (node (lf 5301985295) (lf 4228309039) (lf 7986913369) (lf 100063880151094)) (node (lf 1269907) (lf 127556839325832) (lf 3195219) (lf 12349145096)) (node (lf 128105521160359) (lf 729173) (lf 7527046286976412385308) (lf 130852890460196))) (node (node (lf 9597689991) (lf 1499191) (lf 68727060930605) (lf 918828887084367916)) (node (lf 14161207443) (lf 1728707) (lf 3514795) (lf 963882476215304256)) (node (lf 855771350710796430) (lf 129756131049668) (lf 3252619) (lf 129751768203276)) (node (lf 8633859947400709554314) (lf 6376054815) (lf 900805694897848348) (lf 108863999901766))) (node (node (lf 92368171745412) (lf 7010591510958326464662) (lf 7584211049) (lf 95662746632238)) (node (lf 954848892909928580) (lf 8412670172895966150788) (lf 3440927) (lf 954875276826361932)) (node (lf 99517413499013) (lf 14430134419) (lf 3383707) (lf 135249460641806)) (node (lf 96218744414351) (lf 7315693605) (lf 810734798640676894) (lf 127556503011396))) (node (node (lf 42334217805837) (lf 1564843) (lf 134706416615636) (lf 954862082686713908)) (node (lf 819742003734659206) (lf 57729259987013) (lf 3440961) (lf 6051171642093026263048)) (node (lf 8486285992611741450374) (lf 48934106488855) (lf 10939662400) (lf 1107986673470193686)) (node (lf 368681) (lf 7449927751) (lf 86868935426078) (lf 368681)))) (node (node (node (lf 13221568645) (lf 101716973740197) (lf 128108541542568) (lf 918826690477129768)) (node (lf 86871016292486) (lf 1564855) (lf 206716105719896) (lf 100063074959414)) (node (lf 10478164980977407000588) (lf 15772262603) (lf 3539287) (lf 107761266884616)) (node (lf 128105521160329) (lf 680011) (lf 810733699129049116) (lf 1062939679261392932))) (node (node (lf 10134610055) (lf 11437512784544503480342) (lf 130307497500845) (lf 94565516705836)) (node (lf 3557007381) (lf 97926681115941660810297348) (lf 3375385) (lf 7516831808)) (node (lf 319523) (lf 61028197523471) (lf 3449251) (lf 6124994650483552600078)) (node (lf 7315234829) (lf 1892581) (lf 85770229104668) (lf 15839199340))) (node (node (lf 109962438189188) (lf 9076653869361651826838) (lf 16443662515) (lf 95665833639982)) (node (lf 1237015) (lf 98531217821732469624815622) (lf 3309861) (lf 112158508449868)) (node (lf 1368103) (lf 102762974726248130400632900) (lf 85769423708188) (lf 12349243412)) (node (lf 131403384938639) (lf 16443580645) (lf 819741997895434270) (lf 13288276038))) (node (node (lf 112711552835723) (lf 104465551409306) (lf 2023543) (lf 900818889037381684)) (node (lf 963870386419851398) (lf 57729259986953) (lf 3227973) (lf 81372987424776)) (node (lf 22542605918217) (lf 135804116164807) (lf 109958679560259) (lf 135249997512726)) (node (lf 532521) (lf 16040927463) (lf 86869741010974) (lf 532521))))) (node (node (node (node (lf 1138823) (lf 3691405331) (lf 16040911015) (lf 810740296198815784)) (node (lf 774704907278172292) (lf 8389107765) (lf 135805995245751) (lf 98964368916532)) (node (lf 153937533648916) (lf 128106595147973) (lf 3391821) (lf 90169080578056)) (node (lf 2751766537) (lf 135254360342678) (lf 116555749425219) (lf 101166076330020))) (node (node (lf 13221798021) (lf 101716973625493) (lf 16040960235) (lf 783720897457799212)) (node (lf 122893) (lf 565315) (lf 14020088513050138345532) (lf 109956397858880)) (node (lf 1302559) (lf 59928551661581) (lf 3514795) (lf 1044909887320686600)) (node (lf 1044936279962468488) (lf 14094516378) (lf 900805692213428252) (lf 891803991590617126))) (node (node (lf 13356032135) (lf 135802102669479) (lf 1957999) (lf 954857686519414828)) (node (lf 117108525670547) (lf 117111478853765) (lf 3391773) (lf 117655261069376)) (node (lf 88255274378863047984037892) (lf 1728595) (lf 3375485) (lf 12349194254)) (node (lf 1062944631225090188) (lf 1990887) (lf 756691603112132638) (lf 134152767570008))) (node (node (lf 13624270987) (lf 101717040857256) (lf 2007157) (lf 954858786031042606)) (node (lf 100615985488019) (lf 1035945575462789314) (lf 3424565) (lf 117656066588758)) (node (lf 100617059377319) (lf 134704470204565) (lf 100060054945846) (lf 1098959680724205588)) (node (lf 1071961176664260750) (lf 15906676901) (lf 954849988058808350) (lf 15972810840)))) (node (node (node (lf 2483101701) (lf 16308936883) (lf 1908841) (lf 900812289283194920)) (node (lf 1171471) (lf 4362592311) (lf 135805189939383) (lf 954863182198341686)) (node (lf 253979) (lf 127556839325892) (lf 3408207) (lf 91268592222216)) (node (lf 101716168335525) (lf 5973401673) (lf 756690503600504860) (lf 108862657576996))) (node (node (lf 4764852231) (lf 1098979476296319140) (lf 1071986469458493610) (lf 819749697698054188)) (node (lf 12013707411) (lf 1614019) (lf 3187075) (lf 109959484866624)) (node (lf 10551960982613777399822) (lf 130305886871749) (lf 3342697) (lf 738667310608580620)) (node (lf 11745452171) (lf 6241755165) (lf 963856087936139292) (lf 13154844740))) (node (node (lf 4899282953) (lf 135801968418967) (lf 16040911023) (lf 819750797209681966)) (node (lf 117110136348821) (lf 7822338331541218279556) (lf 3522845) (lf 954873079682203720)) (node (lf 125905692598437) (lf 16309199059) (lf 3473789) (lf 129751902421006)) (node (lf 7449468967) (lf 7047258181) (lf 783713200876404766) (lf 1108019661100728436))) (node (node (lf 3020136461) (lf 499763) (lf 68727329169461) (lf 900818886352961588)) (node (lf 118208171532423) (lf 1035945575395639430) (lf 3350935) (lf 1269848)) (node (lf 100617059360903) (lf 134154714382484) (lf 5235040320) (lf 891813891356016662)) (node (lf 385065) (lf 7449944167) (lf 900806794409476126) (lf 135255768875116)))) (node (node (node (lf 9463472261) (lf 8929043885775664726162) (lf 128108608430249) (lf 963862685005905960)) (node (lf 96217938911371) (lf 4228309023) (lf 7986815065) (lf 900819988549009462)) (node (lf 1269899) (lf 127556839309448) (lf 3424597) (lf 101164197281800)) (node (lf 128104447402121) (lf 729161) (lf 774704905331245084) (lf 134151425392676))) (node (node (lf 10134560903) (lf 65424633159703) (lf 62129722466349) (lf 94563235004460)) (node (lf 14161436819) (lf 1613893) (lf 3547567) (lf 112157702848576)) (node (lf 1302685) (lf 112713499443340) (lf 3375481) (lf 134149814779916)) (node (lf 1417261) (lf 6375989279) (lf 918820093407363100) (lf 1107994372333289542))) (node (node (lf 109960357789828) (lf 9076653869361651925158) (lf 7584194665) (lf 954858784151830574)) (node (lf 954862087519248530) (lf 1630279) (lf 3473695) (lf 112157702864972)) (node (lf 125906229502117) (lf 8929188018558074372242) (lf 89620667170844) (lf 828744804740546580)) (node (lf 131403384971431) (lf 7852564549) (lf 7822230222052832739358) (lf 129755526299716))) (node (node (lf 81000834017453136196747268) (lf 1466539) (lf 134706416615604) (lf 963869282075672628)) (node (lf 963857191810515078) (lf 40136939708425) (lf 3522881) (lf 6124958618387998687240)) (node (lf 8486322021408760414342) (lf 65426915254295) (lf 7516741696) (lf 107762206408726)) (node (lf 532525) (lf 7449927719) (lf 954849989938020382) (lf 532525)))) (node (node (node (lf 10000375941) (lf 101716973740181) (lf 1049465172316979368) (lf 954855487496159272)) (node (lf 95667109314694) (lf 12819226783) (lf 206715971502168) (lf 954863184077553718)) (node (lf 10478164998020038606868) (lf 13758980235) (lf 3359067) (lf 108860778528776)) (node (lf 828755251310133384) (lf 104576584825608356753915930) (lf 810733702350274588) (lf 12349390886))) (node (node (lf 11208351879) (lf 101717107957927) (lf 130307833233612) (lf 94566322012204)) (node (lf 5704491029) (lf 117111747322053) (lf 3408153) (lf 8322138176)) (node (lf 1351843) (lf 12322848423038629232654) (lf 3506553) (lf 8781325797102559870990)) (node (lf 130303739076749) (lf 1925349) (lf 954848890426392604) (lf 15973417070))) (node (node (lf 1138699) (lf 9076653868811560468630) (lf 16577880275) (lf 900815590502498350)) (node (lf 3691241495) (lf 98531217821735768159698950) (lf 3162407) (lf 116555749425230)) (node (lf 30239724216359) (lf 102762974726248130400632852) (lf 86865915412510) (lf 101165002588180)) (node (lf 131404458745999) (lf 15638241477) (lf 819742001116659742) (lf 127556637229126))) (node (node (lf 95118293049477) (lf 4362575925) (lf 7986667575) (lf 918833287546896436)) (node (lf 1543675913) (lf 57730333745221) (lf 3293509) (lf 828744803935240200)) (node (lf 57727112241189) (lf 135804116164759) (lf 112157702848579) (lf 828753601907441700)) (node (lf 925737) (lf 16577798375) (lf 774711499179786280) (lf 925737))))))
set_option maxRecDepth 524288 in
private def p14270 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2402c48018076211a3cac12301a6002c043444b880a211a1dcc0290f1e112c3c7870700521e143c884970f320f5c1dc878088ab109c21f444b85f21e421f8c03700a9076e14c880082ef064c01c814110d2101c0eb81db02ed0f5e01c819307ad05de11f8176877300a42548795027a0fc40c18455039e219c0b083b909c613bc298844a913700d402b48978006027a433c13d039e1154433483981f6001402a42538282094c41c4859806e216240ac81500a92256123826887af05041eb4805854e0af20b1c13d02c51c1e45e870687df00a4254879507de115422583b908291e4e09180d28a6b125c3cc4525827a2252270c04110590f5e20588a285d700a422a889a83a710a41d3409b808e14d2014c79300521004158809b05e20bac0e9870685d71e4c01484010562026c1788791020620143b542df856201141c082ec83a700ec175402987ae00a43c782a90f2613843838037007200d43b587810e8604f41fd852507fa0ffc3ca879903a60cf41bc823705bd149604d879309c21c1c3c2819d0f1e22a43c682f30f2114160938119027113863c7809b05f61e4216fc16511660b7a1ebc78f01360bc43c987850f220bec17987070f1a067400e805886b704c407b4267800622d204dc09b04ce01043a1803b01521c1a133c09b0f261e3c3c2889700721e0401a8743039a00a401b876b07f604f40ce82a90002001c3c8837505ba140c28285450a4a13ec2708165046a08dc133879907fe22a43c681010eb608ac3cb888f06b60f5c00982b90e5a0c9445d489781361c1c44b803d1171225e3b588a70e0d215e0bc805a86c30f24228409b8f2622f438388cb117a1c1c3c9878f0f0a067402a885706c2026c3c04857917a1c1c3c98785033a015400c875b0f2204043b5409b87f600cc09e8003000a005c39680a70e8604c404d80f510ae072c11a88970a09232e158840106160baa07ec14101f9232608088c885a70abc16948c98eb6231e00c8054912f225c0b248c5877e1142461c3ff0839230600b8054917f005c02b48a9861a22a245ec0a901561d0c3968791020a040c3ad876b024604c409c421f843e09f245dc123011122e60548742916f048c09c48b58262027242bc2a905ba0dc442b48b3912e141211fc23f04f922c619883a6915f05840e5809e84a3048c00f8088849b0934128827c915b05040bb48ab88020c1c454c3df083d229e0818790914b0a8413e48a3848e05da450c42708a1227e1fe84509123224421f489d827a0fec0b1436188060d8244dc4a90f29226611580d8912f14942704895839e0582449c44111230f2423a488f854e0f5c1ad82bc9077011c41d488d869a0e1a445c45907d20f32444c01f024621ca12ec40900760bb212dc25b04e60972443c475041e1112442c00101ed14461f9803102c50b9e15882e688f7010417540fd808e144207cc0fd001203e223cc0ad01a5111623d83c108f1110e22283bf08850d8e1b183a691070184043488188b211da43fc45907d211da43ec29904a921de05680f68f7f21dc3dd44538f761efc22987bc90f70254224875090f31f9c3f184530fc921de3dc84990f8121d605680d88a7b1d3c22b874c89d714f4275487380c20222438c34f08c921be030809c90db050c0d5800c85b70aa416d47cf8f9e12643e4486b841609f23e2c4950f8921a60c98407007205d2433c41502c2028c2954855801221521aec35d0a9a145e29e851690cb0ff420e453b8a9a126c258c4b10a750aee15382ba8a03150c28041478276051a22dc03700ad023622d83a68117022c001808c90c70afc19b4861821e0a5c06f812c81b70a2c21c84a681af035c00280da80bb04fc00d83eb045206640ad405b80ba000402d485f88560c8a177c04505dd130629e84c085df0ac41c0840905dd217615084ac90b70f7c1664361828209140ca817683ab0d841d3406580ca075404d48598262215e07b885580160272429c21304f91f0e3dc87bb092e1f0a428c34d074d213e22c8490909b1004423484b815e09f241ec131107901ae08b806a9093019c04e42e985620ba2423c2b105d52116202840d03c520ee158883a908705340064841867e20fe25984d689471284251483d813a002c07a483b881a0baa41cc40b02ed20de05980f4906b02b407a4833819a031c00648318352079a417c409105b0ac417745358562103417744bb8a6a12ea286c5550a19146e22c84748a2310340bb44ff8aaa146a259c4b30a21137627f852509b9139e273853d099120ae0898117013920a623582870949209e273853d0a9920960d481e290470ffc20d4423835210f40a781c2884310841de8422904312d42a848038512200a408c2851021207e13b81ea903b050c0a2827c903706a40e24819840207dc3204817863e0e9a27bc4a109ed2056001809c902700f404e44b9897213a411c481189420ec423584a4901f1fec152480d89e6131e2a584c689cb152c272480b85660ad41d3480987160d241af48078176119c1b64805808a0baa401c3b1086a129a400c20b0fff06a413e47fd821a0ec408f47fb8a9213ca294c4b90a360dea27bc3b1094912de26d80a38a86137a050c0a1000e028a257c4b709ed0eee257852907751fe61a6836c8a93152c2a447f7806a0272268c4f1099b155426844b5896a13323fac31d0669) (q (ReplayFast.packedGroup 6 0xaca490c469072a126a48fc4670465240e2458902836b0c7418f81b4923b0a3c40788f2923700fc4564919854220c248bc20f04f924561e083bd092115162a28232922709f440e81ad07992446405886c921f00d4197490d862e0c3c01d882c9217024c1db812e92130a8c2564907819e0492482c44f0799240e24283cc920301cc451475b835a1d6a47fc28f101d23f606f812891f7021440d48f1853609f2475c3a10669235606788b3810a049244bc43311650ace1d882b29053052c28544e389c60ec441082b28a8b09dc0e3452b841614aa285c1a903850ed61da88d486970a144144241802a1512059c0b3048100b6016850a85130ab41a54075851201d23e7c28d11e10aee00a82ba82c300cc0b047c78752225a292c7cf0926125c3e34225844a14921b3c3e906cd0ac615888ea8a6b009c29a416b8542113c0b5882480eb0ebc03a416d82da00d40d148f9819a049243ec16710f921061d7884091ef0ed4070812c8f030a643c048f584ee052c0e1484f83c6079c030884e91e70a0c40148f187620482255c2a305421a9c05082a10ca212ac43d86ac911f00941b1888e908301c4090432f854604d211ec32f074d08ee11e8271047504ce09982a101411bde1db884102551496057852486cf00941b346f58dee05ec37a489187c62242477c001108d23b615f83168ddb00541ec8146837f00fc4374159831a1bb2010c02107ce06fc0ac44b7896e051a475c115022e0504023800c91d3005c04448e787620a3425348e589a20a92471c3b1094d23862618553094d237e08888dd822604e244fc427113d236e201841c91b3009423c48d785260a9246ac0e10255234e206804702e901d603a812091a30f941f18368919f13ac27a48cd88560e9a465c0e901de0032464c34d06d522f618b8311080220b245dc2e1061d22e60408124916b0e841c342b3851201bc09042758faa1c8c17b87de83d30acc1d341e583d209d40f240b986aa02e20b9c03f02e5227644e854c91670eb425348af88be0ad2454c4610ed514ee29d82cc81b70eb406d48a788de209a451c31b0659227628b835e9133154c3e24897850e11bc2524893829608b2447c3e505a51e561d4849b0f2a1292194c4990651209e14388270949222e1f482668a33130c28c4869895e1502433c5490949217e0e083e702b5216e1a6838490b30c6c1a0484f807e003241ec40905cd20a605e811e904f209c10d4803875211a425247c588d20b323ccc4390b851e5e07182388f231e441954795896215323c8c4150995126624c8550893f1534258849e8f1f0b7c1d3478d898e12fa058c02301611e161f18477079210fa3c0c16703c105861fd81608ed702bc10b435b807a0d6a058c0b101a5112e020844a8a5b00fc2964361878e0d82292c45d042d05d61f6802702e90ace03182b287ef0fdc2924227844e056a15dc3d905751d6e18e842e8e8704c401e886e8e5b05e42104707912e015a008c0110372051a2aac3eb02b5152e1fe841a8a8b0f640a384dd100905d6456817502b6076c0ac454387da056a29ac3ed02b114ce01d88ca8a63006c02a452f80160362296c1dd09dd14ae14d825886cf0d9c16a4527878a10fa291c3db0839148601d80548a3f0a7413e4515880a20b2120c24101f5144606480b88a1707340b0450987be099a283c01d0076015a27dc78903061dfa27cc36b07420cda27bc03b05d101ae18f806a85a3101416844ef880e05d2276c01f0f2913a601e883c855f0abc44542b989261f1206dc4a101b5047e086811e8253043c094412f821e04ba0a4c13b0291048608681208237043408d411d821a04720b2c2a7057104b6087812c8257043c095413d827a059216ec2a905b9058609e816089c7128440144df894220a2252c4a10949129e25084a689b313e427644cf89f21362261c4f9099d1266293850a88f7149c26144158a6614221c0c54b07010fbe2a58506877315541dc43cf8aaa13a21a5c54506950e7e291839e8773147c1cf43818a420e7a1a5c51506950d5e1f18892864700cc44e425d85620972176c2b108f50ace159885e85d70abc42d4065807e019205cc115017106d60a181b482eb05040ba42df85660c8a092c1110249056e09f815a82b304fc0ac4173828205ca167c2af059d0b5615782d485a30ac41764217828a085a15ac2b506ad04d60898134859b0a3427b4267855e0b42129c2af0599092602182528063102416f402f84ee09d412b402980521e3c1dc8707006200dc124802f0e86099c02a424980521e3c1dc80330f0200bc3a18707006200dc124883d01e2059c05042498e0e00a43c783b9005e1d0c42c803083270d341c140298f2200c4014849709321e143cc879707021024124884e80631e143c887070062064c01c88c90ed50af6184884680631dac38380290f0204f401883b900761e143c881010eb6060c15e851109c613bc29785350052060c1dc83f30e0e0bc4184878d079e105424b82eb0f310af6014870700620ee401d81830f220fcc09e82370f32102415e8743039a058427184ef0a5e14c442382f107dd0af61dc8707003200ec01483f3027a015c0c182f106121e341e782eb082a14b429585450a8613ec26f88af0e0e006401483cf054e002c030872d00260af4447835911321e5a29ac8470052102429a4059803a) (ReplayFast.packedGroup 6 0xeac0618518801f003c0be802b096e058a4f8c3ff08c20f321fbc18107ed230e48a88c293df0104174491d8586020419b482185062472248c51f09211ce639c882092271ce4489492f8e7224ba4c5c7391315113639c844c91c31ce4470494b8e72252a40ec7391039240e39c890282831ce40a048cb8e72232a419c739106521b639c886c879b1ce41e6400d8e7200321e2c847078a0b7a15ec03b057927b600e82ce8f2702b43c9444187b611024f5c057003204924f4c34d06d1047605f811c90871ce40e281c300c2210a442c0051109095e39c8257089927863f28733064e1f4a3d0c28112a513ee27d818902f61e824ebc9d7005111be1d48349018211ba389c18702f60624389477f8efe060438249a984da225a4b7c27f12a5134626888d685fb0bf438e48dd81c6278228cc9a90a320d7a449c28311ed202e14189528e731ce446e880a8e730444405414787aa051a0dcc1b90e710c0e181896e8de7082c44940758de601d2194c3b10652239a3c8c0710f2124e605d86e891a7119c05d8900848701b449c423f848608fa445c3e311010ac61b5888b06d9009e01382b111a5203e146880f11cd279e186805a8a43006c29049e580720152113c023044d278e42a835a828f06ec0a3472f83761cba4f0c0bf130625e24efc7ff126e11424eec31d0671052600a814893b70e841b449d98c8e10e436c4545829615120e9c8d103a610fa44ec27f054911be3e3846f1139213e0078028828305044274821858e144400641218502048210ac1150429048640681208de7208406d442f8152029c379424984920e0a0d9c1b3085d26064c0874a93af05ec0c3870e8ffb04fc3fe451186a21442238c20f08e1258e18187d291e3044c4784871850204823fec14303850b4e1ef82d28f071ff43c181830e191e0e3fe87188e23083410789628e131e0c388817b0e111e0e0c381810f050956105829d04a91446106851088e311c443849d586a6120c1c349d38fba1f8c17e872093a30a7425647ad841a08ca12bc29d090a095a28fc20b0a3d062e3d689d102fe062c38649d18e0a06143bf47ad8f121e840be87188f371e6c3d6817f03161c423d6c709030a1e0a3cdc79b0e4e05f43d643e987d211d24ddc0710b252606054872092630f1c1de847488b323cc141880e846308c422c89811261041e08384bd097e0f3c263823904de25e2471c28d098e15243e788e300da26ea4cfc46d133d273e1d7834a92af05344ab4815806a20524e6c003000202724e5c461042d23e603f88f8906f010c41b49c9804607024e3c283094d14be001852e938b01fc09248cf92a6233c11d49b9829a26e24e1c1c1084e0f9c21f499f850a267c4d449c180ce0b7a004c00b0012027a4dfc4310a1526f61df8476937710c40e449278722249a22ec45d08ed139e273834a93470a344d140d3803e034a4dcc083038126de2318355042d095e1098256936b059c412c2991049068613281a0842b085413e49b38016001404449b180160222413c46f07520304413499f8186267a1dac0930769253e14e894e92fb0a6c4be4983930613224d5c9ad135524ae495854e82b70f840ad49af87ba10741e38476935b130c2a9881093570ec41a549a9850a0eac061811e934f13cc4a949a58032034a4d1c9711042225a4d0c3bd08ed150e0138542933f139c10d49058312061c38c40a58e621c540528746889b1134482499d8e961ccc052872093370b2c068836a85770bc415d4999878e10724cbc1af00f601aa4cac3c9078a12424c9c34d13230afc1b5454187c61102205c4d90a81079e20584908283050c0a081e2837f079c0df81e2931f00d4437498d869a0afc1b4498b81da039c00649898a4a1f2a4c3c90f00ad261646388c102491e5e23f879682a30d541d340cb819605424c1c4c1020d260611683eb046123c610588f081eb00f407a410b8096042a4bfc03500a91fee3fd82cc92ab082c4aa4899817e22624bec0f1026925961fe8964901b2034152478d8f1a042a4bcc3ab12f1244607680e7122125ee1d5828112f302fc08f4977806a00e40f0495f82aa257a4bac0ef026925ce1d484a292e30a3442047fd831a06043d046e9851a1ff20acc1590dd125be17a871e92db082c12a496b809a0e5c084496180da258249cc28d076224e24b4c03701e9259e432841d12cb0ffc256490f806e243a44cc28d0ffa130c44c4963856a0e9a111c22304f9258625a87ce92bf005c0e04839806e20e2456c1e703c2101c01c88ac92970a844a5495d840608ca4adc4310671256614f87fe92af01fc0e0495581e209624a9c28f0549254613b8232929f1234256494d889e21724a5c44f089a20724a4c3ef114505460a8822c928f0a8422781e3128b102c4844943899a242a4a0c281108124fe23e8908927b0a4c485493b85c60e2249cc4a710421f3a49bc1ad04f924d608a820d0ffd24061d8828d126a047a470c09911c11e5623483950f29126606d8499120122e606588b8926b2084166493382ae071a0f4c08503d124c623a8230925f0314065800c925b0edc430412989a204a2495c071082a228a47bc29311ca23da480c3ad08722402494c427038523161de88c4924f038c083492585822432491c277045d238604b800c903b1ffc40e820f07990ace15f88eb06d10a2e14583b111c2))) (q (ReplayFast.packedGroup 6 0x15fe0f8859a8afb08bc09f457b891a096a048c0910ca915ce246857282a304540a84303860601f400642d5862a0c441ef82d48aef06a445245758122024c331457387122424225832e885710ac4e04571840207c42e940f381e603ac006456d8a5a10ee105825e867310f421d83cc860715b400642fd866e223c19c427584ea0c0c17e87d08aab150c2aa8368878b0f141d3456f85920da22b6c86d00d515ae0d48956801f0f64007456180160d543c743e380f20f8a2aec21104f914360d481c089bf21b413e44d380820032053c733014e1d2a268c1710ae9117e15f831087c701fc00640c786a2031a1ddc45f016a0ad2126c04b0211079e126846103cd0d5e14683b1086624ac44b4145828a1b9c10086c8828b0d5c0a281f7040219221abc14506ae0a0c10086e10bf60a4c1f1435786ae051409b811303520a0c10081fd0b821574311851f02962274350412f825e0eea1f1c4d112150d5e2b5814586ae04e436383570b5e15b41f186b509c618ec0a2806d01061f3c26484c109c618ec14f83e30d6a158444c89350d821c5c19780dd12d6134a0a2c3570b5e1b1c2b683e30d6a051444c80d50d81051635584e30c7606a408983e30d6a1584208839707ee147c0a2894b087a24ca0a2c909045e24540a287e289a7035435543e3876225c403884330996105445186ba86af15b436384d306ae10c421a88fb0c750d5e269856d0d8e0a8426f811106ae0f8c0fd863a88bb0c3c204890c87c70afc08881a9010a235413e88630676276c21e845c86af1b041ca84690fca1fa41f18357110e1ffa26fc6c70d5610441cb87e30fca0f6c15644d3826e15b436385e90d6a0eb421986bb093218ec28688970946137c13684690cee242c360890709a601b44a4450d81260edc2a384cd0a1a24b442c81ff0d22111c4da86168adb1b1c0f986588ad708040f886688ad30adc1954561935619da2afc9ad069515764d586848923245c248422d8296082c11640c7818e2642177c40905dd0ba609f82e885df20b4177855b80820cba2acc29d090a12b2253c205133d0d1641f834487031bd409a4081835a06ac3c7407b80f60204006435d93b60cda194c32f10b601040338717013d0ba637a888c85530a8c246895482bf057c11d42a781be1dea097c2a9025e0a9c2b542ad92ca106a154c20105510aae2a484c70dd2156c16642a9825e15f409782a7872e013415382a90e421f7428387d284870b9c17483bd0002099a097c2ab025e15a2061c46d018504be12182ab025e04dc194424384860aac44c82ac825f0aac09782010ac10ca6100855c855b08042c34243855603542b782010afd035615f80d508ce0acc4ed84310486218a155c35d0ab215ec1d8828d055a15c42bb82ab0ada0ca415f84c301aa154c23384a708620aca156c39505590d7609781370abd0ab61d882a7055a1f14234835c86530a341d887cf023e01b405d80bf07010aae15382ab065115be15382ab12820ebc3c8412f825e15ec2b4c2010b11159e06787f8825b0a4c09643818ae223642b6433f8506235a097c12f076e15bc1008584825f043c15682a9055604bc2b4856f067e1bdc28780dd01be03841c085670ae620342b84569812615ba097c283052604bc04988f708b204b406e80df0b02160c2b4880d891a2232097c2930506239409747fd8866239a194c433065119963328095012217d2332c6650126174a3fdc123139203623d3c403079913e622681e484ff091412388b4823709fc05e880d0235035648082cd017615444b084f8803f007c4d880d48edf0ddc1b9876e846f08dc1bc87a68f270814453427384e6207a3bac76f0eea0dcc3b9448387c610a41e6413f827e120a3afc13f1085095e09f82568e7304fc39c475b827e24ba3a0c13f1315113609f844c8e2f04fc4704711827e240a37ac13f1195169609f8832855f04fc15743cd827e0f32006c13f0019060637a8181030e1d022bcc14f0a15092607e82488173084405c43ed87da089a1cfc3ad06360e7a114c2290aa9158e3af80ff0e2d04761d5811c87ef044c4ac402b80560fda0a2c14513e1155e00c83f0895f007c3c9414987b205221e5c3dd11010f0e34e85a4845f10ec3ad421384f624420f4c11103d1070e13c87108287084c232413f845e158c0a1813f078615e41e584c30aa6239c21881c28797050c09f87cf00da07021e1c22f0ac60f2c1e18143027e155c3fd87fc845f158c2578119045d12be1e583c3095e1ff40a1813f0ff70704042843e8eff0eb44e3470d8efe05ec0c3870c845708ac13245758532097a2adc46711b908be2ba8138845b08bc469822c895f08042ad44a5850623fc2524271895e09c441342a58ff60a92482c39108fe126a2bac1130ae9237605d87f890d30c440ce830e8aeb050c0a282a304f9159615288690939158e2b2857503f6158a385c1830e1515960fb82010ac9227647189a68f8f049c09c4789871a2372257c7c70aa612bc44e442f885e1be40558728831b24143c4818d0e09022600380010111250e4c186e8825b239409648d9857e13e2403c3af00e204821c0c4a107520e021a1c3b305b20d0a34ec6a30d260a0c09b85df05261a7228dc3dd0a35120e244848307991a7646b84f112861a7228cc36d11b20da225bc4c70a921ba440384a482c70a0440689788187) (q (ReplayFast.packedGroup 6 0xdba040c27b010104d635b81350b6e04dc2f886dd0aa20cfa09ac6dd026a226436c82ab09e60cfc40585f10cd21a6a09ac6db0a0a17c4151839105021b744d583b1011e07dc3218135095a11f429d8467054a1a6c4ca8915051e254c071843f024213d44a1806d098202ec2a2824d0c390a9608981db03e2198209ac6db0dba07dc32189ab011e14142f882a3022612a415280dd01c604d434d81db0a5610ec130803f09dd0a9636d86dd03ee190c4d5808f0a0a17c40898391128602ec3f5847f0d36141c0ed84670cc20a44152455189e2133449e86d68a1f023c06085be8a0f05544a888f0830b0d341aa80d8825b0a0c19f812d030a13ca25bc65f03e21ab225ac0bd0ae61ba21c5c795071614da251c5930402165a229c3dd08a5127e1308798891f1bfc3b981050ead0e662ca84350b710d0e2cb85070b6d085e07080e30bbd06161cc886682e3127c25141638532123c0b8408f8d0e1ad42ec85790cf20a340b186850722023c3368265042e0a3c071847f09ea233c2b284c102ba103c0848049030a069c305408f91321a0c0b1868503ee18ac25a850f03e207f4326860b136a189c0a68681088e023c06a83430cf912d61d884c70a9212dc438894111ce0e84036895b0cfd058e35a85d90cf20a0c0b186831006154425a897b0af1058e33c86b50bb219a4336828f026e058c2cf4579826e167a0b1c7a102c615e427946b58cf21a1c19f84f1099a24f4340457985561a0a0b6c5b300e21ae20a7c90d05c60c3a0a6c9b50e16053414c81a90222214c4da8627089a1ad4437814f0af20f6c0b6414d936a189c0b381a900c202244d9887311d21d7c0a6845507b6068a385c1a91386206a310c4cf125917e619c88fa891312343f0434589122532095c3450255176e1ed84548baf1ffc2f645af895206cc09f45258a4a175c23485da8a4b11ac2fc42b99312119c15c85250f9914a62d7852912c61c2a306c60d0c4211ac304460d88d211b4306480d90da0f8c0e047ff8bc6179424c85ca8ff710d421986348fc303cc1c3416b829605ac19c850a8f9f07dc10085cc8f3b0804323c1f70c8d1b8637081448f2726d40b3825684e706f413945d1937618d22b9c5730991025604a85d0876b133c1da475b88921f9a190c3210e5f02f406085ac8ac312a41c342178cf21e84336421587521e4a0b9c75b02e502de05b8216835701f40d541dd83ba08520f3c7fb01ad06f613b81e6822b04542b041b9837206f439741b983721e72215c43908551eae31a84330c7d102620484e08efb1df43f583750fc1057e0dd87bc81cb03940af4799841621f235dc1170d7505c60b8843a8f230e1c1c183a701ba0b5c18c86f68f1f10cc451460183ee18023c0c77b06f21f72391c34d02260e9c18e87228eb707744a2891a808b0114177406b835e01aa3a2c34d1335118e020885a88170f1c4d0421788c6085a177c2ef0a2a24220afc47f02be102c24e42e9863a0ba2391c2cb05920ba2296c511019202d41b642a9854625f44a782a9091a03c421d82610a5906ae0d5806a8e27005c44145af8e4214a62d7870a897b1c8c4e982f90e3d12e6012826681ef011407b439b81c602f41c8892708fe0ecc294839b09790e2e13784b884bf0c7c00641d784fa075c12f43498406247a061c3490716030a25bc28d096d1c1e4e6889a85cf1c1c173470f8e2212b2385c7d50fc60c04391462984d618a4134470793de1c1a2aec2990ab91c1e202883b03c91c0e18b840106211b9e08885768a531b9c1a5439b873614a235ac1110aee084435a46e7817a260a371c75b02491b8607180e10bb91b2623382048d8f080437146c184c225b214ac0e3120a11fc14a846712ba08e22b6c9d90dc905560a588f103560a741058113126e055c0aa87110e8224242b6832e8d7706bc31446b58ad61c5c313469182961432318c0e3049910ae21b86ca836310ac0d882de8c530a6443541b18362078a0a8c1510019141e21b8798873f0e7c0e881cf0e8910b621682de88df10cc21b8630885b10b413e439f8f5607343a8423786ee08da142c4a1073d07b631481ec840b0a14102438d871a11ba125c24b106d0c2618485068cef00d4460462783521e02152c2810549174e14882930ba50c8605f867483db07b432d81fb0c4d07b60f981ed0c7906ce19081b28c5308040f881f70c51086e10d83a68cd303c4406466388020e0a32cc24106a6015226fc9cb09bd07164598085038908fe0d4823e8c9321fc4644303835a24a210ac1a9137206a42118169089a085418145f988da17e231dc2e107fe0e22311c31506220f7c43245738982042a054c74701521c521c0c0f10ae5015e1a683530482015a1a9c01d00320daa120c0370076216a0a1c353028502e61f1812301d602e20a1c4870285002e0d3819f07c2152a004c30104810016005800500120e0230bc72101561cca302c1a910be206a293c3bd0a4d17ce08a884a8bd3022445f45c1806a1c1a113c04b044d025604a85f2844f1c4c385870281ff1d8439080ff0ef5060e38781830e4507160e08227038a0f9c0e0421b936e09f2102c205017a086a2d7c30505fe1c72048c5af012217922d7c093012a173a2c4c30f003a0c522c3c40907fe0c522bec4a90af915be239856e8b0b0d341c180451119160e10081f103fa18122c0c4010711) (ReplayFast.packedGroup 6 0x25f404b809910b603ac17687390e2e03444644373854a044c0b98373046e0d2c4d581db0c0d0dce10082a5022605cc11b81a9026e16444d5851f011d0d2e09b83238b1e07fc2d841c58efa1e041bb83730ef105ce0b9832304d209d43a1850682e708dc15282a1035222b409e897712fe19dc4a381730a62231c00e895f0392098c29184fb038a0d2c4648263088a1f020e2c2a5038a08dc0d482a1027a251c456897f003a25dc29886770392148c4864123824604020e2c05b06460714134827500c2094413484e90201071602d8237054a06a421081c502720a541394333810a04e20e2c1c5010a09d20e8c1d1040207f42e4432384d202a20e8c1d10bd50bc630981ff0d7906ae1a6885b03560e9a16dc5b1055f07cc2cc42a58b060bc211bc23703eb07f40ff81f50c7908de11b81fb040217fa11bc6010c3107460ff85c6839f19d40fe8608839b073410081fd0c3d073636181ff0c2905fe01d88c082fb080409a417b82f607440e6876c82f71cf40e7873e82ef1dd40bb87b506f21f220bbc375054904f640a88ac80ab0154189412f8bce08042fb405d8a3e09844914011861e1f8c139841300221ea420384570fca109c02e83d7055e1efa02ec6ef02ee1f0a008c7dd00660c3c3f1805d00520f4409784db08ae00443f2873307ca0ccc22a405d8fc609cc25487eb0f86017424987e8825f140405183fb05ba04f43f3812f0fc605fc19184a9027711fc3f5412f827a1f9c28083fb05ba05ec1fe83fb014604ec19181610396114445084250fca0f54097848102bb12a43f5413d8a020fec16e837105b6057405182d706fe11240bc817d02fe04f439087e3046a230c41c87eb046e1dea1bfc03307ea028c280816108920b6a1bdc3170fc50d2e23387f90c190bc617881ef03e6180a178c1ef0c310596178816486030bc440242dd85e20b7216dc2f105b5047e180811e85ff0bfc08f4345872e047a19fc38f023d0bee17d811e85f30be408f42f785ee047a17ac2f5023d0bce179811e860b0c1408f43178822047a16cc84505b109e61d6878e837b09e40de431586fe0eea0ebc29903ad077615081dc8363019c0d840b1804602c42aa42bd8726047a0c7c57f0b61050e21683a6809b013408f40eb81d61442046c143090e023445a831f01e5009e013818f081a0af418a83170e8602a218bc027031e103415e8506862b009c0c7840d057a09d20f7c1fd03fe07bc32d41038c7622ea080c48f0ac6040408186fa830f14ac18940098206061c004877681ff03fc18a8101020a1c0218ac7610eb2040c37e43138a520c5c08f42d9813613840f0429f85b2047a14ac29f108a11ac17382ed12e902f61a580bd0f1909d638a80ab0e61013e027811e84e70c54239811e84bf0c4c13a811e84070e541c541ab80ce134a08fc2030d4e047c273825f04e60e04355411f8406097c2cb86ad0d5e138c31985930d4a0a5412f859704061abc14683b1023e02ec13986ab12f21aa41a6836b02721c8c08981ab00ce214214ac20304e61aac357825f0b2e131426184cd0aa624b42f0811310220b34236866f08ce21443a280ef0a5a0ca2139c27304be165c10186af051a210426185530ffa1ab2139c20304be165c3578391052a038c27389ab0cde1ab40fd8633045a09ca14ac20304be11b410186a504061abc12f85970d5a26ac33783910d4e0ecc271863304e608b40a584e708fe250c29d80bb08ce0db41a3834f06f605ac28e84ff0ca2136429b829484e7080c356860f00b6108402584130e4d034e4d980d284bf080c356825f03f618ca12fc2030d4e12ac1da86ad04be12b419f8111026e021445985e105fa0c7c23184490ca215dc2308345028a09cc1c880e1013a00f43bd4345868a17e2231c2030fce1d441ca8391013a00f435484630d550ed619f82030d4e097c088844709521ab40fd8633026e021445985e105fa0edc18c83a106821e4428983b502890cfe10186a701260cfa12fc20304be1ab219fc1370bc1097e10186a50d5e04dc2f0810f075a128412f81110d4e024c1db831b067e12dc42483a7068e0a141dc84cf0a8e26a448544b7808200f425b8549828a0e44070877a896f0edc0878389070a12341a384e70c420a1219fc2030e9e1d2c1ca83910d5205140e9c34d03a50aae35d852e84bf080c35284330d5d080e10084b7040606dc40c40ef8226214407480ef0e8a097a101c20305560804369833f09e2133449e86cc855708042f742038226072c09b85971032169c10182010b3d080e2cb84e704021e84279854909e20f3c14786d30f8a0fdc15582030f2d169e10089ab0da508b6130822c8b3f190404781db0cbd0aae36886cf05561b4a1c5c4690716126a2cbc5970b4d0e061c081388b2f08042da44e78d12080434b446d8b4e1aa444c86ae80ab015402d803b061d0d2648283490f2d01ce039808e80d301a413e420588ce139c102432b86360caa235c845108d01ce235846d0dc901be03985d100de16a2190c3210e5e16722cac9e9004a1fe2287c08f017a143a2c9c6af1346169a2bcc1f30402195a2b9c7870ed2040c382407380e201cc251456584c21bca2a8c1d3038d14ae20e87030841141e3b8871502061ee2277c43d05820cea25ec13f107911ce25e89d3060a0bec3ef42a58ede1eda13dc29d0e1d093621f847307ca)))) (q (q (ReplayFast.packedGroup 6 0xc1c1f083cd00430c743fa8021066d01660bc85210626009c3c1404f80b2013c0bc805b062501660bc8401083e0f84299883b13ad013e0bc88ab02f200ec41d804f030500ee01d805883332304189418b833a09aa086c345021905f6188817c830b0ad40574177880209d20b7c3c9137905ae1e0899882d3149c489844282c31684346869506ae1a2a000c313000209ca0a9c0ab0625052638a81050f7104f62d185bd0b5620842dd402387b2008c0a44123842e1a8406f85fa812b15d404a40ad857613740a4400784d610ec134400386d60d4c056800c800300040e5884c8003048c121834d02c20e9c003826709720004001412385d6094c4f682cf077a23bc13940f7867e0a7c3ee404781ee011a08bc4a9116904060e4816a810f021c0458063066903de07b87d505e61f7a07bc04705f20bfc3e840b982a600240d240b7919a06ca001c2b102c2000c1e240af822e205a055c2750312198a04ec73701561c9203fc2750312160203dc4950ea5011e3e987dd05ea1f8a021c94f124a09ea012c2a102b9003e1fe889f0fea1142005c111026e06a4007809d00162614012812507c6157413180f90245009603d800b804a003c005816f04c6010c023809d0222051403f8176804b002c01c8043001e05bc1318137004a049204ec00f001604dc04e8125138a2794057816f0086098c01240af87c602e41aa81ce813b002c03d8001008e010c0c2838480f701ec1f1800f0352181406681e680f702bc3734025916e0402007c00b02ce04dc08882a10aee02dc125800f024a00940de81e9008220c2012c1e910b9003e00781110aee0a84005816902ce06a42f988a907c61c2c42e400f822215dc005816703ba22cc454885c8017002c00781728017003c1328025035204dc088800b1166040407c82a1043606c40f0400b801e099401281a7001600242b58137116e206c09b88b7001e06a408882a10aee01ec2f98225087e036415f835c8017003c13280250352002c15081e2808304441c28041074d02662f184330bd501fe4548576804b003c0d48137004a0a8409e4025835204dc012881b131e01fa012c09d001e009428680850bb60682012c09d01320514007802501ee13dc25481c481ef066404e856b013205140078025035204dc08880510a2a01fc0ef885509be05da04ec56b013206a409b81e5131e04940e08199033600d404e852f113621240888363074e0d941878409057102660078025026e044404c8019030a0e141c3803b09520e9c42481e48133049409b898f035201fe15081e0804b04dc04c8969015a215409281e903c9003e00788b3029a09ac0928079138a0094079857a804b003c0888137138a22cc0a6826b0aee06a414c802504b604044bf84a903d5009610883f101ee093c42e844f0c4609d4139402389ba0c02007c11103520a64429800f029a26d4211844c801f06a414c8235026e06dc135829500060004066807f0046006401281c7001e10f404e825703d5003e222826b0a4e148c0c5860d0f461e2c3d8871b0f960fcc0074295852a0214302429584d60a5412d84a910490a5614a842110ea02b42ab8137116e06a415280f704e50a5643a80ad0aae04dc45b829903520a941ad829503d50a9608881850aaa154214ac13701ee188a13ac4210012106a0e5c0010a1106ee33b81c0837302ac3954041808221220cfc56b02d20032030c06700c20cda0cac1f1040219aa0b5c1b913c205aa0c4c4210012208a0b0c6ef0de20c14375415f8ac2253a0aec2ad001210820a3c29711f9050e45f89ea823f1084004854a814701a40a14031832e078a016c34d055500261ef8419006220ec0cb8009005900c61f0802900120f7c1ed8419077a05e40cf88010062136c051815d028e05e401884db0146047a0aec3bd100223140e5811f823e1e7a0a3c1cb0b820e7a08fc1610f6500c63d7815f0dd900b63d787b305ee1c52015c88508b500261f0819d07be0624014819507b610640bc8009068a1c82004c00902fa047c3d487e5028e136c051802b0fce112c3a5802d07f20572004c17d0fa61f5c38e87a5028e06ec26d80a300561f642258749005a0fe415e87db006200220bec17d0fa61c7417d87d082fb05f408f82f70fb905f638f82f30e4105ae0be8634800f0ef40b58007108d092618981d586760cdc2148440839f03f4124838480d301a41d341898052213c00a871c82d70efc16482de82c70d0c251843707310436026810880f70f243b58936808b01142ad82ee80d70afc063830f062600ec029807b001a218c033806a81d70c7422040b58352245c0b540b183aa0fa204cc0b512d1025e0b181fd026e0c8c13a889902c607f41528173022609d411b8137012e16b41d881db0abe073a04bc2a5046e06a413a816302e6025c14a809901e2216a04cc173054a0bc402d804b026e07f40a2833f05ce16ac25a8672812f058c02582a5026e05cc086897d01e2223404b809901a209ac46380b101d615cc4f4818907961c62086c27502c612840ff81fd0226051417683b3069604341d880d5026a01c44b8831b098a132c26183b9082a154c1a3832b059a0e9c15b846713b50bc608981da85db07f417842e7853e0b9c38f427582c607fc0fe86ca82c70dcc30d820106e61892075c2c7057e21cc13a40d18c921fe204bc0f102c6) (q (ReplayFast.packedGroup 6 0x104254807b077e231408a800b02ea08640ab802901ea1d2c3aa8395092e00543a683df0e9103d609389cd01ea0184171880c8083049c4a78105014221544e680f510ba01041be82d5131e040440a4105804e024c3a5887b072a246432b405f8402009c049805f010a13bc2be807b095a2174099874b10f60e5432b407b804e024c09380ab01420d843a5875508ea01ea055c1111296002a02fc201004e024c09381fb0c720e543a58855011a03d4153862c807f07ec31f403d804e024c3a5837b02660572009c0770086044442880270126004c16381d3007a1d2c01f8367019e1d4c24a87470eaa1234132403d824e2154424803d035500fe3a5873b020a1be43a38069033a14f2009c07700860d34088885106b2049c1b488c9116e033c100802701261e140b789c105be1ca43a7874900be004c19383d302ca1ae427e8435007d01de0888851024e0c7c03b82bf131a264c45b85a5019e0cec445858480ef0d340888151015601da075c7fb0d7101e60b184430fc9009e01380790c8a07dc35e4079804e08040fd8636804f1f1c03c811103421af414982831126116446b81450dbe13cc1f788510632009c0058175019e235448380eb119201b41d68568804f1af414981a108b21b7c14188d709e213344498145069a049c3328027028e03740af869c80f306940ba800b0dce0a8449a820100f103ae14984590daa1a642b380df08ce04b203cc1110352002c48b812701d605cc348814b11ea01e40df83e30bb6067c4bb81a281d705fc07541a5840207cc32a41a18d8e1afa0c7c21f024902de05b82da830306040c74199826a1ae431a85a90ff60a2a0cbc693134616820c7c135085618f205bc201031d00060c9834d00020b8c1e680b7001903c60788144831b0a3c403418b8cd2003a07bc0a1133903c619f804d06e203c407b4061838a01820c3c111063a0e9a0c2c2e3006e05f204ac82b0129060621b87aa82ff02140804175822205d20bcc06d0d2105d60ed800a82b721e4202801082b31fc43f784930fe50006170840100ae00020a9c051046d05461a6805702a501de164834d10a2015c05788b1063a09cc48384bd0b0a01da0a7c9870271003e007829d057e08bc256855904f6122c22e833907ba0aca007c8df057e04ac09c804508be0c3c00781db0136062c4d783dd0f2504ae042890706ba002c205816f08a102c61a689090afa234422940838162146c079407d810601f400686f5127504a62be88ae82431294407812109e6119c218806d098e24e42a2408d891a02343a1893b10dd02364a789cd014204a422688df011904a616084ef00b20922091c3b702550406348800a81970cec0804003806e000a05ac2990195008e15080b4802b005401140f3861e011a065c1670d82098410586bb019603ca083c0bf020d03f6101826d0f2903e610082ae81e313dc39040eb800e184a072c13901fe033c132850681c3103c4b28417053a0a8415186110d16194c07285e2815311bc35184390c5d026e1b4836f06a2269204ac849074d01de15f85a5108e102c1b64069869a1962027c27702260d3403486f48097014c028800c80870d340268345062e015c055872680370a0400d403f897601da00ec01d130d00ee015805b008e00240cb819d0076208c12d403b828a0cfc02d8047033a03e43b9814501c2038c2ee82010245009e46b8293025100660bc800702d60f0400c803b030e009c16185350a8603f4003820f078e05e40218159009600fc054404384d208a444a823f0746119201dc01902f2001c0b5818d04d609a4122820f048e00ec46f81d713a100ee003802186c2156200cc019000e0f040bc8187058605ac3c1826907920f1c010836100850086135827304d206a431482990d760e940a882d88033001c1e08179030e05ac29a8226800f05e401d801901d6117c0be827307be0b0c311841d11b600842c3809b04d2053c29a8709000e013c0508181072a0252003c2690536001c3a080e701e206120a7c269104a03f414d88f10426001a07ec0a1066610ba075c01900761cb4139409b82f209ac0ad870c809705e412f81750319008600c804b0e29006e14686ca8033006c0f7401780320b0c00b8589123a22cc075833a8037006c00e817900b627944bf82c109f1006e0bc885700760c3c4f38237003600841ed850a8043006c226822f0f4e06a40dd81e48037006c1f08021079a0ff4201897f03c901861c4814480b301843fb404f83ca0a640f18277035e204c268403b809e026c160817f0076060c0fa403b809e026c0bc803b02fe066402c840d044d026e0bc804f02fe066402c809b080a103427d8179066e0c741de827b04d1026e027817f066e0cec0bc819900b2120c04d8337063e05e4486814f09f609a413582a90dc604e204dc33702f2026c07e827f129e12a415c419988020c1c291833a82ff07d402c8179010601f40cc817f08020ce447581a10136122407e41a191d614cc0d0807d010605e424482690e1906860428045027105fe0bc817f06260666027808300fa05e401d83070662054402c809b0f360e440a2415185c605420c1c3cd0672277202cc1790332013c0c1805902f214d41f68543043a22cc09c83f703dd06660bc804f030606641728531062506660278179030600841e683e70676053c0cc41838802) (ReplayFast.packedGroup 6 0x3f2015c39101fe222430b401b83f6172a008c013012e0742003c01b0402004c00880070bda044c019801b023200ac35f8035069a19a4428803f00ce010c4468561009605b4000826501a20944398404b8cd2264c4c6822b0161010e009803f000e04c42f6403f8026046400385ed002200ac35f80350cd20cbc074803f1326263407784af134a08ac052403f8026001c2f6802b0066004435f80350cd21a541a681190d7200041d7867b040a146201ac0130036001c36280bf072a0eac2f68113006604640f980970cba00d40b686b9029a047434a84cb094e105433d88a3029626fa01ac02301ae1d82015c0070066006c01581a903e61972015c145000e00d401586c4806b004c1c880070bda044c061867b0a3e1a543c480e308fe09b4083402b8026001c35f85ed008a05141c882a30022044c019802b001e0afc34a830f073611fc4b2867b09221faa015c013000e1afc2f68045028a0e441518113023205b435c802b0cf6147c13e8695041a038c3bd80fb01121cca015c3af139e02f42658049082a0cac15b817c8023004c00385ed009e006a003c0130036268c00385e3009e004c0198007003622644d186b30bc626ac3388001028a0e441518113002212a401582770922149c1ff815a8057004c35885e307ee1d6c3294011802600cc003801b1132268c35985e3135619c40008145072201141518113121200ac4ef80e1002100ae0098033000e006c44c89a30d66178c4d58671000205141c88119041604ec0b040018546044c1a6866903a602040518917041a00d416382c50056000201ac34d06d608944f4402b8226214416382c5065216bc37a4007806600ac06a8035028a001c1c889ab113219d4207803f029608b4347847f093a238c29c40078026006c44c80d5025e0a8c08989ab0cea012c30a800707820f1c1e4881d08a209ec021404b8026226406a812f028a0e444d58675029608b434780e308fe250c29d80bb08ce08cc3d681c3063e01140258272806b004c00d8899005603540978113135619d401982a9006a010c01185788087185413484130f7500d6009812f006a00fe30a816b000d00d615189650226008c00480050afa01f44848361030500ae009801b11320d141bd811f031200ac0218909025d00ae00982750806062408f804d068a1c84012890913a202842e7802b0dc205ea019c013003604640198035007e268c27181990b960354027c34500ae0dea01fc01b006600fa01ac01b03f600cc31c88990c7d00ce100801a804f0afc4c8899302720dbc475814508ce15041c8849b084e24fa00dc0270066006c323897b0986154c479805e8067009c36188990d95006e01381190036023c22280d700e6143c4d586e5072a1d9a00dc033004e006c0e6897b072a02fc261810b0aa623cc312401b804e006c009897b0986154c47985fd0226131c27987a1032a1a8c011814c8037006c37283b1045a1a7c147812112a500ce009801b004e12fc2638979108204bc36186e5026a044c0f881fd1356199c30f808f00461e72013c035023204e40198027009e023c4d581f70c96025c0ca818b0299013e01a8119027219a40a28391009d017e0fb864a809f025c020c2610f7100d608c8139004e00d402081351282130c2a9804f0d461dfc0f884310152193c4148096809f009c020818d0269010601a88df023204e4019802705020afc020895309ea1304258804f028a0d344288745015e15bc174404f924e241405d846706dd010601980d50d4500d60198027011e26ac01a82bf0d460a3c4b7811b09e601b427286c906b900d6013808f135604d44a084c709e61e84351403382320d140268035026a01c40194035823204e401a804f008213dc0238057823e0624484404f823204e401a82cb029e0106151804502ba09ca01ac34d02a202bc39140338e6617a43904027804e0d14026802d01e21af2016c0570e41009e01380d50d95009e3658027028a04d403883af12e2132c26184150aa60b34233802d01760dbc15b832b0d7900b64b884c9098226ac04780750c7a0e4408c810b124e18641168196804f004c09a85eb02260d341d380270986154c36581d30546036c4d582cd0c7a023c23387f90b2a0324194804f0dea088c03181c6804f25c436540138a0a004c3e34015862e0d140ae87e28027004c0a28127072215244f1802701261d2a009c111004e024c1db810f06e2004c00a835910a201dc18c8135005a0f0c14b886101be135c26a84cd099e1bdc25984c109d613c416b8341021a064c1fa847d047608e4019826f0412081c16e89530a061b2c1448284805b009c049848d129e22340c9844701ba0b5c0914015802600b400a80410d8600d40f881750ccd01060138093008100560168013004e024c1db83c310c21334278801500830e543a540358c8e1b0a016c013024e273442a80a1005a00d44a781d9007a0364039844501fe1d0c04e403d8222147a01ac127078613a406f870101fe22dc0dc402d802604cc09380a10222263c3fb81af005a0f0c27480df0ee2063c132402d824e02844c78815020200d404a87f70e0e023401680b50886023c03984450ec61fb4060856c802b1b0c40586e48027004c00a834500790056100802700be00542218041072a1f940c080ea80831b1431c84990d6500560138093036e))) (q (q (ReplayFast.packedGroup 5 0x52c0a083030499007e1008013000e163400a801f026a008446a87ce8043004c003858d0f9e004c010401f8026001c2c681f70b9a007c010c00b0ae1007e00980070b1a17f40fb85cd075a0054067801f07860a3c252880b08ce13c427a8567079e1304258814507220d24318814b0b91007e0098015000e163406781f70b9a159400840158026001c00a812f00460084100858d0bfa007c088845903ee082c2e985770b99008600980150bd617b401085e3025e11a404c89730a9e10542a684b10046001c2c583a9072a05c4490831708fa00a405d812500da09e42f24029802617b4234809912e6153c20a854d0a2e178c1d4880906be05141ce8347065a0e0c1c385d700da0b8c0408125007a20d2011c013004200540978395000e111429280230bda162c2ea809907520a1c0608215071a05c43ca85dd028a103c23e81590bae149c00588a1129d008e00982010bfa09c40474021802600540108525088a04bc1ca87e88043004c00a80070042162c100858c8043008408888b9010a22cc062802309de00bc0bf82a111f600a44b38055025208f2017c013002a04bc1ca80a1014d00a6055885c8047004c459808502220054097800700460bf42fa801f07420c7c24480f08043004c00a80070042128c2c581f90b1900860098015025e001c010801f0037004c3e7801a8047004c0978395009a0dec0bb82d30e4200ec22d807e8043004c00a812f072a0084011804d0e41008e0098015025e0e540108019007a00a4130802f00460952017c065130100a600980150b9217140fc85c6804700f413080b9005e1c4418a81868043082c45c803d053a0084011803707e20984014802f0462123443b402982ce07b2011c29d007a082c0888023130a0984360849f04b206440da8485091a20bc041805c80470144008402188b6050c02d80390d81007e00985fd0bd620841e14015826e005400384a303f6001c0fb85b0802b005400381370226007c2df85c308b209c44108291011e0f0c0ed859a803f080400ac01f000e04dc08985b10b5a16cc1ca8469002a16ac15187e9088a24c415487b904d2088401189df0eb6166200ac137000e16b41ca85b30b62007c0a28033071a0a6c00a859d041616b42d98469064a06dc08981550aee00a401087e9015a0fa43e9401f800e04dc00f8035007e20841008097016e05341e1401f800e04dc2d885ad0b5216cc1ca843308d225cc2a7841503fe163c00f80430642159409e82af02f209e2021c5ad0b6611a42d885a908661d9c4488764803f16c40ff858f01ae007c34880f8807f08042df40358402170a019c0070b5a16cc2d0847f01c6) (ReplayFast.packedGroup 4 0xafc089834d10a226344c980af063a08ac0018131111a216c4ea8103027e0b8c241856f07d6027c19d850b09d9000e1a680af065e03bc00184af0149000600a80110016001c0008145008a0e443dc807904ca09a40a58869058a001421f850b016d001613282690546044c4ca81ad126e2424030821f0166088422a80890a89000600a801100160a8c089834d10a2074c000826500260204006806900a6005c4d28479000a045408b803102de1efa00bc8c901a20c240c94013800e058c3de4001802a004400580010116001c0b184a30226074c39a81f700dd00460058011009a0d1439082a302ba0074487804705a209744844011809a0d140168014801b002c13281490a0e1d7409880d30149002e0098007003e162c08880150016004415f800d07220514428834d11920c7c06685a50912061412080e4801b004c00a800b0022007c003858b057e17ac00688ed0fc60164209874b0b8e01ac048400d8026007c00a800b000e162c008800d0032171c00b808502fe03da00bc013003e006c2f5400d8026179415f80c700b214cc00b874b0fba024419e89970fce003409581528023007c1a2804d002617ac1bd8721004a1c1c048874a8017004c003801f0b1604442f580150bae23e400881f30b9e002c2bb81a9054224d408080cf11ea)) (q (ReplayFast.packedGroup 3 0x54000866900060514098802a801f002c00a80010cd201140be800f001600540008669008a243c002400f801600540008669008a000c0a28391000e04c403c806101e612a4245841d136a02da006c48508e1002604d89a508ee0d3c1b5400581e605f400483dd118e0dba001c015001600043348011001e000c02282bf08be03cc38981d48007002c0088015000219a40a28391057e0cbc07688bd01ce000c2ab80411349000e000800b065e03b406e8015002219a400782bf028a0e44013853f08f6042402488bc8003005400580110002000c15f800504d201144344005801600540088001000605141c887b88007) (ReplayFast.packedGroup 2 0x1604dc00a8011001e002c0008669028a0e44003800313020cbc07680e70546044c0098965061a0c2c0028009083a082c00681690336014c48980870195004e1978669008a01e42c4801707e1003e001801500160004334814507220044003800f058e004c4bf8079002f053405b40138016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14270 : (runProg 6 (evenMask 217) (s14270,get4 s14270 0) p14270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h60 h64 h72 h76 h80 h94 h103 h112 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have good : Claims4 f s14270 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u24 (R u8 Z1221 8) 24),(R u113 Z2604 113),(R Z5323 u120 120)⟩,⟨Z291,(R u29 Z1503 29),Z3015,(R (R Z5628 u103 103) u120 120)⟩,⟨(R u12 Z569 12),Z1833,Z3642,(R (R Z6771 u40 40) u104 104)⟩,⟨(R u24 Z995 24),Z2235,(R Z4623 u103 103),(R (R Z7493 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z67 65),Z1337,(R (R Z2679 u120 120) u124 124),(R Z5401 u126 126)⟩,⟨(R (R Z350 u72 72) u103 103),(R u127 (R u93 Z1594 93) 127),(R u45 (R u29 Z3115 29) 45),(R Z5694 u120 120)⟩,⟨(R Z695 u16 16),(R u109 Z1917 109),Z3735,(R (R (R Z6856 u40 40) u104 104) u108 108)⟩,⟨(R Z1037 u88 88),(R u109 Z2322 109),(R Z5127 u96 96),(R Z7582 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),Z1389,(R (R Z2782 u120 120) u126 126),(R Z5469 u120 120)⟩,⟨(R u12 Z475 12),Z1750,Z3434,(R Z5732 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2001 u40 40),Z3864,Z7082⟩,⟨(R (R Z1142 u88 88) u94 94),(R u113 Z2508 113),(R Z5179 u120 120),(R (R (R Z7709 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z1441,(R u113 Z2934 113),(R Z5555 u120 120)⟩,⟨(R u12 Z519 12),Z1799,Z3505,(R (R Z5824 u103 103) u120 120)⟩,⟨Z959,Z2170,(R Z4239 u120 120),(R (R (R Z7265 u40 40) u104 104) u108 108)⟩,⟨(R Z1195 u88 88),(R u113 Z2552 113),(R Z5258 u96 96),(R (R Z7774 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1267 29),(R u113 Z2615 113),Z5345⟩,⟨(R Z295 u72 72),(R u29 Z1508 29),(R u127 Z3042 127),(R Z5653 u96 96)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z1848,Z3675,(R Z6799 u108 108)⟩,⟨(R u24 Z1002 24),(R (R Z2240 u108 108) u111 111),(R (R Z4715 u120 120) u126 126),(R Z7516 u28 28)⟩⟩,⟨⟨Z88,Z1348,(R u113 Z2713 113),(R Z5427 u120 120)⟩,⟨(R u24 (R u8 Z359 8) 24),(R u49 (R u1 Z1675 1) 49),(R u128 (R u127 Z3242 127) 128),(R Z5710 u96 96)⟩,⟨(R Z745 u16 16),(R Z1945 u40 40),Z3765,(R (R Z6893 u40 40) u104 104)⟩,⟨(R u93 Z1070 93),(R u45 Z2335 45),(R Z5139 u96 96),(R (R (R Z7605 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z141,Z1396,Z2797,(R Z5495 u120 120)⟩,⟨Z495,Z1755,Z3454,(R (R Z5741 u96 96) u126 126)⟩,⟨Z908,(R u45 Z2084 45),Z3874,(R (R Z7129 u40 40) u104 104)⟩,⟨(R (R Z1147 u88 88) u94 94),(R u113 Z2515 113),(R Z5204 u120 120),(R (R Z7716 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1464 u76 76) u96 96) u124 124),(R u60 Z2958 60),(R Z5573 u120 120)⟩,⟨Z551,(R Z1813 u103 103),Z3572,(R Z5986 u28 28)⟩,⟨Z968,(R (R Z2183 u108 108) u110 110),(R Z4483 u103 103),(R Z7309 u28 28)⟩,⟨(R Z1199 u88 88),(R u113 Z2556 113),(R Z5262 u96 96),(R (R (R Z7800 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1292 93),(R u60 Z2645 60),(R Z5364 u96 96)⟩,⟨(R u8 Z308 8),(R u29 Z1555 29),(R Z3049 u124 124),(R Z5657 u96 96)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z1866 u104 104) u108 108),Z3684,(R Z6811 u108 108)⟩,⟨Z1018,(R u60 (R u12 Z2252 12) 60),(R Z5084 u120 120),(R (R (R Z7539 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1356 u94 94),Z2734,(R Z5452 u126 126)⟩,⟨(R u65 Z441 65),(R u113 (R u65 Z1701 65) 113),Z3333,(R (R Z5717 u96 96) u103 103)⟩,⟨(R u80 Z755 80),Z1957,Z3825,(R (R (R Z6984 u28 28) u40 40) u104 104)⟩,⟨(R u93 Z1083 93),(R u45 Z2339 45),(R (R Z5144 u96 96) u120 120),(R Z7694 u28 28)⟩⟩,⟨⟨Z177,Z1404,(R (R Z2836 u103 103) u120 120),(R Z5532 u96 96)⟩,⟨Z505,Z1761,Z3460,(R Z5775 u120 120)⟩,⟨Z923,(R u109 Z2116 109),Z3878,(R (R Z7148 u40 40) u104 104)⟩,⟨(R u24 Z1158 24),(R u49 Z2526 49),Z5228,(R (R Z7733 u40 40) u104 104)⟩⟩,⟨⟨(R u8 Z262 8),(R u29 Z1473 29),Z2982,(R Z5599 u96 96)⟩,⟨Z557,Z1818,Z3614,(R (R Z6606 u40 40) u104 104)⟩,⟨Z980,Z2189,(R Z4527 u96 96),(R (R (R Z7345 u28 28) u40 40) u104 104)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u49 Z2578 49),(R Z5281 u120 120),(R Z7818 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1307,Z2670,(R (R Z5369 u96 96) u120 120)⟩,⟨Z343,(R u93 Z1590 93),(R u60 Z3066 60),(R Z5672 u103 103)⟩,⟨Z671,Z1871,Z3715,(R Z6833 u28 28)⟩,⟨Z1029,(R u45 Z2297 45),(R Z5104 u96 96),(R (R Z7544 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1383 u28 28),Z2754,(R Z5457 u96 96)⟩,⟨Z455,Z1733,Z3341,(R (R Z5723 u96 96) u126 126)⟩,⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z1974 u104 104) u110 110),Z3859,(R Z7017 u108 108)⟩,⟨(R u24 Z1107 24),(R u49 Z2491 49),(R Z5163 u126 126),(R (R (R (R Z7705 u28 28) u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R Z191 u76 76),Z1409,(R u113 Z2921 113),(R Z5536 u96 96)⟩,⟨(R Z509 u76 76),Z1770,Z3467,(R Z5798 u120 120)⟩,⟨Z932,Z2136,(R Z4147 u96 96),(R (R Z7180 u40 40) u104 104)⟩,⟨Z1190,(R u49 Z2532 49),(R Z5243 u120 120),(R (R Z7744 u40 40) u104 104)⟩⟩,⟨⟨Z281,(R u93 Z1494 93),(R (R Z2995 u124 124) u126 126),(R (R Z5604 u96 96) u120 120)⟩,⟨(R Z561 u76 76),Z1826,Z3620,(R (R Z6740 u40 40) u104 104)⟩,⟨Z989,Z2209,(R (R Z4546 u96 96) u126 126),(R (R Z7362 u40 40) u104 104)⟩,⟨(R u24 Z1216 24),(R u49 Z2590 49),(R Z5296 u126 126),(R u24 Z1216 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1254,(R u113 Z2605 113),(R Z5329 u96 96)⟩,⟨Z292,(R u29 Z1504 29),(R u127 Z3037 127),(R Z5634 u120 120)⟩,⟨(R u12 Z574 12),Z1834,Z3644,Z6793⟩,⟨(R u24 Z996 24),(R (R Z2236 u108 108) u111 111),(R Z4627 u103 103),(R Z7494 u108 108)⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R (R Z2680 u120 120) u124 124),(R Z5404 u120 120)⟩,⟨(R (R Z351 u72 72) u103 103),(R u127 (R u93 Z1595 93) 127),(R Z3179 u64 64),(R (R Z5703 u120 120) u126 126)⟩,⟨(R u80 Z708 80),(R Z1920 u103 103),Z3741,(R (R Z6857 u40 40) u104 104)⟩,⟨(R Z1038 u88 88),(R u109 Z2324 109),(R Z5130 u103 103),(R Z7585 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),Z1391,(R (R Z2784 u120 120) u126 126),(R Z5477 u120 120)⟩,⟨Z478,Z1751,Z3437,(R (R Z5734 u96 96) u120 120)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2002 u40 40),Z3866,(R (R Z7087 u40 40) u104 104)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u113 Z2510 113),(R (R Z5188 u120 120) u126 126),(R (R (R Z7710 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1460 u76 76) u96 96),(R u113 Z2939 113),(R Z5559 u103 103)⟩,⟨(R u12 Z522 12),Z1800,Z3506,(R (R (R Z5833 u103 103) u120 120) u126 126)⟩,⟨Z960,Z2171,(R Z4326 u96 96),(R (R Z7269 u40 40) u104 104)⟩,⟨(R Z1196 u88 88),(R u113 Z2553 113),(R Z5259 u96 96),(R (R (R Z7797 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1281 93),(R u113 Z2616 113),(R Z5348 u120 120)⟩,⟨(R Z297 u72 72),(R u29 Z1509 29),(R u127 Z3043 127),(R Z5654 u96 96)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z1854,Z3677,Z6800⟩,⟨Z1005,(R u60 Z2245 60),(R Z5062 u96 96),(R Z7519 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),Z1349,(R u113 Z2719 113),(R Z5439 u120 120)⟩,⟨(R u24 (R u8 Z365 8) 24),(R u49 (R u1 Z1678 1) 49),(R u128 (R u127 Z3246 127) 128),(R Z5711 u96 96)⟩,⟨(R Z746 u16 16),(R Z1946 u40 40),Z3793,(R (R Z6924 u40 40) u104 104)⟩,⟨(R u93 Z1076 93),(R u45 Z2336 45),(R (R Z5140 u96 96) u103 103),(R (R Z7608 u40 40) u104 104)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z1400,(R Z2809 u63 63),(R (R Z5504 u120 120) u126 126)⟩,⟨Z502,Z1756,Z3455,(R (R (R Z5748 u96 96) u120 120) u126 126)⟩,⟨Z920,Z2107,Z3875,(R (R (R Z7145 u40 40) u104 104) u108 108)⟩,⟨Z1148,(R u113 Z2517 113),(R Z5211 u96 96),(R Z7720 u28 28)⟩⟩,⟨⟨Z244,(R (R (R Z1465 u76 76) u96 96) u124 124),(R u60 Z2959 60),(R (R Z5582 u120 120) u126 126)⟩,⟨Z554,(R Z1814 u103 103),Z3575,(R (R Z5998 u40 40) u104 104)⟩,⟨Z969,(R (R Z2184 u108 108) u110 110),(R Z4515 u96 96),(R (R Z7312 u40 40) u104 104)⟩,⟨Z1200,(R u113 Z2557 113),(R (R Z5264 u96 96) u120 120),(R (R (R Z7801 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1293 93),(R u60 Z2646 60),(R (R Z5365 u96 96) u103 103)⟩,⟨(R u8 Z309 8),(R u29 Z1556 29),(R u60 Z3054 60),(R (R Z5659 u96 96) u120 120)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z1867 u104 104),Z3688,Z6812⟩,⟨Z1023,(R u12 Z2257 12),(R Z5091 u96 96),(R (R Z7540 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1358 u94 94),Z2748,(R Z5454 u96 96)⟩,⟨(R u65 Z446 65),(R u113 (R u65 Z1704 65) 113),Z3335,(R Z5718 u96 96)⟩,⟨(R u80 Z758 80),Z1969,Z3830,(R (R (R Z7009 u40 40) u104 104) u108 108)⟩,⟨(R u93 Z1088 93),(R u45 Z2393 45),(R (R Z5146 u96 96) u126 126),(R (R (R Z7697 u28 28) u40 40) u104 104)⟩⟩,⟨⟨Z183,Z1406,Z2841,(R Z5533 u96 96)⟩,⟨(R Z506 u76 76),Z1762,Z3462,(R (R Z5784 u120 120) u126 126)⟩,⟨Z924,(R u109 Z2121 109),Z3879,(R (R Z7149 u40 40) u104 104)⟩,⟨Z1167,(R u49 Z2528 49),(R Z5231 u120 120),(R (R (R Z7741 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z263 8),(R u93 Z1489 93),Z2992,(R (R Z5600 u96 96) u103 103)⟩,⟨Z558,Z1820,Z3615,(R (R Z6723 u40 40) u104 104)⟩,⟨Z983,Z2197,(R Z4531 u96 96),(R (R Z7346 u28 28) u108 108)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u49 Z2579 49),(R Z5285 u103 103),(R Z7824 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1330 u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z5371 u96 96) u126 126)⟩,⟨(R Z347 u72 72),(R u93 Z1591 93),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z5676 u120 120)⟩,⟨(R Z692 u16 16),(R u45 Z1873 45),Z3716,(R Z6836 u28 28)⟩,⟨Z1031,(R u45 Z2298 45),(R Z5111 u120 120),(R Z7546 u108 108)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1384 u28 28),Z2770,(R Z5458 u96 96)⟩,⟨Z459,Z1735,Z3375,(R (R Z5726 u96 96) u103 103)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z1976 u104 104) u110 110),Z3860,(R (R Z7045 u40 40) u104 104)⟩,⟨(R u24 Z1108 24),(R u49 Z2505 49),(R Z5165 u103 103),(R (R (R Z7706 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z1410,(R u113 Z2927 113),(R (R Z5538 u96 96) u120 120)⟩,⟨(R Z511 u76 76),Z1788,Z3488,(R Z5803 u120 120)⟩,⟨Z933,Z2150,(R Z4174 u120 120),(R (R Z7207 u40 40) u104 104)⟩,⟨Z1192,(R u113 Z2549 113),(R Z5245 u126 126),(R (R Z7746 u40 40) u104 104)⟩⟩,⟨⟨Z282,(R u93 Z1496 93),(R (R Z2998 u124 124) u126 126),(R (R Z5606 u96 96) u126 126)⟩,⟨(R Z562 u76 76),Z1827,Z3633,(R Z6753 u28 28)⟩,⟨(R u24 Z990 24),Z2212,(R (R Z4547 u96 96) u126 126),(R (R (R Z7370 u40 40) u104 104) u108 108)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u49 Z2591 49),(R Z5299 u120 120),(R u24 (R u8 Z1217 8) 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1255 29),(R u113 Z2613 113),(R Z5336 u120 120)⟩,⟨Z293,(R u29 Z1506 29),(R u127 Z3038 127),(R Z5639 u120 120)⟩,⟨(R u12 Z580 12),Z1838,Z3649,(R Z6795 u28 28)⟩,⟨Z999,(R (R Z2237 u108 108) u111 111),(R (R Z4635 u103 103) u120 120),(R (R (R Z7514 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z70 65),Z1343,Z2681,(R (R Z5413 u120 120) u126 126)⟩,⟨(R u8 Z354 8),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3181 u64 64),(R Z5708 u96 96)⟩,⟨(R (R Z722 u94 94) u110 110),Z1924,Z3756,(R (R Z6860 u40 40) u104 104)⟩,⟨Z1039,(R u109 Z2326 109),(R Z5134 u120 120),(R (R Z7589 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R (R Z2786 u120 120) u126 126),(R (R Z5484 u103 103) u120 120)⟩,⟨Z491,Z1752,Z3451,(R (R Z5736 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2003,Z3868,(R (R Z7099 u40 40) u104 104)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2511 113),Z5193,(R (R Z7712 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z2942 u125 125),(R (R Z5562 u103 103) u120 120)⟩,⟨Z531,Z1801,Z3564,(R (R Z5848 u120 120) u126 126)⟩,⟨Z962,Z2172,(R Z4354 u120 120),(R Z7273 u108 108)⟩,⟨(R Z1197 u88 88),(R u113 Z2554 113),(R (R Z5260 u96 96) u103 103),(R (R (R Z7798 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u93 Z1286 93),(R u113 Z2617 113),(R Z5350 u126 126)⟩,⟨(R Z299 u72 72),(R u29 Z1510 29),(R u127 Z3044 127),(R (R Z5655 u96 96) u103 103)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1860,Z3680,(R Z6807 u28 28)⟩,⟨(R u24 Z1008 24),(R u12 Z2246 12),(R Z5069 u120 120),(R (R Z7523 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1354 u94 94),(R u113 Z2726 113),(R Z5443 u96 96)⟩,⟨(R u65 Z434 65),(R u49 (R u1 Z1679 1) 49),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z5713 u96 96) u120 120)⟩,⟨(R Z747 u16 16),(R Z1948 u40 40),Z3794,(R (R Z6951 u40 40) u104 104)⟩,⟨(R u93 Z1077 93),(R u45 Z2337 45),(R Z5141 u96 96),(R Z7612 u108 108)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z1401,(R u127 Z2828 127),(R Z5517 u120 120)⟩,⟨Z503,Z1759,Z3456,(R (R Z5764 u103 103) u120 120)⟩,⟨Z921,(R u109 Z2110 109),Z3876,(R (R Z7146 u40 40) u104 104)⟩,⟨(R u24 Z1154 24),(R u113 Z2521 113),(R Z5218 u120 120),(R Z7721 u28 28)⟩⟩,⟨⟨Z247,(R u29 Z1468 29),(R u60 Z2962 60),(R Z5594 u120 120)⟩,⟨Z555,Z1815,Z3579,(R Z6510 u28 28)⟩,⟨Z970,(R (R Z2185 u108 108) u110 110),(R Z4519 u96 96),Z7328⟩,⟨(R u24 (R u8 Z1204 8) 24),(R u113 Z2558 113),(R (R Z5266 u96 96) u126 126),(R (R Z7809 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1299 93),Z2651,(R Z5366 u96 96)⟩,⟨(R u8 Z310 8),(R u29 Z1564 29),(R u60 Z3055 60),(R (R Z5661 u96 96) u126 126)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1869 u104 104) u108 108),Z3699,(R (R (R Z6831 u28 28) u40 40) u104 104)⟩,⟨Z1024,(R u60 (R u12 Z2258 12) 60),Z5093,(R (R Z7542 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z115 65),Z1360,Z2749,(R Z5455 u96 96)⟩,⟨(R u65 Z447 65),(R u113 (R u65 Z1705 65) 113),Z3337,(R Z5719 u96 96)⟩,⟨(R Z776 u111 111),(R (R Z1971 u104 104) u110 110),Z3854,(R (R Z7011 u40 40) u104 104)⟩,⟨Z1091,(R u45 Z2395 45),(R Z5153 u120 120),(R (R Z7698 u28 28) u108 108)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z1407,(R u24 Z2847 24),(R (R Z5534 u96 96) u103 103)⟩,⟨(R Z507 u76 76),Z1763,Z3463,(R Z5789 u103 103)⟩,⟨Z926,(R u109 Z2122 109),Z3881,(R (R Z7150 u40 40) u104 104)⟩,⟨Z1186,(R u49 Z2529 49),(R Z5236 u96 96),(R (R Z7742 u40 40) u104 104)⟩⟩,⟨⟨Z267,(R u93 Z1490 93),(R (R Z2993 u124 124) u126 126),(R Z5601 u96 96)⟩,⟨(R Z559 u76 76),Z1821,Z3616,Z6734⟩,⟨Z985,Z2198,(R (R Z4538 u96 96) u120 120),(R Z7351 u28 28)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R u49 Z2587 49),(R (R Z5288 u103 103) u120 120),(R u24 (R u8 Z1213 8) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1335,(R (R Z2676 u120 120) u124 124),(R Z5386 u120 120)⟩,⟨(R (R Z348 u72 72) u103 103),(R u127 (R u93 Z1592 93) 127),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z5683 u103 103) u120 120)⟩,⟨(R Z693 u16 16),(R u109 Z1905 109),Z3724,(R (R Z6840 u40 40) u104 104)⟩,⟨Z1035,(R u45 Z2306 45),(R Z5116 u96 96),(R Z7547 u108 108)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1385 u28 28),Z2779,(R (R Z5460 u96 96) u120 120)⟩,⟨(R u12 Z471 12),Z1736,Z3432,(R (R (R Z5728 u96 96) u103 103) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1996,Z3861,Z7055⟩,⟨(R u24 Z1111 24),(R u113 Z2506 113),(R (R Z5170 u103 103) u126 126),(R (R (R Z7707 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z1411,(R u113 Z2928 113),(R (R Z5540 u96 96) u126 126)⟩,⟨Z512,Z1789,Z3495,(R (R Z5812 u120 120) u126 126)⟩,⟨Z936,Z2157,(R Z4175 u120 120),(R (R (R Z7240 u28 28) u40 40) u104 104)⟩,⟨Z1193,(R u113 Z2550 113),(R Z5247 u96 96),(R (R (R Z7769 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z283,(R (R (R u93 Z1499 93) u94 94) u125 125),Z2999,(R Z5613 u120 120)⟩,⟨(R Z563 u76 76),Z1828,Z3635,(R (R Z6756 u40 40) u104 104)⟩,⟨Z992,Z2229,(R Z4575 u120 120),(R (R Z7375 u40 40) u104 104)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u113 Z2602 113),(R (R Z5308 u120 120) u126 126),(R u24 (R u8 Z1218 8) 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1266 29),(R u113 Z2614 113),(R Z5341 u96 96)⟩,⟨(R Z294 u72 72),(R u29 Z1507 29),Z3041,(R (R Z5648 u120 120) u126 126)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z1847,Z3672,(R (R Z6798 u40 40) u104 104)⟩,⟨(R u24 Z1001 24),(R (R Z2238 u108 108) u111 111),(R Z4659 u120 120),(R (R Z7515 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z71 65),Z1347,(R u113 Z2708 113),(R Z5420 u96 96)⟩,⟨(R u24 (R u8 Z356 8) 24),(R u49 (R u1 Z1669 1) 49),(R Z3182 u64 64),(R (R Z5709 u96 96) u103 103)⟩,⟨Z724,Z1943,Z3763,(R Z6863 u108 108)⟩,⟨(R Z1040 u88 88),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z5138 u96 96),(R Z7598 u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2787,(R Z5490 u120 120)⟩,⟨Z492,Z1753,Z3452,(R (R Z5739 u96 96) u120 120)⟩,⟨Z906,Z2083,Z3873,(R (R (R Z7120 u28 28) u40 40) u104 104)⟩,⟨(R Z1146 u94 94),(R u113 Z2512 113),(R Z5197 u96 96),(R (R Z7715 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1463 u76 76) u124 124),Z2946,(R Z5568 u120 120)⟩,⟨Z550,(R Z1812 u103 103),Z3566,(R (R Z5858 u120 120) u126 126)⟩,⟨Z967,Z2182,(R Z4471 u96 96),(R Z7275 u108 108)⟩,⟨(R Z1198 u88 88),(R u113 Z2555 113),(R Z5261 u96 96),(R (R (R Z7799 u40 40) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1287 93),Z2628,(R Z5363 u96 96)⟩,⟨Z300,(R u29 Z1554 29),Z3045,(R Z5656 u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z1865 u104 104) u108 108),Z3682,(R (R Z6810 u40 40) u104 104)⟩,⟨Z1017,(R u60 Z2250 60),(R Z5077 u96 96),(R (R Z7531 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1355 u94 94),(R Z2731 u125 125),(R Z5450 u120 120)⟩,⟨(R u65 Z440 65),(R u113 (R u65 Z1695 65) 113),Z3318,(R (R Z5715 u96 96) u126 126)⟩,⟨(R Z748 u16 16),Z1956,Z3800,(R Z6952 u108 108)⟩,⟨(R u93 Z1082 93),(R u45 Z2338 45),(R Z5142 u96 96),(R (R (R Z7689 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R u12 Z161 12),Z1402,(R u127 Z2831 127),(R Z5528 u120 120)⟩,⟨Z504,Z1760,Z3458,(R Z5770 u120 120)⟩,⟨Z922,(R u109 Z2115 109),Z3877,(R (R Z7147 u40 40) u104 104)⟩,⟨(R u24 Z1155 24),(R u49 Z2525 49),(R Z5224 u96 96),(R Z7730 u28 28)⟩⟩,⟨⟨(R u8 Z261 8),(R u29 Z1469 29),Z2965,(R Z5598 u96 96)⟩,⟨Z556,(R Z1817 u103 103),Z3613,(R (R (R Z6602 u40 40) u104 104) u108 108)⟩,⟨Z979,(R (R Z2188 u108 108) u110 110),(R (R Z4523 u96 96) u103 103),(R Z7344 u28 28)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u49 Z2576 49),(R Z5273 u120 120),(R (R Z7810 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1304,Z2664,(R Z5367 u96 96)⟩,⟨Z340,(R u29 Z1565 29),(R u60 Z3060 60),(R Z5668 u120 120)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1870 u104 104) u108 108),Z3710,(R (R Z6832 u28 28) u108 108)⟩,⟨Z1025,(R u60 (R u12 Z2262 12) 60),(R Z5098 u120 120),(R (R Z7543 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z116 65),Z1380,Z2750,(R (R Z5456 u96 96) u103 103)⟩,⟨(R u65 Z452 65),Z1712,Z3339,(R (R Z5721 u96 96) u120 120)⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z1972 u104 104) u110 110),Z3858,(R (R Z7013 u40 40) u104 104)⟩,⟨Z1095,(R u45 Z2397 45),(R Z5161 u120 120),(R Z7703 u28 28)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z1408,(R u24 Z2853 24),(R Z5535 u96 96)⟩,⟨(R Z508 u76 76),Z1765,Z3464,(R (R Z5792 u103 103) u120 120)⟩,⟨Z927,Z2133,(R Z4146 u96 96),(R Z7177 u28 28)⟩,⟨Z1187,(R u49 Z2530 49),Z5240,(R (R Z7743 u40 40) u104 104)⟩⟩,⟨⟨Z272,(R u93 Z1493 93),(R (R Z2994 u124 124) u126 126),(R Z5602 u96 96)⟩,⟨(R Z560 u76 76),Z1822,Z3619,Z6735⟩,⟨Z986,Z2199,(R (R Z4539 u96 96) u120 120),(R (R Z7354 u40 40) u104 104)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R u49 Z2588 49),(R Z5294 u120 120),(R u24 (R u8 Z1215 8) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1336,(R Z2678 u124 124),(R Z5399 u120 120)⟩,⟨(R (R Z349 u72 72) u103 103),(R u93 Z1593 93),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z5689 u120 120)⟩,⟨(R Z694 u16 16),(R u109 Z1906 109),Z3733,(R (R Z6848 u40 40) u104 104)⟩,⟨(R Z1036 u88 88),(R u45 Z2312 45),(R Z5123 u120 120),(R (R (R Z7580 u28 28) u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z126 65),Z1388,(R (R Z2781 u120 120) u126 126),(R (R Z5462 u96 96) u126 126)⟩,⟨(R u12 Z472 12),Z1749,Z3433,(R (R (R Z5730 u96 96) u103 103) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1999 u40 40),Z3863,Z7064⟩,⟨Z1140,(R u113 Z2507 113),(R Z5174 u120 120),(R (R (R Z7708 u28 28) u40 40) u104 104)⟩⟩,⟨⟨Z194,Z1412,(R u113 Z2933 113),(R Z5547 u120 120)⟩,⟨(R u12 Z518 12),Z1791,Z3498,(R (R Z5819 u103 103) u120 120)⟩,⟨Z941,Z2159,(R Z4211 u96 96),(R (R Z7241 u28 28) u108 108)⟩,⟨Z1194,(R u113 Z2551 113),(R Z5254 u120 120),(R (R Z7770 u40 40) u104 104)⟩⟩,⟨⟨Z290,(R u29 Z1501 29),(R u60 Z3009 60),(R Z5621 u120 120)⟩,⟨(R u12 Z567 12),Z1832,Z3639,(R Z6768 u28 28)⟩,⟨Z993,Z2231,(R Z4607 u120 120),(R Z7490 u28 28)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R u113 Z2603 113),(R Z5316 u96 96),(R u24 (R u8 Z1220 8) 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14270 ok14270)
