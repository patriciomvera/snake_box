import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s41114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 675618014800035854) (lf 57349)) (node (lf 846771849111306380) (lf 1080962877555081268) (lf 1108015258624950352) (lf 846771849111306380)) (node (lf 129757137707148) (lf 7896026214343152943150) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 140754333843470) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 900812293645844612) (lf 3293509) (lf 9076861015148939018260) (lf 900812293645844612)) (node (lf 134702322573477) (lf 1080973869248479299) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526963769417) (lf 8855355988668131672116) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577896691) (lf 1130531060959739942) (lf 16577896691) (lf 16577896691))) (node (node (lf 117659959222406) (lf 3482023) (lf 1044925280483311652) (lf 117659959222406)) (node (lf 1564827) (lf 1135039055815114819) (lf 1564827) (lf 1564827)) (node (lf 53332690018385) (lf 9150548936441364922432) (lf 53332690018385) (lf 53332690018385)) (node (lf 2039929) (lf 127553751547984) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 878307491996762156) (lf 129749620490288) (lf 127005875314855)) (node (lf 11953940561512800755778) (lf 9371729710346070769708) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 9372063014101892137072) (lf 6912794663) (lf 6912794663)) (node (lf 9408965512754617893054) (lf 1098953083654291464) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1153012773601722382) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1008906378532012067) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756684) (lf 8855337970971087274030) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 110621361578709332567834670) (lf 1071941933398343700) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758472325) (lf 3342673) (lf 1153012774138593302) (lf 13758472325)) (node (lf 11437260579116744491030) (lf 1008918477656555596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 9372080995515052818484) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 127553751547952) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072875734794252) (lf 3375485) (lf 140748494864420) (lf 1279072875734794252)) (node (lf 8389107765) (lf 7527046293573482151976) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 9298077857433082495048) (lf 876647) (lf 876647)) (node (lf 141303956299993) (lf 1130533264412213352) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 57727649128485) (lf 1116987276527599660) (lf 140753863868464) (lf 57727649128485)) (node (lf 57729796874311) (lf 7527136367765052981292) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 137997836746760) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224555201) (lf 639588118269378572) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 140747018469390) (lf 11074084997)) (node (lf 62126769446959) (lf 918839882200645667) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832836757) (lf 9298167915131978907694) (lf 14832836757) (lf 14832836757)) (node (lf 16040911023) (lf 747687708499165220) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155209) (lf 3473755) (lf 140747555258390) (lf 1155209)) (node (lf 135801968320663) (lf 1008923970718318659) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 8855355989767643299894) (lf 2056403) (lf 2056403)) (node (lf 69827109511255) (lf 118757658394692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1466531) (lf 774711505823563816) (lf 91264834371622) (lf 1466531)) (node (lf 516151) (lf 9371810772940340330536) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 9372081006510169096264) (lf 1925283) (lf 1925283)) (node (lf 1024123) (lf 630578719186059272) (lf 1024123) (lf 1024123))) (node (node (lf 15637749897) (lf 900815587818102830) (lf 1044953867785797700) (lf 15637749897)) (node (lf 99135164195684672269221896) (lf 8855355984270085161004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 698140415009931276) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3318163) (lf 9076536751577721241612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9002758786880050085908) (lf 9597689991)) (node (lf 16308936883) (lf 1135012667535679552) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 7527136372163099492404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488242360368) (lf 1130534359360454692) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925125) (lf 3178857) (lf 8560036937906308562980) (lf 12147925125)) (node (lf 136352328220840) (lf 1080987063388209219) (lf 136352328220840) (lf 136352328220840)) (node (lf 2072797) (lf 9372062982216054931510) (lf 2072797) (lf 2072797)) (node (lf 136905775440087) (lf 16844980294) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6641602578041397330052) (lf 1008898681950724136) (lf 9076861025044543668262) (lf 6641602578041397330052)) (node (lf 1441187619047702576) (lf 9298122875837170237480) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 9150593984532266614870) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131196) (lf 74772159791112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 26941055082509) (lf 819754099167117364) (lf 1062977062656868422) (lf 26941055082509)) (node (lf 15772246155) (lf 9298276000423524368428) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1130533258238197772) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195149) (lf 1044912086343794700) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 738668407435853838) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1135006073083625524) (lf 140753998102608) (lf 8707709974640019669132)) (node (lf 14899822734) (lf 9297978763947629002798) (lf 14899822734) (lf 14899822734)) (node (lf 9298240007368016167116) (lf 747682760227078164) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 3227975) (lf 738672806958759958) (lf 11476787339)) (node (lf 12148056213) (lf 1117002671837872200) (lf 12148056213) (lf 12148056213)) (node (lf 12691900407449987498056) (lf 8265105214304626065460) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 3309941) (lf 90165322760228) (lf 5972860937)) (node (lf 2056371) (lf 1135043456478969976) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 9150593972437638709312) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077785) (lf 138004682096720) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486322024707362447522) (lf 918828892922937388) (lf 1044953867785797680) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 7896017206044386557996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577847527) (lf 698136016694919176) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002305) (lf 1062924286098538504) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 78070023749646) (lf 1409359877)) (node (lf 131404458746023) (lf 1080971125167358006) (lf 131404458746023) (lf 131404458746023)) (node (lf 7718232147) (lf 8265060175009817395246) (lf 7718232147) (lf 7718232147)) (node (lf 132507192090799) (lf 747682760361295894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3154239499) (lf 3277139) (lf 1044917583901753366) (lf 3154239499)) (node (lf 11437512784544503480342) (lf 1080976068271767619) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007711) (lf 8855301946572114755638) (lf 1007711) (lf 1007711)) (node (lf 16712114405) (lf 130852286480432) (lf 16712114405) (lf 16712114405))) (node (node (lf 157236471513102) (lf 3473789) (lf 8707908128071660404772) (lf 157236471513102)) (node (lf 12953559221) (lf 6715398561528040243240) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 9150548940839411433544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712130777) (lf 140754334580840) (lf 16712130777) (lf 16712130777))) (node (node (lf 10920940892388331929636) (lf 1135014320024813612) (lf 127550328717380) (lf 10920940892388331929636)) (node (lf 57729259986953) (lf 9150449846254446313516) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 1130531058946473992) (lf 128108608430249) (lf 128108608430249)) (node (lf 141303419248833) (lf 7969660049559096819724) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 738671712145571973) (lf 3326259) (lf 675621311187435540) (lf 738671712145571973)) (node (lf 62126769446953) (lf 963875879145439267) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269854691476) (lf 9372026949020989390894) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856946281) (lf 90170355908644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3375457) (lf 1107967979624726550) (lf 5570207763)) (node (lf 16711606453) (lf 1080981571400237142) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956932425629850) (lf 8265105215404137693238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260727) (lf 129752774836292) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528357437477) (lf 819747502097350696) (lf 140748628983846) (lf 55528357437477)) (node (lf 1040447) (lf 8855337967672552390696) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 9371909871923351961676) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 6124994647185017716744) (lf 2056435) (lf 2056435))) (node (node (lf 7181033515) (lf 918841538044854318) (lf 1108015258624950340) (lf 7181033515)) (node (lf 128107668906121) (lf 8265105209906579554348) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1130494775330652172) (lf 7449976939) (lf 7449976939)) (node (lf 3449251) (lf 76970511958028) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 1044916484390125588) (lf 11208351879)) (node (lf 1482805) (lf 1144021520621748288) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101266) (lf 9150449850652492824628) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419363561) (lf 140748495478820) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 188423) (lf 3342697) (lf 90164651491364) (lf 188423)) (node (lf 1007677) (lf 1117015860944044099) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 8265042170506912530496) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 138004279394374) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 1116985077504344104) (lf 4698177584) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 9371954888128416448552) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 9298239994716249522262) (lf 16443547813) (lf 16443547813)) (node (lf 2089087) (lf 74771488866312) (lf 2089087) (lf 2089087))) (node (node (lf 90671650296583557193433100) (lf 900827139937992756) (lf 1108015258624950342) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 7084360467899201519662) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 738675560569667598) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211535) (lf 1062926485121794060) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 7969732108252646506510) (lf 1138823)) (node (lf 61026184060967) (lf 1144013269854871604) (lf 8781713156148537688168) (lf 61026184060967)) (node (lf 130856783528078) (lf 7896071250339426730030) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298226494919463764140) (lf 85222083821588) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167489035) (lf 3408201) (lf 8781388851895389683734) (lf 5167489035)) (node (lf 134702322458773) (lf 1144024267454660680) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 9371909858729212428340) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727597867061) (lf 10402431024) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533632520) (lf 3309943) (lf 1107975676206039076) (lf 153937533632520)) (node (lf 9224227824150015983770) (lf 1144050653250650179) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 9372026958916594040896) (lf 15101305049) (lf 15101305049)) (node (lf 13872496543863466164312) (lf 17181925456) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1384489) (lf 963864889196724268) (lf 1071984262045827120) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 9371756731943835041836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1130494775062216712) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358904033) (lf 8560262102494514708488) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 140747018371086) (lf 2483134469)) (node (lf 1071952929991475342) (lf 1135014320695902262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1990867) (lf 9371864819434403758126) (lf 1990867) (lf 1990867)) (node (lf 17114734831) (lf 137998776172566) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171595) (lf 3424599) (lf 140747555078166) (lf 1171595)) (node (lf 12819292327) (lf 1117004865827602499) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 7896107283534492270646) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 138005219033136) (lf 16980549813) (lf 16980549813))) (node (node (lf 1335331) (lf 3383707) (lf 1153051257985663012) (lf 1335331)) (node (lf 16980091061) (lf 8264952085320225423400) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 9150593976835685220424) (lf 1876163) (lf 1876163)) (node (lf 16712114409) (lf 140754334613612) (lf 16712114409) (lf 16712114409))) (node (node (lf 92919941079177) (lf 810743593928343587) (lf 17180442692) (lf 92919941079177)) (node (lf 57730333745221) (lf 7896107278036934131756) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899561) (lf 1130534357481406472) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482761497348356702400) (lf 738667307924226060) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3473717) (lf 738671707312914452) (lf 2617319431)) (node (lf 11216124835161333678120) (lf 1008911876090257472) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 7084369478396991160372) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 90170356006948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 1153049058022850582) (lf 7748434236364146507923)) (node (lf 12953493673) (lf 1117010368419266646) (lf 12953493673) (lf 12953493673)) (node (lf 794717) (lf 9371909859828724056118) (lf 794717) (lf 794717)) (node (lf 69826975031351) (lf 134150821412932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 900812289283219496) (lf 1044926379995037734) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 7896125290236420390952) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 9371954907919625748556) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 738665111048454152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15772000427) (lf 1008901984982138926) (lf 129749620490310) (lf 15772000427)) (node (lf 127557845983368) (lf 9371909854331165917228) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943819) (lf 137998105083916) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 140746883989516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751537159) (lf 3473729) (lf 81368558632980) (lf 2751537159)) (node (lf 64324987297813) (lf 918844288233209928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568621101206) (lf 7896107282434980642868) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507124990184) (lf 91269867536422) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3691175955) (lf 3342701) (lf 1062939679261065252) (lf 3691175955)) (node (lf 417835) (lf 1135030264486920288) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 9371846814931498893376) (lf 1040479) (lf 1040479)) (node (lf 140204310192311) (lf 138004682096710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 56627600613383) (lf 1144006675268616232) (lf 129749620391984) (lf 56627600613383)) (node (lf 1597507) (lf 9372080988917983051816) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 9372081014206750490710) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544365527102) (lf 1062924286098440200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 90673421238057828838834188) (lf 918841538447507508) (lf 1044953867785797712) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 137998239301646) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375385) (lf 8707836057283482812428) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 9002749776382260445198) (lf 1204363)) (node (lf 61026049810447) (lf 918834384642424867) (lf 9076897092324469669996) (lf 61026049810447)) (node (lf 62128917192777) (lf 9371810776238875213870) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897071) (lf 137998642053140) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887797121270128132100) (lf 3490125) (lf 747680006079299606) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 963882481382768716) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 9371954894725486215220) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 10402529328) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 156134677839884) (lf 3449251) (lf 1062939679261327396) (lf 156134677839884)) (node (lf 532541) (lf 1144052856904466556) (lf 532541) (lf 532541)) (node (lf 843877) (lf 7896125307828606435400) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 1108004265991782488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26940786663433) (lf 1008900880973979692) (lf 1108015258624950320) (lf 26940786663433)) (node (lf 48933166964805) (lf 8855256905078282829868) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 137997836648456) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751841) (lf 9076861008551869251592) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 1044913185855504398) (lf 4630814725)) (node (lf 35737416622125) (lf 900825483422728227) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 9298122879135705120814) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 1044920335768289302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 3277145) (lf 1062931982679834646) (lf 11745222791)) (node (lf 16577388711) (lf 1135019269370642508) (lf 16577388711) (lf 16577388711)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 69827109511283) (lf 16844898372) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 417827) (lf 3506559) (lf 1044926379994775590) (lf 417827)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 9298239987019668127816) (lf 1892547) (lf 1892547)) (node (lf 17249018073) (lf 140753864188020) (lf 17249018073) (lf 17249018073))) (node (node (lf 128104447402121) (lf 878301994572759086) (lf 130849266335812) (lf 128104447402121)) (node (lf 48933703852041) (lf 9298059827641410191404) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 140747891343368) (lf 132506789159081) (lf 132506789159081)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 9002749779680795328532) (lf 4764852231)) (node (lf 7717969971) (lf 1116998268757737507) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 9150404814656219037748) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 1130531060825522212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 172037) (lf 3195235) (lf 747687702660694052) (lf 172037)) (node (lf 105565331554472) (lf 1144031964036055126) (lf 105565331554472) (lf 105565331554472)) (node (lf 1843421) (lf 9371954895824997842998) (lf 1843421) (lf 1843421)) (node (lf 136905775538359) (lf 17181139012) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905692598437) (lf 918841537642201128) (lf 1107976775717748774) (lf 125905692598437)) (node (lf 1581121) (lf 9371864816135868874792) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9298276018015710412876) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719037) (lf 747672310303211528) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1417261) (lf 1135002774548742190) (lf 17180524614) (lf 1417261)) (node (lf 1679563) (lf 9371954890327439704108) (lf 1679563) (lf 1679563)) (node (lf 62129722712141) (lf 137998105182220) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227913) (lf 1044912086343778316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004103) (lf 3178821) (lf 1044916484390305812) (lf 13490004103)) (node (lf 11363716799950764670996) (lf 963880284506996808) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510288983) (lf 9298059832039456702516) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 91269867634726) (lf 1990771) (lf 1990771))) (node (node (lf 100065692762246) (lf 3309935) (lf 140748494602276) (lf 100065692762246)) (node (lf 1548459) (lf 1117024659922944112) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 9150503900445091135552) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968232630) (lf 17181139014) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 129749620408368) (lf 88859811120685952352403462)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9298276029010826690656) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106334) (lf 972852292208869384) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103915460010125) (lf 963877534721294388) (lf 1062977062656868432) (lf 103915460010125)) (node (lf 129757137707210) (lf 9371756733043346669614) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823917) (lf 1130531059349127182) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375389) (lf 6051207674188580175886) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 8781325797102559870990) (lf 90117)) (node (lf 1062952877763674276) (lf 1080962874132160564) (lf 140753326932048) (lf 1062952877763674276)) (node (lf 16040681615) (lf 8264961095818015064110) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 738675560972320788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 3342661) (lf 6125057705276382412822) (lf 1006739467)) (node (lf 12685058213) (lf 1080973874818842696) (lf 12685058213) (lf 12685058213)) (node (lf 6510288969) (lf 9150503893848021368884) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1062940781927301158) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675913) (lf 3178869) (lf 1062939679261229092) (lf 1543675913)) (node (lf 2056383) (lf 1135039060579942512) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 9298122889031309770816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393833) (lf 138004279394384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059360903) (lf 900814494413422636) (lf 130849266335792) (lf 100617059360903)) (node (lf 11953832472922519257092) (lf 6715425585324827770924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 9372081028500401651824) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002361) (lf 140746615734280) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 78069889368078) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 1008906383028650038) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 9150485876150976970798) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 1107970730417373204) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13758734477) (lf 3162451) (lf 82467935879190) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 1008918473160097859) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 7379562420672666271798) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 138004279394352) (lf 16443662517) (lf 16443662517))) (node (node (lf 157234323701774) (lf 3391869) (lf 8560262117887677497380) (lf 157234323701774)) (node (lf 499757) (lf 8264916056523206393896) (lf 499757) (lf 499757)) (node (lf 843843) (lf 9371864833728054919240) (lf 843843) (lf 843843)) (node (lf 17249018103) (lf 1071984265065775208) (lf 17249018103) (lf 17249018103))) (node (node (lf 57727112224777) (lf 1116987273641484332) (lf 140753998102576) (lf 57727112224777)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 972862740790706184) (lf 132506789404873) (lf 132506789404873)) (node (lf 141303956250849) (lf 6051198665889813790732) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 9076861011850404134926) (lf 10000375941)) (node (lf 35737416605737) (lf 918839888039215168) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449493) (lf 9371954891426951331886) (lf 16443449493) (lf 16443449493)) (node (lf 17114718383) (lf 1130494776941264932) (lf 17114718383) (lf 17114718383))) (node (node (lf 9530605704) (lf 3490139) (lf 972859988790345750) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 1008923977362178134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9150503894947532996662) (lf 1728667) (lf 1728667)) (node (lf 69827109511223) (lf 138003205521476) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 783718705078321192) (lf 1044926379994939430) (lf 1351717)) (node (lf 8523341879) (lf 7527172394363048755240) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8855401037858544992332) (lf 1990851) (lf 1990851)) (node (lf 1040507) (lf 630578719991365640) (lf 1040507) (lf 1040507))) (node (node (lf 1044928033423917192) (lf 900827139535339566) (lf 1062968266563715140) (lf 1044928033423917192)) (node (lf 99135754491495030974873608) (lf 9150503889449974857772) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9150634525732254580904) (lf 738675560435449868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326211) (lf 747674508521160716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 1153012774004375572) (lf 10134560903)) (node (lf 12282388627) (lf 1135014321366990912) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 7896071253637961613364) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 1130537657895387172) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966046916740) (lf 3211625) (lf 9076545771971115532324) (lf 98966046916740)) (node (lf 516157) (lf 1080987068958376032) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 9372080996614564446262) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 118757658394694) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113757855906) (lf 1008913530189774888) (lf 1153051258119880742) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 8855446054063609479208) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 9298167937122211463254) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345000124) (lf 972852292208689160) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926672416805) (lf 864790095440904244) (lf 1071984262045827142) (lf 59926672416805)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1071941932861472780) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244301) (lf 1062926485121712140) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 738668408778031118) (lf 1204357)) (node (lf 1062952877763625100) (lf 1135006070465912884) (lf 8707908156658962727000) (lf 1062952877763625100)) (node (lf 15973564558) (lf 9371765740242601426990) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007368016167084) (lf 85222083657748) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 738672807629848598) (lf 7453250302387237781643)) (node (lf 16443154597) (lf 1135017068199903304) (lf 16443154597) (lf 16443154597)) (node (lf 15101272279) (lf 8855401024664405458996) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867123) (lf 1130538757541249062) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153933104447496) (lf 3211639) (lf 972867685371658276) (lf 153933104447496)) (node (lf 1400987) (lf 1135043453861691459) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 9298167925027583557696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 13872496543863466164312) (lf 138005084799056) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8486285992611741450374) (lf 918828887084392492) (lf 1062968266563715120) (lf 8486285992611741450374)) (node (lf 12027736550504451858498) (lf 8264952087519248678956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 738675560167014408) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969585) (lf 1098953083654373384) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 78070694838286) (lf 2483101701)) (node (lf 131403384938639) (lf 1116992774085738550) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 8855355985369596788782) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735783) (lf 85222217875478) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3154239495) (lf 3342675) (lf 1062931982679670806) (lf 3154239495)) (node (lf 12282388647) (lf 1080976073842098252) (lf 12282388647) (lf 12282388647)) (node (lf 12765696389844770111562) (lf 9298023804341949300790) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16712114357) (lf 138004682096688) (lf 16712114357) (lf 16712114357))) (node (node (lf 1288081174635397134) (lf 3506557) (lf 9076843009546522525732) (lf 1288081174635397134)) (node (lf 12953559213) (lf 7379481348182792060968) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 9298122893429356281928) (lf 1892581) (lf 1892581)) (node (lf 141303956283625) (lf 1099008061853302892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10920940888539839889416) (lf 1144008874291871788) (lf 129749620408388) (lf 10920940888539839889416)) (node (lf 48933703852101) (lf 9298023798844391161900) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803301) (lf 1062934733338279944) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700960) (lf 6051207673089068548108) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1105927) (lf 3375413) (lf 7969669061156398088212) (lf 1105927)) (node (lf 91882494649641645491191848) (lf 963875884313002048) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134154915823764) (lf 9298276001523035996206) (lf 134154915823764) (lf 134154915823764)) (node (lf 62129856946257) (lf 137999715696676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 3408225) (lf 140747555340310) (lf 10134659219)) (node (lf 12953510057) (lf 1117010363385823267) (lf 12953510057) (lf 12953510057)) (node (lf 1810525) (lf 8855401025763917086774) (lf 1810525) (lf 1810525)) (node (lf 65428660084791) (lf 138004547862596) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88253503491431971867082756) (lf 864783498371137576) (lf 91264834388006) (lf 88253503491431971867082756)) (node (lf 12953575607) (lf 9150485872852442087464) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 8855446073854818779212) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 1153003977105915912) (lf 2056427) (lf 2056427))) (node (node (lf 90068884478223274941366282) (lf 963865988708352046) (lf 140753326932036) (lf 90068884478223274941366282)) (node (lf 15571026121) (lf 8855401020266358947884) (lf 15571026121) (lf 15571026121)) (node (lf 16040960235) (lf 85221546786828) (lf 16040960235) (lf 16040960235)) (node (lf 3457285) (lf 76971183046668) (lf 3457285) (lf 3457285)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 1062930883168043028) (lf 11208417415)) (node (lf 29140480991253) (lf 918844280247222307) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962176150) (lf 9298023803242437673012) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419347177) (lf 140754334023716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 450583) (lf 3195245) (lf 90165322580004) (lf 450583)) (node (lf 516147) (lf 1117015865977405536) (lf 516147) (lf 516147)) (node (lf 794719) (lf 8855337980866691924032) (lf 794719) (lf 794719)) (node (lf 135805995245751) (lf 129752774836294) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 1116999921246863400) (lf 5369266224) (lf 1368103)) (node (lf 1581245) (lf 9150666016837537234984) (lf 1581245) (lf 1581245)) (node (lf 1099008067021611172) (lf 9372026971011221946454) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 14093884496544902529118) (lf 74772159954952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 90673421238059478307651620) (lf 918833285130780707) (lf 140753326932038) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 7379508373079091216430) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091627) (lf 1130493675953225742) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244303) (lf 1098955282677628940) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 8560027918612425900046) (lf 1204359)) (node (lf 61026184060943) (lf 1144021519816441908) (lf 9076861061328427384936) (lf 61026184060943)) (node (lf 53331750395977) (lf 8855301942174068244526) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 137998641954836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3020005381) (lf 3424585) (lf 9076536757075279380502) (lf 3020005381)) (node (lf 9002857884217955877012) (lf 1144024264971190339) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 8855446060660679245876) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329300533) (lf 16844881968) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269907) (lf 3375481) (lf 140748494782500) (lf 1269907)) (node (lf 1548349) (lf 1144050657881211000) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 9298276011418640646208) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264484952) (lf 1130531064315183192) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 26940786663461) (lf 963864884029186092) (lf 1099005860212703280) (lf 26940786663461)) (node (lf 12027736550504384708614) (lf 7527091331768779194412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 85221278351368) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358904001) (lf 8707836055084459556872) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 78070694854670) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1144014371850010678) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728659) (lf 8265105211006091182126) (lf 1728659) (lf 1728659)) (node (lf 140203907735727) (lf 85222218055702) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 3490135) (lf 82468070260758) (lf 11745222791)) (node (lf 12819292311) (lf 1117004870861127756) (lf 12819292311) (lf 12819292311)) (node (lf 2056413) (lf 8265042165009354391606) (lf 2056413) (lf 2056413)) (node (lf 16443547829) (lf 17181138992) (lf 16443547829) (lf 16443547829))) (node (node (lf 303139) (lf 3408255) (lf 9076870031144286797860) (lf 303139)) (node (lf 16980091053) (lf 8264961092519480180776) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 9298167929425630068808) (lf 1876131) (lf 1876131)) (node (lf 16712114393) (lf 1130537662861443182) (lf 16712114393) (lf 16712114393))) (node (node (lf 128104447402149) (lf 810743601377476654) (lf 118753162035268) (lf 128104447402149)) (node (lf 48933166948361) (lf 8265042159511796252716) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 1098963530357309448) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162371) (lf 738667309266403340) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 738671707447132180) (lf 4764803079)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 7527091336166825705524) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856716849) (lf 137999715794980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 3514795) (lf 9076861016248450646038) (lf 1220629)) (node (lf 16711688373) (lf 1135024764781297750) (lf 16711688373) (lf 16711688373)) (node (lf 8389369933) (lf 8855446061760190873654) (lf 8389369933) (lf 8389369933)) (node (lf 113038991888536552793096246) (lf 138005084799044) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414894044026257412) (lf 900827139132686376) (lf 1062940778772955174) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 8265060171711282511912) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 9150666036628746534988) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 1153011673687425032) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745452171) (lf 1008901980485607470) (lf 130849266335814) (lf 11745452171)) (node (lf 127557845983368) (lf 8855446056262632734764) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943787) (lf 85221546967052) (lf 16040943787) (lf 16040943787)) (node (lf 3383707) (lf 76970512121868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899020807) (lf 3506497) (lf 81369229721620) (lf 4899020807)) (node (lf 11363464594523139899412) (lf 963880277192015907) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951382) (lf 8265042163909842763828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753663541484) (lf 137999849914406) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838921751) (lf 3162479) (lf 1071946878650023972) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 1144037461594194016) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 7896125303430559924288) (lf 15101321431) (lf 15101321431)) (node (lf 135805189939383) (lf 138005084799046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88858040197222780681601030) (lf 1144021519011135528) (lf 17180426288) (lf 88858040197222780681601030)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 9150666047623862812768) (lf 7047274567) (lf 7047274567)) (node (lf 115457101795695841518534718) (lf 1098953083654275080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 90673421238059478307602444) (lf 963869282075574307) (lf 1062968266563715152) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 8855247898978539700270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 85221681184782) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408153) (lf 1153040261258608652) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 9076536752677232869390) (lf 1335435)) (node (lf 61026049777679) (lf 918834384642531382) (lf 1153056760375722092) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 7527172397661583638574) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 1044920335634071572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11610988683) (lf 3178833) (lf 7969741119849947774998) (lf 11610988683)) (node (lf 65424633258007) (lf 963882476215304259) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 9298239976024551850036) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 16844980272) (lf 16712114419) (lf 16712114419))) (node (node (lf 156136825323532) (lf 3539321) (lf 1071946878650286116) (lf 156136825323532)) (node (lf 8389140541) (lf 6420241649148895789096) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 8265060189303468556360) (lf 876645) (lf 876645)) (node (lf 136905775554777) (lf 1130538760896692312) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727649128487) (lf 1008913530458210348) (lf 140753326932016) (lf 57727649128487)) (node (lf 57729259987013) (lf 9297978762848117375020) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 85221278531592) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751809) (lf 1153051256106614792) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 78582687194285503361908741) (lf 3457327) (lf 1062927584633421838) (lf 78582687194285503361908741)) (node (lf 62125695688749) (lf 900825489529700416) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449555) (lf 9371909855430677545006) (lf 16443449555) (lf 16443449555)) (node (lf 16040943791) (lf 1062934734277804054) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722761) (lf 3359067) (lf 140747555242006) (lf 9597722761)) (node (lf 16577388695) (lf 1144026466477916236) (lf 16577388695) (lf 16577388695)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 66528440377431) (lf 10402529348) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351843) (lf 3539327) (lf 1062940778772693030) (lf 1351843)) (node (lf 532543) (lf 8855301938875533361192) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 9372026963314640552008) (lf 1892515) (lf 1892515)) (node (lf 16712016089) (lf 140754334679156) (lf 16712016089) (lf 16712016089))) (node (node (lf 11342749833) (lf 864786796906020910) (lf 134148203872324) (lf 11342749833)) (node (lf 57729796874249) (lf 9371846803936382615596) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 140754333794312) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 747678905225494548) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 1116998271643877440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 9297978767246163886132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 1062939682415673380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 434197) (lf 3260771) (lf 747687702794911780) (lf 434197)) (node (lf 136352328237236) (lf 1144031961552699459) (lf 136352328237236) (lf 136352328237236)) (node (lf 15101305037) (lf 9150666024534118629430) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672231) (lf 17180876868) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517145063557) (lf 963862690173468712) (lf 140748629082150) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 8265105207707556298792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 9372062994310682837068) (lf 7852564517) (lf 7852564517)) (node (lf 141304224653501) (lf 1153012773199069192) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26941055131685) (lf 1135014320159031342) (lf 1044953867785797702) (lf 26941055131685)) (node (lf 13758980235) (lf 9150666019036560490540) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1044920335097200652) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293449) (lf 1062926485121695756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11342520453) (lf 3195205) (lf 1044916484390387732) (lf 11342520453)) (node (lf 12148170917) (lf 1008916274136809507) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882121) (lf 9371846808334429126708) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986913395) (lf 137999850012710) (lf 7986913395) (lf 7986913395))) (node (node (lf 117657878806662) (lf 3342703) (lf 90164651655204) (lf 117657878806662)) (node (lf 1548443) (lf 1117024657037197379) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 9298077853035035983936) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 17181925446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059377319) (lf 819749701120606252) (lf 17180442672) (lf 100617059377319)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9372063005305799114848) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106302) (lf 1044909887320539144) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130304812884133) (lf 1008905283517022260) (lf 1071984262045827152) (lf 130304812884133)) (node (lf 120960038027404) (lf 7084369475098456277038) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091597) (lf 1062934733740933134) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391773) (lf 6124994650483552600078) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286727) (lf 3359007) (lf 1153003977508569102) (lf 286727)) (node (lf 1062944631225090188) (lf 1116991674574110772) (lf 140753461166160) (lf 1062944631225090188)) (node (lf 16040845455) (lf 8855256906177794457646) (lf 16040845455) (lf 16040845455)) (node (lf 130307497500845) (lf 738671711003901972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 3162439) (lf 738672805482364950) (lf 9597722763)) (node (lf 12685058197) (lf 1117002669690388552) (lf 12685058197) (lf 12685058197)) (node (lf 8120967257) (lf 9298077846437966217268) (lf 8120967257) (lf 8120967257)) (node (lf 16309182643) (lf 1130533259983028262) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972877333) (lf 3195253) (lf 1071946878650187812) (lf 5972877333)) (node (lf 1466539) (lf 1144046255204073539) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 9371909865326282195008) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393817) (lf 129752774836304) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 127005875364007) (lf 900814488306475052) (lf 134148203872304) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7379508371979579588652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 9372081032898448162936) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002353) (lf 972852292208951304) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1089541) (lf 3326247) (lf 78070694674446) (lf 1089541)) (node (lf 131403384971431) (lf 1008906378532118582) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 9298059828740921819182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 140754333892628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891447050372) (lf 3195219) (lf 82468741185558) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 1008918479804039244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 7527136373262611120182) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 129752774836272) (lf 16980582645) (lf 16980582645))) (node (node (lf 157236471185422) (lf 3416479) (lf 8707836070477622345764) (lf 157236471185422)) (node (lf 8389107757) (lf 8855211866882985787432) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 8265105225299742343240) (lf 843811) (lf 843811)) (node (lf 136905775456473) (lf 1130537662458789992) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727649128457) (lf 1116999921515298860) (lf 5369282628) (lf 57727649128457)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 1130522262853320712) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250817) (lf 666609713886167052) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 1153052356020912142) (lf 11074117765)) (node (lf 62125695672361) (lf 918839882200670272) (lf 62125695672361) (lf 62125695672361)) (node (lf 134155184308434) (lf 9150666020136072118318) (lf 134155184308434) (lf 134155184308434)) (node (lf 9372026984762366017710) (lf 90170355744804) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 3539291) (lf 1044917583902015510) (lf 1204243)) (node (lf 12953510069) (lf 1080981569252753494) (lf 12953510069) (lf 12953510069)) (node (lf 2056395) (lf 9298077847537477845046) (lf 2056395) (lf 2056395)) (node (lf 66528440148023) (lf 127553751547972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 878297596123529256) (lf 1062940778772856870) (lf 29140078370853)) (node (lf 516143) (lf 7896107275837910876200) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 9150548943038434689100) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 6124985639985762959368) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 918829992434565166) (lf 140751984590916) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 9298077842039919706156) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579047833768) (lf 1130493675819008012) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 747674509326467084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 81368424251412) (lf 11208302727)) (node (lf 16308953267) (lf 1144019869408149568) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 8265006135112823734324) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 1107975678689460260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3228009) (lf 1153012775078117412) (lf 1237015)) (node (lf 499763) (lf 1117015860944044067) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 7527172407557188288576) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 138003205521478) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412490009117514285188) (lf 1080956280485314600) (lf 1153052357631524902) (lf 8412490009117514285188)) (node (lf 175926223011888) (lf 9150593959243499175976) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 9371954913417183887446) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513899808129212) (lf 1044909887320358920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 59926672416781) (lf 864790088998453300) (lf 1108013059601662022) (lf 59926672416781)) (node (lf 59928551710733) (lf 9372080991117006307372) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429645) (lf 1130534357749841932) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293453) (lf 972854491232206860) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 738668408912248846) (lf 1335429)) (node (lf 1433647) (lf 1144013269854748707) (lf 1153049062452035672) (lf 1433647)) (node (lf 130856783528078) (lf 7379562416274619760686) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 81372115238932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 3293511) (lf 8560027923010472411158) (lf 1155085)) (node (lf 16443154581) (lf 1135017065582231619) (lf 16443154581) (lf 16443154581)) (node (lf 14564384969) (lf 9150548929844295155764) (lf 14564384969) (lf 14564384969)) (node (lf 68727329415221) (lf 140748629696550) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533648916) (lf 3252619) (lf 1044925280483328036) (lf 153937533648916)) (node (lf 2056363) (lf 1135043458626453624) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 9150666030031676768320) (lf 15101321433) (lf 15101321433)) (node (lf 1693419988264583272) (lf 138005219033168) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 140751984590896) (lf 8486322021408760414342)) (node (lf 12027664485213765386246) (lf 8855247897879028072492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 1130493675550572552) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969569) (lf 1107960283043332104) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 1044913185855406094) (lf 4630585349)) (node (lf 855780147877691534) (lf 1135007172595253302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 9150503890549486485550) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194343) (lf 137998776008726) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189164187654) (lf 3359063) (lf 1071939182068629526) (lf 1215997189164187654)) (node (lf 12282388631) (lf 1117004865827602467) (lf 12282388631) (lf 12282388631)) (node (lf 1827037) (lf 9371810780636921724982) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 138005084799024) (lf 16980549861) (lf 16980549861))) (node (node (lf 1843393) (lf 3539325) (lf 1153049058962374692) (lf 1843393)) (node (lf 16980123837) (lf 8264925063722461151272) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 9371909869724328706120) (lf 1925349) (lf 1925349)) (node (lf 17249018101) (lf 1108015261108060268) (lf 17249018101) (lf 17249018101))) (node (node (lf 10920940892388331913224) (lf 1144008871808360492) (lf 130849266253892) (lf 10920940892388331913224)) (node (lf 57729796874309) (lf 9371810775139363586092) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1130533257969762312) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770506747171700928) (lf 675616915288408076) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 6125057704176870785044) (lf 1006706695)) (node (lf 11216124826914795126824) (lf 963875879145463872) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184259220) (lf 9372062977818008420398) (lf 134155184259220) (lf 134155184259220)) (node (lf 62129856946225) (lf 90170355925028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 3440993) (lf 8560262110191096102934) (lf 12013723795)) (node (lf 16711688375) (lf 1117010366271782998) (lf 16711688375) (lf 16711688375)) (node (lf 6510321741) (lf 9150548930943806783542) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 130852286480452) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044227608610) (lf 864783491928686632) (lf 1044926379994955814) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 9150593979034708475980) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701))) (node (node (lf 11745468587) (lf 963865983540813870) (lf 118753162035270) (lf 11745468587)) (node (lf 14497161352) (lf 9150548925446248644652) (lf 14497161352) (lf 14497161352)) (node (lf 15906726091) (lf 137998104920076) (lf 15906726091) (lf 15906726091)) (node (lf 3482023) (lf 972854491231944716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 747680011046158471) (lf 3408193) (lf 1098959680723877908) (lf 747680011046158471)) (node (lf 64324987412517) (lf 918844286085726280) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 9371810779537410097204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 91269867372582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 712727) (lf 3244397) (lf 972867685371478052) (lf 712727)) (node (lf 516139) (lf 1135030262339436640) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 9150485886046581620800) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 138004547862598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724216359) (lf 1134999476013858856) (lf 118753161936944) (lf 30239724216359)) (node (lf 17248559293) (lf 9298239969427482083368) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 9298276023513268551766) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529086) (lf 972852292208853000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 90673421184014633310388236) (lf 918833290969448500) (lf 140753461166150) (lf 90673421184014633310388236)) (node (lf 59928820162573) (lf 7527082325669036064814) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 747682759824424974) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260687) (lf 1107962482066587660) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 8707601871202370748430) (lf 1335431)) (node (lf 25841409253391) (lf 864791194952532022) (lf 1153051262549065832) (lf 25841409253391)) (node (lf 62127843418185) (lf 9150449847353957941294) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 85222083837972) (lf 1957999) (lf 1957999))) (node (node (lf 5167489029) (lf 3457353) (lf 1153011674626949142) (lf 5167489029)) (node (lf 1499191) (lf 1144024269602144328) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 9150593965840568942644) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724918087124272316468) (lf 10402447408) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1269899) (lf 3408249) (lf 972867685371740196) (lf 1269899)) (node (lf 4362575925) (lf 1144052854756982908) (lf 4362575925) (lf 4362575925)) (node (lf 17248821465) (lf 9372062987713613070400) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988130267224) (lf 1062968269717995608) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 22542605918217) (lf 1008900880973791267) (lf 140753058463792) (lf 22542605918217)) (node (lf 1646665) (lf 7896026213243641315372) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 137997836484616) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358772929) (lf 1153040260990173192) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 1044913185855422478) (lf 2483200005)) (node (lf 1071961176664227982) (lf 1144014369366499382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 8855401021365870575662) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 137998776270870) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171591) (lf 3539287) (lf 82468741349398) (lf 1171591)) (node (lf 16577454263) (lf 1135019267223158860) (lf 16577454263) (lf 16577454263)) (node (lf 1810587) (lf 8855337975369133785142) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 17181925424) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 3441023) (lf 1153055656032239652) (lf 319523)) (node (lf 1564735) (lf 7527136365566029725736) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9371954905720602493000) (lf 1925351) (lf 1925351)) (node (lf 141303956185305) (lf 1108016360619688046) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11342766217) (lf 819750793317302307) (lf 127550328799300) (lf 11342766217)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1130537656016338952) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 738667309400621068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 738671708118220820) (lf 1543626759)) (node (lf 3691421747) (lf 1080969474624847936) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7896026217641687826484) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 1130522264732368932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 172051) (lf 3539297) (lf 1153051257046138902) (lf 172051)) (node (lf 16711590057) (lf 1135024762163740739) (lf 16711590057) (lf 16711590057)) (node (lf 761933) (lf 9150593966940080570422) (lf 761933) (lf 761933)) (node (lf 140204444672243) (lf 135250333057092) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413531813) (lf 918826693899681832) (lf 1071947978161913894) (lf 99517413531813)) (node (lf 17114325167) (lf 9150503887250951602216) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 9298239989218691383372) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 747672308155727880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772016811) (lf 1008913530592428078) (lf 134148203872326) (lf 15772016811)) (node (lf 127557845983368) (lf 9150593961442522431532) (lf 127557845983368) (lf 127557845983368)) (node (lf 9224444023324234301610) (lf 137998105100300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178761) (lf 76971183210508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899282953) (lf 3522881) (lf 1044916484390289428) (lf 4899282953)) (node (lf 11363716799950764785700) (lf 963880282359513160) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1777753) (lf 8855337974269622157364) (lf 1777753) (lf 1777753)) (node (lf 140753663541480) (lf 91269867552806) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782145171) (lf 3244399) (lf 1098968476816900132) (lf 118209782145171)) (node (lf 1564861) (lf 1144037459110920259) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 8265060184905422045248) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 135250333057094) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811084653856798556166) (lf 783720904101576748) (lf 5369282608) (lf 88859811084653856798556166)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9298240000213807661152) (lf 7047274535) (lf 7047274535)) (node (lf 141304358953199) (lf 140746615717896) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95119232770189) (lf 963869287243235380) (lf 1108004263508508752) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 9150395804158429397038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 137998239318030) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424537) (lf 9076861010750892507148) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1153011674090078222) (lf 1597579)) (node (lf 91276186993368266130636814) (lf 963870386754863158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791060552) (lf 7896107279136445759534) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 1130531059751780372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472331) (lf 3211601) (lf 8707610882799672016918) (lf 13758472331)) (node (lf 65425170161703) (lf 963882483530252364) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930377) (lf 9372026952319524274228) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641320629) (lf 118757658394672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156136825651220) (lf 3187075) (lf 1098968476817162276) (lf 156136825651220)) (node (lf 4094074925) (lf 6715389554328785485864) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 8855355999663247949896) (lf 942181) (lf 942181)) (node (lf 16712130805) (lf 140754334449752) (lf 16712130805) (lf 16712130805))) (node (node (lf 57727112241161) (lf 1080958479508570156) (lf 1099009158747635760) (lf 57727112241161)) (node (lf 40136939708425) (lf 9371765739143089799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 137997836664840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224686305) (lf 6051171644292049518604) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 1071934784022380558) (lf 9463472261)) (node (lf 35737416622121) (lf 900825483422752832) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352149) (lf 8855446057362144362542) (lf 14564352149) (lf 14564352149)) (node (lf 17114718439) (lf 1071941933532561430) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171597) (lf 3391835) (lf 82468741365782) (lf 1171597)) (node (lf 100617327796375) (lf 1144026463994478659) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 7896125297933001785398) (lf 1826971) (lf 1826971)) (node (lf 66528440377399) (lf 8255045700) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368227) (lf 109964249595939) (lf 140748628820006) (lf 1368227)) (node (lf 8523358271) (lf 9150449844055423057960) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 9298276015816687157320) (lf 1990891) (lf 1990891)) (node (lf 9445854497302812360920) (lf 140753998405750) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15637749925) (lf 864786790463569966) (lf 135247849717828) (lf 15637749925)) (node (lf 57730333745161) (lf 7896125292435443646508) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 1130481581190922252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260675) (lf 8781388846397831544844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 747678906567671828) (lf 4764917767)) (node (lf 12282405043) (lf 1116998268757762112) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 9371765743541136310324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577312605488510992464) (lf 1130533259848810532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941829) (lf 3309923) (lf 747687703466000420) (lf 3556941829)) (node (lf 136351657132200) (lf 1144031966183538774) (lf 136351657132200) (lf 136351657132200)) (node (lf 16980386013) (lf 9298239977124063477814) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672215) (lf 17181925444) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413499013) (lf 1008898681950502947) (lf 8707908129171172032550) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 8855401018067335692328) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 9372081008709192351820) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527037) (lf 74771354484744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 24741897609229) (lf 1144009973803499566) (lf 1062968266563715142) (lf 24741897609229)) (node (lf 1925323) (lf 9298239971626505338924) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 1130531059214909452) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326217) (lf 140746884153356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004101) (lf 3227973) (lf 1062930883168305172) (lf 13490004101)) (node (lf 12148170901) (lf 1008916274136809539) (lf 12148170901) (lf 12148170901)) (node (lf 5973401673) (lf 7896125296833490157620) (lf 5973401673) (lf 5973401673)) (node (lf 7852679251) (lf 972868789379727398) (lf 7852679251) (lf 7852679251))) (node (node (lf 117659959222418) (lf 3408241) (lf 90165322743844) (lf 117659959222418)) (node (lf 2056381) (lf 1117024662070427760) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 9371864829330008408128) (lf 2089183) (lf 2089183)) (node (lf 9372063017957162926262) (lf 118757658394704) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 96218610196615) (lf 864785697394393132) (lf 118753162035248) (lf 96218610196615)) (node (lf 1728707) (lf 9150368781461153497132) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 9372081019704308629600) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099733975230) (lf 1062924286098456584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 130303739076749) (lf 1008905279020490804) (lf 140753058463824) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 7379517380278345973806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 1071941932995690510) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440925) (lf 675618012652552206) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 6125057700878335901710) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1116991671687995444) (lf 140753863868496) (lf 1062952877763674252)) (node (lf 15973728458) (lf 9150404811357684154414) (lf 15973728458) (lf 15973728458)) (node (lf 139104127393965) (lf 1130493676355878932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 3211591) (lf 738672806824542230) (lf 13624254603)) (node (lf 16443220149) (lf 1117002666804314179) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 9371864822732938641460) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 1071947981182058534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 3277173) (lf 1098968476817063972) (lf 5972877321)) (node (lf 1466523) (lf 1144046259834699888) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 8855446067257749012544) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295513) (lf 138004547862608) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6715398561535624495238) (lf 900827139401121836) (lf 17180524592) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 7527082324569524437036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 698134917183275016) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002337) (lf 1044909887320621064) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 872488965) (lf 3375401) (lf 140747018207246) (lf 872488965)) (node (lf 131403384971407) (lf 1008913531129298998) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 9371846805035894243374) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 738675561106538518) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3227987) (lf 972859988790083606) (lf 1171471)) (node (lf 11437512780695877238806) (lf 1080976071694614604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778315) (lf 7896071254737473241142) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 138004547862576) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 157236471513110) (lf 3441021) (lf 8781623046772594769956) (lf 157236471513110)) (node (lf 1024061) (lf 9297933724652820332584) (lf 1024061) (lf 1024061)) (node (lf 876579) (lf 8855401035659521736776) (lf 876579) (lf 876579)) (node (lf 16712130793) (lf 1130538761970434152) (lf 16712130793) (lf 16712130793))) (node (node (lf 10920688686960707141640) (lf 1135001675037114412) (lf 118753161953348) (lf 10920688686960707141640)) (node (lf 48933166964745) (lf 8855301941074556616748) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1044920334828765192) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956119745) (lf 666609716033650700) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 6051207677487115059220) (lf 11074183301)) (node (lf 62126769446957) (lf 918841539252813888) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960776290452) (lf 9298239972726016966702) (lf 120960776290452) (lf 120960776290452)) (node (lf 1974385) (lf 137999715532836) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3318163) (lf 1062931982679932950) (lf 1543675923)) (node (lf 12282405033) (lf 1080981565829988419) (lf 12282405033) (lf 12282405033)) (node (lf 1663131) (lf 9371864823832450269238) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 138004279394372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 24741763391493) (lf 810740302842593320) (lf 1107976775717650470) (lf 24741763391493)) (node (lf 8523341871) (lf 8265042157312772997160) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 9298122895628379537484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 666607517010395144) (lf 2089211) (lf 2089211))) (node (node (lf 3154485291) (lf 918829986596020270) (lf 140753058463812) (lf 3154485291)) (node (lf 99135754527527676485861384) (lf 9371864818334892130348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052578913616040) (lf 747682759690207244) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3416479) (lf 76970377740300) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 81368558469140) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 1144019866924638272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 8855301945472603127860) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363565) (lf 1130538757407031332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 188435) (lf 3309929) (lf 90164517273636) (lf 188435)) (node (lf 499755) (lf 1117015863829921888) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 7896107289032050409536) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 127553751547974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526037914533249156) (lf 1080971124227833896) (lf 1153055656166457382) (lf 8412526037914533249156)) (node (lf 1581247) (lf 9298167911833444024360) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 9150666042126304673878) (lf 15906676901) (lf 15906676901)) (node (lf 9335178535360133824700) (lf 140746615554056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403915789) (lf 900818886352986164) (lf 140753058463814) (lf 59926403915789)) (node (lf 59928820162629) (lf 6715425586424339398702) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 140754333827084) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162383) (lf 1044912086343876620) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 738668409583337486) (lf 1597573)) (node (lf 26941189316623) (lf 1144013272338382900) (lf 9076861052532334362712) (lf 26941189316623)) (node (lf 15973728398) (lf 7527136368864564609070) (lf 15973728398) (lf 15973728398)) (node (lf 9298240007368015970476) (lf 137998641790996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020005387) (lf 3342663) (lf 8707601875600417259542) (lf 3020005387)) (node (lf 103915996881045) (lf 1135017070347386952) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885015) (lf 9298122882434240004148) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867109) (lf 140754334040102) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 153937533648904) (lf 3277175) (lf 1062939679261245476) (lf 153937533648904)) (node (lf 2056347) (lf 1144050655733727352) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 9298239982621621616704) (lf 17248821471) (lf 17248821471)) (node (lf 1693419988264583256) (lf 17181139024) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8486322024707295297670) (lf 963864884028997667) (lf 1062977062656868400) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 9297969755648862617644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 747682759421771784) (lf 1908841) (lf 1908841)) (node (lf 141304358969537) (lf 140746615816200) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1062927584633323534) (lf 1409392645)) (node (lf 1071961176664260774) (lf 1135007169977540662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761491) (lf 9298077843139431333934) (lf 1761491) (lf 1761491)) (node (lf 132507192058031) (lf 85222218039318) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 3408215) (lf 1107967979624464406) (lf 11745222795)) (node (lf 16577388723) (lf 1117004868713644108) (lf 16577388723) (lf 16577388723)) (node (lf 1810643) (lf 7527172402059630149686) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 135250333057072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835200) (lf 3359103) (lf 9076861023945032040484) (lf 1835200)) (node (lf 12685058221) (lf 7527082322370501181480) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 8855446071655795523656) (lf 1990885) (lf 1990885)) (node (lf 136905641238745) (lf 1130538762238869612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11342766245) (lf 1144021519279570988) (lf 134148203790404) (lf 11342766245)) (node (lf 44535120437257) (lf 7527172396562072010796) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 1071941932593037320) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506747171569856) (lf 6125057699778824273932) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 738671705970737172) (lf 1543577607)) (node (lf 11216124835161333678124) (lf 1008911880586788928) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134155184308372) (lf 9372080992216517935150) (lf 134155184308372) (lf 134155184308372)) (node (lf 62129856913489) (lf 137999715713060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 3473761) (lf 1153040261929697302) (lf 14161207443)) (node (lf 16711606441) (lf 1117010363385823299) (lf 16711606441) (lf 16711606441)) (node (lf 8389402717) (lf 9298122883533751631926) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 138004682096708) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274378863047984037892) (lf 900812295390167080) (lf 972868784883367974) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 9371846801737359360040) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 9298167931624653324364) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 738665110377365512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11611234443) (lf 963877534318641198) (lf 127550328799302) (lf 11611234443)) (node (lf 15570903176) (lf 9298122878036193493036) (lf 15570903176) (lf 15570903176)) (node (lf 15906726059) (lf 85221546950668) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 1062926485121531916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3440961) (lf 140747420860436) (lf 1122313)) (node (lf 64325524299813) (lf 918844280247222339) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108004270019068054) (lf 7527172400960118521908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153054011731837160) (lf 137999849750566) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 3309933) (lf 1044925280483147812) (lf 5838921751)) (node (lf 1007679) (lf 1135030259721961539) (lf 1007679) (lf 1007679)) (node (lf 778327) (lf 9298059838636526469184) (lf 778327) (lf 778327)) (node (lf 140204310323383) (lf 130852286480454) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628003282983) (lf 1135014319756378152) (lf 127550328700976) (lf 56628003282983)) (node (lf 2105537) (lf 9372026945722454507560) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 9372062999808240975958) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902398014) (lf 1044909887320522760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90673421238059478307651596) (lf 918833285130903604) (lf 140753998102598) (lf 90673421238059478307651596)) (node (lf 59929625468997) (lf 7896017207143898185774) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 137998239137806) (lf 132507057873069) (lf 132507057873069)) (node (lf 3326223) (lf 140746884251660) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 8781388847497343172622) (lf 1597575)) (node (lf 61026049810471) (lf 900827140072210486) (lf 9076870070726705397868) (lf 61026049810471)) (node (lf 62128917192781) (lf 9298023799943902789678) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 85222083919892) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5167751181) (lf 3457357) (lf 747680004737122326) (lf 5167751181)) (node (lf 30239992635415) (lf 963882476215304227) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 9298167918430513791028) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798452) (lf 16844898352) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 4093812749) (lf 3424633) (lf 1044925280483409956) (lf 4093812749)) (node (lf 4362575917) (lf 1144052852273938499) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 9372081002112122585152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956300021) (lf 1071975468972752984) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 57727112241189) (lf 1008900885470511148) (lf 1071986461069115440) (lf 57727112241189)) (node (lf 44535120453701) (lf 8264961094718503436332) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 85221278515208) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224751857) (lf 1153049057083326472) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 972855590743834638) (lf 4630683653)) (node (lf 26941189365801) (lf 1144021519950659638) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9150548926545760272430) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 972862741730230294) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433743) (lf 3211609) (lf 1044917583901917206) (lf 1433743)) (node (lf 12282290327) (lf 1135019264605519939) (lf 12282290327) (lf 12282290327)) (node (lf 1827027) (lf 9150485880549023481910) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 10402447428) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 3473791) (lf 91264834207782) (lf 352291)) (node (lf 4362592311) (lf 7896071247040891846696) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 9150666034429723279432) (lf 1990887) (lf 1990887)) (node (lf 17249018089) (lf 140754334629998) (lf 17249018089) (lf 17249018089))) (node (node (lf 15637749927) (lf 819750800632234030) (lf 129749620490308) (lf 15637749927)) (node (lf 57730333810761) (lf 9150485875051465343020) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803241) (lf 1130538755527983112) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195139) (lf 738667310071709708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 8560027921910960783380) (lf 2617368583)) (node (lf 3691405331) (lf 1080969471201927232) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254295) (lf 8264961099116549947444) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695729) (lf 1044925283906158628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3556941843) (lf 3162467) (lf 747687701318516772) (lf 3556941843)) (node (lf 16711688361) (lf 1135024766928781398) (lf 16711688361) (lf 16711688361)) (node (lf 1024093) (lf 9298167919530025418806) (lf 1024093) (lf 1024093)) (node (lf 136905775538391) (lf 138005219033156) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95119098552453) (lf 918826688061136936) (lf 1098969576328790054) (lf 95119098552453)) (node (lf 1144019871287656622) (lf 9298077839840896450600) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693605) (lf 9372026965513663807564) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 747672309497905160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8633859947400709554314) (lf 1116988376039227438) (lf 135247849717830) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9298167914032467279916) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 85221547048972) (lf 1941613) (lf 1941613)) (node (lf 3211529) (lf 972854491232108556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 81369229738004) (lf 9740205152082650513412)) (node (lf 11363716799950764785684) (lf 963880277192015939) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769431) (lf 9150485879449511854132) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753663525096) (lf 137999849930790) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118209782145159) (lf 3285391) (lf 1107975676205858852) (lf 118209782145159)) (node (lf 1548467) (lf 1144037463741677664) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 8855355995265201438784) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 138005219033158) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120682653817520134) (lf 810742494416699427) (lf 127550328717360) (lf 88859811120682653817520134)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 9372026976508780085344) (lf 7986864231) (lf 7986864231)) (node (lf 141304358953183) (lf 74772159971336) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 130303739125925) (lf 963869282075697204) (lf 140751984590928) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 9297969756748374245422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 137998239399950) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522841) (lf 6051198666989325418510) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 747675608838094862) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 963877534855512118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082760) (lf 8265042160611307880494) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438291503) (lf 1062934734143586324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11610988677) (lf 3244369) (lf 8781397859094644441110) (lf 11610988677)) (node (lf 65424633159703) (lf 1008918473160097827) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 9372062981116543303732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549875) (lf 138003205521456) (lf 16980549875) (lf 16980549875))) (node (node (lf 156136825651212) (lf 3219847) (lf 1107975676206120996) (lf 156136825651212)) (node (lf 499765) (lf 7379472340983537303592) (lf 499765) (lf 499765)) (node (lf 827427) (lf 9150503904843137646664) (lf 827427) (lf 827427)) (node (lf 141303956300009) (lf 1062977065811017832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 26940786647049) (lf 1080971124496269356) (lf 140753461166128) (lf 26940786647049)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487591464) (lf 85221278613512) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304224686273) (lf 639588117464072204) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 1098956382189256718) (lf 10000343173)) (node (lf 62125695688745) (lf 900827140743299136) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482329) (lf 9150593962542034059310) (lf 16443482329) (lf 16443482329)) (node (lf 140203773452463) (lf 140754333909014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171593) (lf 3440987) (lf 1044917583901933590) (lf 1171593)) (node (lf 135801968418967) (lf 1144026468625399884) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 8265060179407863906358) (lf 1728715) (lf 1728715)) (node (lf 69827109511271) (lf 16844980292) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1400995) (lf 136350381572163) (lf 91264163282982) (lf 1400995)) (node (lf 4228309039) (lf 9298023796645367906344) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 9372062992111659581512) (lf 1925315) (lf 1925315)) (node (lf 2056315) (lf 140754334695542) (lf 2056315) (lf 2056315))) (node (node (lf 128104447385737) (lf 878307492130979886) (lf 17180524612) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 8265060173910305767468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 698139315498287116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293443) (lf 9002749775282748817420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 8560036929110215540756) (lf 4765048839)) (node (lf 12148170899) (lf 1135012670153392192) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 7379562419573154644020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 1071946881670430756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147925139) (lf 3342691) (lf 7969741127546529169444) (lf 12147925139)) (node (lf 136352328237224) (lf 1080987066810892384) (lf 136352328237224) (lf 136352328237224)) (node (lf 1810637) (lf 9372026953419035902006) (lf 1810637) (lf 1810637)) (node (lf 140204444672183) (lf 10402529350) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 1008898686447255592) (lf 1153049059096592422) (lf 125906229502117)) (node (lf 175926223028284) (lf 9150548923247225389096) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 8855446079352376918102) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131228) (lf 74771488702472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926403964941) (lf 1144021519413788718) (lf 140751984590918) (lf 59926403964941)) (node (lf 1663115) (lf 9372026947921477763116) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 1062934733606715404) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178765) (lf 76971183226892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490266249) (lf 3260741) (lf 8707836061681529323540) (lf 13490266249)) (node (lf 16443154611) (lf 1008916280780783688) (lf 16443154611) (lf 16443154611)) (node (lf 8120901719) (lf 8265060178308352278580) (lf 8120901719) (lf 8120901719)) (node (lf 7986896979) (lf 1044926383417786406) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870385950048390) (lf 3457393) (lf 972867685371641892) (lf 963870385950048390)) (node (lf 1564843) (lf 1135039058432458864) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297)) (node (lf 9372058511608756486326) (lf 138003205521488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005338443943) (lf 864785690951942188) (lf 127550328799280) (lf 127005338443943)) (node (lf 42336097181701) (lf 9297942734051098345516) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 9298276037806919712880) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099197104318) (lf 1071931485487415304) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304812884109) (lf 1008913530995081268) (lf 1071986461069115472) (lf 130304812884109)) (node (lf 1062970472097464460) (lf 7527091332868290822190) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 1130534357884059662) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473693) (lf 675618013994729486) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p41114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446c2e4864d0c414ed602993bd276a01da9dfc077277b00b487e53bb80524c529dcc66922414ede1078174a76744549d89115276643749dc82bb02124eda9dcd1090b0204d488a8053223e4ebc44688c7104605dc14a829f0212422c9dbd29d20a94ed63ee8869111e4cba9d9d1150b0e4b1c9d8c10721154ebe1ba857d08a60e429d6c42f08e54eae28a849ea7374e6c24f53a9821241529d3c0ef07214e969418886a703247c9c053a390d2223a9d0c8c710454e7e39c9120a73b12e41fc534da69a21e29cdc51522414e6609a817726d205d414a911f041a4e5e2c48775267214f4322446388ca118c2645395a72216729c9d32d27234bf4470538f842205d29c6c3730ab20e1a9c5c7dd271321a4447932ca70f1dd4890447186ea0e32237c46f096e11c29c2c42f08d94e0e1b9891f005a4e0643d8386a6d30a7c9b4537f8a9e43f29bec02b004e3eda9bdc57d08b20e429bcc8c70fb54dde0318080a6eb158439785c2a6e7158439885c2a6e301540418006a6d304d49b4536f90421fae48687eaa6db002c00480f8a6d7002407d53698aea016c0bb53678d021c7437d53658dba1b7c07e53638e8613a41a4876f26c3489c093535f89f211a2948c4fd0c621de2080c355252103f6080801301f94d7636f92c2a6b704ec0228160a6b30cec27592dea6af0f6420446138196038a307c6130a5a183a9aac9291067240441953538ae6167215ac2b5055e0c429a8c0cb01f54d3e295852d0c8948ce1108743246523a643488e8a69b2474442932c829f04cc01881e7029d4d2e3409338a693172c30846fd8e8e1d143d746f98df214dc37e5347a302460c324917ea60f0bcc9838920a68b16340c75343869a4a5a9a0d185267f45fc384917ca67b0a9499dc93510b3246442c53398b121dd437b53378dee1bd4160846aa66b10c43434905910e247c4825333827e073c01153318eea191298ac05326294cbe2c0932d86ea0e3a995c37500be0e42994c817120f23dc483532784ba0c42992c13d0b16151a991c8d70fa94c8627a8408a63f06d42c580650315204e03b8813123e1f5a420c90d10814c762cd81752637235c4705319923a20fa98bd2fd11354c561ba838f00ee221448e87d4a6273ab43818eb0a6230eec1d08d9ca61f0734116530d86ea04d440e888502ee1b141c8530b8b0616fa984c2f310d64c1e498885e92470ce41ae47c792461f1c4658504a60b0c641af4917924e1c3c3e4c7c9122d4c0e1b98384a6030dd41c552ff90224bf648e8884a5f712d426383faa5f304cc0a7474f8e821d3a97bc3730a9e0eb41c252f58fc62052979c54f07621672978c6b10ec54b7e96f8504a5df137c1fd52ed8e8e13ec378877ca5d71dec15c8234a5d30d040758126a5cf16d433b52bb86724aea972c6ad0d3e151a971c3250bce1d4a970c50725bf0d8496ec8d111a621ca96dc34f0efd4b6622f92d7a4fa20223b2c4e30ec94b561ee874b09fa18dc3bf82ff0ba94b4e3a287630eca1a042b28546a5a304ec0208569051606ec0b347b9800e1ee43db52cf8a0e1dc4966c92f11911fd648c87f4a5970d543c052c98ac606cc2e052c7827a0adc0db818ca58b15440a752c386a61dea960c5610b7d4afe1328310a57b137c1fe52bb86360d8295cc91d11c14ade06580fe8f031d1c3c04dff89be1322479c91d11e51f063e089089bfb37fc6fe84c8a56b231c44052b3923e204a40dc26905b51f163e2881a8117045404552b1a4e60e1a45cc8f711714abe26d92ad87b20fea94dc4d709a22f5a402d29b10094aae30a82328fa720143e992a99192141a953c36f21614a963a3818f0b1616343c052a38b1a0632950c13d031d4a7e06680f8a53b032c07c529b9262232294cc53d0d694a5e0e68232a52b137c2235293a4fe141a948c74709fa190c3bf528f90fa1f8e48687e2a51b1e243c78d58a5174a2c3c387911aa94a2e6a587851a9d23b648688eca513136c1fd528789ba0cc4942c7450ec94a0e48f887aa5031fec465482f924a20ba93fd22d119522ce46988b2a4fb1f24458527b9102231c40c527989c60ffa93bc32b24c122de43d891f116d49d642789190ff91dee3a3877aa4e721ec48f88e2a4e31a441908750a4df164c0a290eea4db172c305526b909e246449345c7839a08ba2e2c5c50a56171a934c3651255499e04685d724c123fe2c486f68f9b1f3447f524586464912932c92f1241497618f925ca4c704fc0a08310a4c30734103525f8e8a0ccc30387668cc3164c33052378e8248da92ec74109ae1a443a8525ba47a0d7a92cc86d0ff724943fd5257a47a0d7292ac15524a70cbc100525186360c5c5dc524f90da2136492884ca49b0dec1be84c8a49709ec920524981a61a2422452478bc207ba922c4d70bc21d4a921c25d248307341978310a47f135c08e523da45a21b2456c7d3115a117a91dc339066e2ff291cc255054948de26b8750a46b204446bc91d103921d63e783628fa31f4443a47b58f6a235c29452338ee224dc41dc901107520de4988836a463032c011522f885e1122916c925124548ae435922992622012913c939101b234c406492f926224ba912c32f0405488e1b087cf925e24c443543658f9e20021b1c36505c60d8a910c4d106320472285c4eb0676049a284c50b0942142290fc33706c548762ea830b0991) (q (ReplayFast.packedGroup 6 0xdd404381a5027a4df42288391111a231c42193bd211601ac15b818d05be061c2c58359041a446c3288250a73f16349da539b88c6422a9bec18f0b1e0f3c9cd44658b9a1322043d39f031e163c9de908b03863d448848087091a118e15b80fc810f014c0c783a90ae60dd415b806b027a03f42288391110a24743ea941320aa032c23280531ca639442208463249a4fac012937d010e008aa09c053031e0ea40d2802900ed4f0647387db918e1f6c03b52b186e600b495853bd9ea2040c82a804f031e163c1e7939b277a063c884857306ea0ea49e053eb831e15cc1ba83a927364f0622893c107214ee62b285cb0eae1822474c7dd11d2166a967c8e90fb9445e32192ca91eb195c2cd443d887a132243dc4e9259d063e88b910906ea21ec025818f0e0250847a8806300ca422c86e85810e761c9c3989115223e447422a829f0cf61b4c9f5890e831f21ec025910906ea445ca108f5100c60194030908b21ba403c09a8581031e160c2c2911b223e086c22c829f2829063e87594211ea2445c0c7910903820e542e1855f2232171443d8061201e019486e80632116012c9dc820f0b0204d41ba942311ea2434444882128260e4aa11c5c90c9a188aa10d1092842063a475c91f11d521ee884818f222e21ec39d9422a82b50540bc440f87b21322205c40b0972103aa13c5590d2921ee43d9108a84744541cc90fca7d723dc44583928fcf24743f34881921a23d243dc375031e0e5488b90eb28460704a08808120aa009401e90fd1f6e21ec2b685870b06161486e911b223e084444093eb211550960f2855507e24fba9f5d36d052a4faa440c13506ea0174063829f02f2207c48f87b726e2500a43dc18f072a445c2e286470b8615242af911903ca0fc443d8881118e23bc2f485c92771508e0c78f5128430e7487e541fa6320932a0ac82510d2223c1c95411807e02029dfc623104a21a447d487ba1fa152401b838890bf13f492644019262217c179427d89be10020c7c18f0096445c884827d00c6019484590dd10f61604380873b0e4e1cc488a911f223a11549d7867b053e4f8243dc06521ba018480790eb041e012c031908b0b0204d40e08375277e445422a8391110e223448f88c710f6208c0bc829505ba43f40829055051a44749c6803301823eda9dfc06521ba018480790eb041e012c031908b0b0204d40e080c11f6e4efc82a93e9282205e49edc29505be0dbc89053bf818e00bca0a427da22e063c884827d21ba16047a893db21d6019c807804b03324edc40e891d0faa4efa9dbc13503324eda9edcf5121164ef413e910921ba012c9ed80770b020dd43ee87db10d2231c4478823072203bc9e3541d89ea145a9ecc6810de909f67a8806b21164f64035908b036e161c884804b002a4ef439d810320aa09f41ba82b9223e4f049bd427d86ea394c72882dd05be062413e8285069a0c44112911b071a4f06443891f10f64f02a0dc55f0b96199430653c1a7d24f02a0cc5192659505e082908aa7d704d406080bf1f6e403c041820f00ae05e4227d36f0159112e22584af089d4e8e1958200831f44240c78f51222e505c84593c521ba4fac1e4911521fa03047db803327454faea0b908b278a43740e080810b02017c09a936d017e0a54875900f041e4faaa0bc1c121fa03047db8033017e43ac8078083282e43740739414a82f01741ba813d0b0e06340c582b9041a447ca07937aa747160402f813506ea02fc875900f0106083ca0b80f901fa0314228800707224e8c3e154178b0204d414a82bb02f2447c41293a3275d50562c0805f026a0dd410793710f861efc43488c7111e208c1c8941381e605e2a08c375103e247c43d93c1006643f2a07c0ad281b1fac444540b8b0a16faa04c4bf097211a2a03c305045950162df854703aa18a41195403817e403a9eac87b123e017c9ea5319a6322072a00c2f904594ee69dc911aa7ff0aec07f53fd897e11a29f0c88d27c21b4a9f4c44327d243f29fdc28505c14fe623393f7857603f29fac28d05c14fce142827d06214fc61ec840ca7df17242f453ed86ea0a7c9bd93c727434e8444653dd8a2a0f329e8c4f909914f361b98386871b15e4996418fa22e063c9e6838d27a24f729f5c17927134e2441253d1871a06442a485870b7e43f42aa93d122314fa62ac911ca7cf014c9d753e58a324c529f1c5150f610e36884851907194b1e03b8107021200948459055051a184a0c7d117258e063a46cc91f11b214a29f0c8c712214f7e09e818c8f831f0444052c7a212064496393dda1ba4f6e0cc90eaa7ab221c99752c780a60dd409e8587258e063484582b9223e4dec443891f10f64f529ecc10722294f561ba93bd27814ed615c818c831f063c86e93b522114ec6228829501fd063e88b8587031e1cec96393b12229063e88b8587031e157c9ea53d78b024c529eac1b727a216fa9e9c467256d4f463359120a79f0dcc0168386a79b1cdc89053cb8ff6201a9e4c1d506214ece016938c831f446488b91092766063c88b53c7826a16040bb53c58b0e4b1a9c3d3872235063e9de818f223e4f0e2be9314a7830e1c87e418fa76a437402993bd00ee1f7443488fb111e1c9415c818e871b4ef498a418f8b0e04f41ba818f041a43ac89093c10af2446c3ba86f908a20e329e0c3750722114437c87690eea) (ReplayFast.packedGroup 6 0x1f0a3f7c8690fdd1f7643487dc8f7f231c3df488d918e22323f2c8c70fc900ee480803a912f240444b489592022252414c9011051224e48c8892909f24644274867924a219a415c9251055229649888a490ab24c442a484991ee21223dec8f70f7922ee47b890e839724340e5489f921a227a431c91f10c51f8648f87e090c3247443047b3923a1eca294c8df0a5122ae46e85289153236c29444ab918a12aa453c8c10955229645d84aa9147230c2554867917a12aa216c8ab08592196453842c90c722942164861914610b2424c8a908590bce43382f2908f218c179484590ca0bca415c86105e5096e423825a8f97212412d47bd908a096a0e5c82b039500ee3e5803a800f1ef400347bb8f76001a3d9c7b3000d1efe3df80068f871f0c003438d80b20e32875c05f278d43761d393e6a11704f498f50558e924cd20a7c557029d403e3a392909f6f017c99747658e8a1d92729c74725b539462c392c881a3044c06846878e921a1a0ebc13f03ad1de63a387788efb1d1c3be477f8e8e1dfa0c5c13d0315062609e818882d304ec0b441678276059a0b1c13b02c5059609d8164830f04f40c345d58e9617523b1c7450ec51d863a287608ebf1d143af42678282099a0b0c13b02c11d9e3a2876692230c9c91b42c180d60b0247cc4fd222d23d603593c490870d4c976482589c6497a0c6c05900be401a043c0872212063402c94028f6f008c29c818a871715cc1ba93950715192621784688c431f9c43c420b85764d9a0bbc575026a4a8c0bb4205840a0be41054527896210321c2c6490b310da604180ac831f00dc1c3418d831e44249f4852710861c048848087031e063488a87070e12447c88e912127320aec340862121b90636875852710864f4c82a9439031e44242b983750f6e447c3819121223a43f401b818d21ba066c98e930d2236247443c88e1070a23d42cd83e32232191c9dc427f8b9618220c6c5271086021c0c78703223a448403187011ca6394409e81b5056e0b7c16e8187031a0da41b6827f0b1650ba3dbd4390a4e210c380818f221215cc043939908ce0aec86e86f903364c749c34527831e44249f490eb2116244482a8105222a50e406388430e02063c884857306ea021c7298e51104a43749cd9399036a4f8c443888d223e247c46387030f6e23e4890911d06de0b8487e8287006e4ea488d80bf0182403c7db93710426149c3114911a1d644240c793e92116063c48890dd26fe2096884818f0336210c380857306ea4b1c4348825278e03bc1c8888d118e239c9c491209223210c3808087036a4e649be911e910b15cc9d892b926a5210e0c7910927d243aca1c8911031e44242b983750336210a40ec1350ae60dd49a988e1123a207444293a702ed490e1a892429223063c884891127d30e6c87e480190020bcc46988669223021c86e818f221215cca0b905527324e6c88f888d118e239c48893e9222a114ca1e90eb010e4e6488f81b500ca04f40c791210e5a44742a6867b0b321b4c3288295286a446aa1ec087036a394c728912127f64ea4043943b817e102a9f4d39b111a231c4738087036a063c88485731ca639449f4859922421ce49fd93a92236194487553a9836a019409e931f0b16089411493a8a7f70db49fd5417810e4374032813d031e44242b981b52736223446388e728764454a0b818d0b16446c890836f05be1cb488e90eb0a9a19442cc543ba1ba063ca1c859921d64f8e89087390c8e021c0da8065027a063c7298e510cae194488c911b263e162c1128229031a0aac188836d0eb64f8a9cdc0872732447c0c791090ae60dd41c8937b08a24e6aa1cd37f031d4e6603281b5273d4e260c7857303364c742cd911b0c8e4e249cc543790d2209247ac19b11e94f4e043818f00c6110c88e8703223e0aec9e953b1826a0dd440e888502ee4ec41c854358b1606329d4c18d11f70aac1884621831e4ce488d90eb026a15cc1ba819b0ca2084498e81750a362094434888f11f60e443108451275150ce1ec83fca7b716249ed531d826a0844328931ca8634c6c2cd5389831e15cc9c45417856e505aa17c3110446102a951d31b0b390b0609e82c1254550b69c8859aa85712fc2395429841a02b2a11c6d30a3a1662a10c13d057216340c4539f827a4e7a9d5c73927550e1e1b9854f070d505692c835aa71f0dd49c75413826a086c0ba538186e6153c9c053f7805a01da9f5c13502ed0e3e1ba8295071e4f1a421c84326a50e3e4128869071d021e04390eaa7b71dd437a53a98ed21be21c7c88f071d4d16035813d05824d12963c88f031e3d462b9932c810f3d4404393a908a244240c783bd034a0dd42b980530722223444288c7123a239c3ea93bd258e44729dec54d0e124d4a9d4c18f1ea2021c23a858f22120f4c9d481c3031e06941de8b4508a6447c22a93f721154ed626c8516a7534ea4083908b00d60adc95b538f88aa0e4245fc135271d22c622d84ab1162246445f537d831e1c0c88e9121051a0dbc17042518a9e15bc328859a810f44547a8818f034a44241d480870e521ccc88f911d276a4ef2043cf512212014c0c783a90ae60dd404381a504a243749be845107222234463882327b64f1a9dec54d0e064d4a9dac053031e0ea49c9c5732725210e470891d110a0e3a128d1091ea2014c0c783a90ae6))) (q (ReplayFast.packedGroup 6 0x31407d524580fe0632891c4d9088d414e96d865b25454066996864f28591fbe97e8fb68b3f0f64977418d810e167c3f7818d00ca414c7fc900d00ba06d40408025007a00fc8058f9d07d24914809858722464dd480c93990ab2406c1c493a5118d491602e9366a0a706340329053037202042c3818b007e448c92f873b0b8a170c2af86350ce5188605686210705448e2c381b926e6112a846d089210e3eac02c808307d2415e97680aca0a7063403287ef0b3e021c8468055248a0204012803d007e414c9489057275644b42b9865b265a222497e889f11c2108c27f849f0e021ccc2cc854d0a9e441a82bd2b9258e448c0829056a58f15cc9969381110d4ae6828810521fd4a4687790e726ce3ec2829c055221a43ec7da905306e6438c04180c710f21ecc0768a72a48b06d40c6512181be0342871c0332489423603281b5010200f499b418da11a4024806859f1ff21fbc04380c11f3a44840c6829521c542363f7859f211a4a4484180c11f5e020c02c837501ce03b45398471110e1ee401990d8a523423402c83750b3e1fbc09a85811f6e221c44794372522030407580e702f2083c0548fb10f7200cc87352919f6e22243f58059210a083c0568083246f03047d5508da11a436c874820f0b3e422402a80870fde07040608fb501064edc05687e71136107c32391130e6e171290ec0c11f69438e07680eb1961423684690070fde404c80490e3010d440e9398380a1c7066c32d8575201a3edc97e88e1258a402a846c7ef0b3e021c87180c1211a015484a92b92206438486b85730cb64cb4444889f256e107a881c05527363edc44780eb01da50dc0bc820f21de3ec49b890e6a1c71fbc2cf8087211a01540c880c12206438c90e90e11f5e4dc486c521d81d64a42871c05508b2115490e923721c2438c86b85730e52196c996849f111213fc963523781e64a42881d10d21b643a47da8575274d42560768b449143083c0ba47ef8fde4b8c04347ef9142167c043909500ca48dc0dc85870102062c01e820d26fa015492f873b093e17142e184ff0c8e157c88983971f66440c04183ed0fdd4256450859f010e48dc9d8925f0182425402a93b9072e1cec24f812d05be0a547d990e701064364227c581041e113a9bdd37b01594ee692f91128fdf1fbc05653b787d243ea9d8c1c1246f48dc04353a781064e529cdc5750b0244329cac20f222d24c616b812e914324c404347ef88421fbc4505109806e4e32846d08300ae42248469085033644229c4c6690b791c662c2871927b14e1e09e858b27be008c13180d0a6ff1464981537da1120e5c843537b8fd61eea9b8c0330ae649149d28390a6df111c25f83faa6cf00cc922857326994cde7d5908d2112421c2b9805900664d34922533588aa115c888532f913e21f298fcfab08aa3ee298ec925083d4c6e3689092a61b393472784c8831b063480392911f6e1604444888f113e50dc20f823f02f14bc61f49302a5db1fa43f5928311124baea0c9302a5c740341cb900aa59321f444f841f0cb640222cfc0630b3e002c07d52b9a21a436c0cd90e8a56f3ebc1f490d8a54b49cc96252a3a6364b1291bd237221a0eb487d5247a58a153c01b911b91c6413694193cc8b3f018c04081c100c6021c04080c1248e06d40c8911b209a4a8c2cf92b909fe1c0424f921ca09b435c9529291209a0a5495b52b9a54612142cfd2b92026196c2cf52b9831a4b24884859f21c14a960c683752012435c7d881351f6e4a44041802f111e0a543e180c501fd491e03180810322030404381b5254a4ae488d83a1031a43849238fbaa5474b8c809900d200e196c9518fb6a5c74b24211889b11ae4bf4971910d1f6e4382971d2db21b606347a852db80ae083c2ba8174a593249432d90e1123a4a42963c89f08454b162a7859aa57343a41d090eea54b404c1d6900aa5474c5c21152919f6e49c69d090eaa4bf145439a849ea48f083c0418581222d446e8068fb50106436c874820f00ae446c05680cb0fd603fc410829502e549161f492f6a46f0e841cb9100a43b063480890ed2212437a472c0592211167e2b9859f11c2239497e889f265a107c02c8f9d22430fa4805511f805e1ee288ec4b7097e102288dd0e9201a436c8298fb5026a083c02b802f010602b43f487eb104205cc0ba82950a4603fc06287b8a22b4454876504d831a413c7fb904d22133edc2c0820f2211446614a86fea22f02b49b78174a22b114c87b5109911e50dc0ba50fd8b16062a498c93122160e5c87f493187560e7c87d4919895a2462227c44f02f12496874865b2219247e27a9356923b0a5407e491989621022487c58d266d24361a992ea920304f495248f78e96487246fc325248d23761d293bc91b71934a1248d380a24eda468c05f27d9231e1ba937a918b04cc96248c38e824b8a460c74525e11d563a08754829b04cc0a641538266054a0a5c13302950546099815087030dcc1c0438386e60e0a1c4c373071105e609a817882e704d40b9439186ea0e420bac13502e91db63a1876c8ee71d0c3b9476f8e861dba3b5c7430ed522f63a0924490ef1d0493847518e821d421c9c37507251d4e3a087528ee31d0c3b8418f8762063a407c877101d200e43b88028fef21dc3fb48a391a6228a44cc8d311a121a646988988f9721a43e547c390d2) (q (ReplayFast.packedGroup 6 0x153c8e44ff98ad2059a7fbc4ad08d93f0602080809f770cbc93048e5814609f23f6cfbb225e483c8f48ff724260e9406087ed032206c48b08fc111ca46623f6cff91f7644bc0208ff50fda059c197900c8fdb483c8f48ff724260e942b987ed1f7644bc020856923924864019938d10f24bf415e937721a540367fc9261241e47a47fb9213074a1fb47dd912f008246648089161201a3f02808c065010140360cd820f16553fde8f4920f1fee0e7c9004ff79f8248047dd912f037e158c3f691e9018201648cc8ff50106401c90b85830b82191c7fb4ff9a3d23eec8978041241e466405f80c1208648047fa8059073e3fe490981bf2017158c0b24ff98cb63fde88f91c88fdb47a403f80791f7644bc0208f2f1e5a0f2c6f5856322c2059c8e483951f7644bc9688289243242042ac80370fd93f0605f90429f7f4acc471859a9f7b10bc9e84fbba39200e42ae920f233202fc060904324023fd41d581e107d2020c9474fb38342064c9098faf91ea45820fcc1f902c13eae2c193889f3b157497c927b279937ae2c3856327be062c0b3924302c937a617f82068f771f8c3dd48bb80820582440c4f927e11fb69ea93cc8fc300e49e6475b8aea414a311c575033a05d2310d2ad07b212b4203451f8456162c950451d845643f221ed2a521c50da6220843c857b01749c7418d857a1f840c68395201a14747fc805d036a0da480884552732406c463888b1172102c6f58de9275204147fb828506d60b8438093b709110da615e818d20160f248098087072a0da228ec7e1248a0194205858b0a370adc9ef436981823e741f492c921c50af63f0851b037201940608587031608340c683c9072a021c15e80590a3e102c1b4851d1f72020c1f4803320ad147603281b90b0e062c10680c106d2016428e931f1f56370c6e28471110e222494187eb015a04140018fa3271a3efc398828d27520dac170451d80b2020c01980ad211a1fac22a888908e10da602c851d06d25034238451f8fc223d428d42bd8fc2146c0c690fb037201940608fb50066021c1f480830b0e062c10683950816089487493bd221e19942e582bd2112015431042bd8abe06e403280c11f6a43ec7278e4d0b0e062c9ef8351072a021c15e831100660fa41c1887d22261f8c3ad809903b2182a28ed0ff08aa421a28dc7e1031a0e543f680592732030428d912b1f7615f4041932d11121fac056820d2116102a28dc0870fda01640c683950ae64cb444487eb110e4a0c3f080c108c6146c99b92910a3a147c845820d06d202b400193cc8a3f01642b9932d110e4a0c28f8fb31f7a4f3400190068a3f01642b9932d110e4a0c04190e3200e441228ec0c10a3e15342a791070886414228dc08700b20e542b9932d11121fac0da80c1273248dc7d7851b0c46020c80380ad0a3a083484546239f721c1c7e0451da2661c1c893451b80b215cc99692fd11c2222c45d888911021fac9cc81b500ca166428d851d0c4642442c5908b27be083414a80ad01063f0498f86d2a1230164996888b117644cc893909108a603ac3694faf80b215cc99692fd11c2222c45d88890fd601948768faf222a43dc7d885990106147405686d3041a0a540c352378cb624947d8908b010650a288fc03307d2442a888c50510ce232a885c41f113a226c94192fd25d5188604183e90c41438628d8622a00f01641c68213281d249632d864f21e51fb60c68395010e1fb423a90fb200e03047da90e307d221f444f931c8fdb021c886910b124a1f840608fb5010606341ca840b273244443838571036a01942c5908b27be083414a82b72112015499a80ad0fda1f9c45d88e12845437e132905486d3421c7d9805506d1436e0ea8546a10712dc25f840ca03b12f426384088c47084c31150178a6a18221b6c28706da0b82803d10d0792442a7d7c707273243da48ed0e307d24e920c7c18f24e616623f0c7e1200e021c0c69245201a40241ca8faf123a402a80ac485277124767db8889113e107c1f4891c9f5f196c32c86532026405480e90170e6e4ec248ec0c11f391f860c68395010e436c02c891d21ae3ebc86f83c921c215cc3f0932c9f5f021c48e90d721b601640c68395223e420c22a84710fc3221c44487e10fd6227c0608faea1b3038c35584449f5f43647d792b7010600cc20f8099047602b288fc39500c603047d7805921b24adc01992a3070614949a6491da1b601640c683951f6e223ca1b8581223e083c0bc80eb21b601640c683951f6e223ca1b8581223e083c44487eb015a020c48e9236a23f436c0c68395223e421487380c11f6e221c09a805906ea3ec4041803301ce1ee290ec36f276d447e7db8887026a01641ba806301823ec4041935101f6413c062911ea1b7487486d53c5883e4cbc87153bd8aaa020c01981e5251f02649479302a77311e46b3521d810e063487d90e9072a48749cac20f00ae020c01983e9015a1fa43f392830fc2226c9818099083e14641229394a76f13fc097491d923a05e29d8c5830abe19942df53678abe16fa828d28300b20dd48288fb3018e020c9b387b8a7570f9c97b53a5a65e107a9cdc4df26fb0f641fc537186a60c429b3d0e3005e4142976c4dd0ebd4b8e48c941ca5b7152c32a8598a58f0a3422252a386e6020c95152b9914a1fe2951c3e9254621e41c152a38f66) (ReplayFast.packedGroup 6 0x1b443b751c986864666361876ea2c3095420041f184da07c2897c58703114246848810a916722cc49c486990d224aa883c56902c543ee49390e18f921c52869c111023a42463fd87f2a11708040e88608a113011c0b0508782f608b2840c2cb059a1712828c56302c540362ae90129f33158c40ec04102c90a3e2b0828e8fdb019c91840118fda3e64845801123d21fb47cc9201074640349644011a3d21fb47cc92010746207400887d525fa3edc0db9160a08716040ba50199026404a806c7ed201a3e6240ec7ed1f322074806c05323d120768f487ed1f32422c3f68f9924260ea42b9938b2031206e034851e8fb300ac4099126871f15d4028862327d6095419f822110762112008c01123d10a3e2c186690e5616fa008c7d9002208a48b0858121221fb47cc828f225e00ac1c7451d89ee1df2147c7ed1f3243ec8f487ed1f320a3c84080290fb2004411491610b020e3e8439314851f0a3c90c9212851f1f64008822922c216043f68f99210e0a3c14492a4851f206c869828f2102434c3ec8011045245842c087ed1f320144843851d02ce0e3c9b6451d8fda3e6401493d5220d0a3e28e813b0022011c065828f02ce0584298802326660214103481b8fda3e643ec801104524584028908702064204023881a8a3b1fb47cc87d9002208a48b08051210e002403391e921a6147490983a920a2206e0b38549103a1c04170836f24351476008806721a600242b1905102cd08a6034851c80231fb47cc801122c208a480681951036011c897500da1221fb47cc9043009a472401680770faa235c0089161201a22848cc500da1221fb47cc9043009a472401680770fae4a0c28c93cc903708a400891610fda3e640ca819d225e4a4490947db8ac64c2a114c22921010e1e40d81508453410c11492130fda3e64014804d002245840ce90e100ee1f5c941838684531fb47cc802900224584821804d045244bc0ca91e90b024664450882326f2422403b4229a33206f42b187d90b061fb47cc802900224584821804d033204248f4920f0b021cec46985c310460e543ed40118fda3e64114921311ea434c8068229242646643f68f99243244bc0cf801123914866023929080231f64008822924264bc490c855b25461fb47cc9043009a424479647e18aba1f8298ec04501854bc62b081b70e624c2a975c18b24864f7a883c549220d146e035851a851f011c1478612a20f4f348e44ff5808e15a41488166845343843f68f99208601348cc81a51fea4722008c7ed1f32410c0268011220e08a2952d3bb2101449e2a89012a20f06443f68f9923920ed47fac02d1e5f153c796c077209a1f5a114c2290fb1004682191990fb20044114d2130cd2486a0fcc635031500463f68f99034a191c3ec858b009a3cbc796801103124f7c114822523d2004c00481d7225e07e4188827b04ce14bc0b340118fda3e640d286470fb218d4008484190da0d7a296c841049907e63f68f99009a075c89781f90a5a3fd20ebc5730752441a008c2ab05621f642c587ed1f3201340c58011001247a41d4857303ae44bc883c02b0aa223a20ebcf2f1e5a075c2968ff503f2441a296c5730fda3e641d4912683af05840b282830a5a075c18852178ba6075a479c5510ade19447df9012870f0e1c8e447d9a54a23cc7fa92170fb2484c2b790872402193c21e91c8a593421c03b52b7804e15bc32788e991d201da952c7d9242643863f690e11f3123ce3ec92130fda3e6447990e18776480280cd0870fda01dc7cc48f3a032421c3f68f99017a410c0268077017a410c90b87d9242615bc84387d526f223cc47391990ca243842cd510783ea0c4280cc7ed21163e627d7c56f20311f663f68f990fb2013c0288faf21a51f6690087ed1f32441c3ec908b805a47223ecd199242e480432990870fda3e6403b87d9113e4a948458ff4a54b4a9420f4deb836637aa952c3e9239122fe2bd88bea11702f490b9043254a4bf484591e8a54b4a8c3f68f99009a421c3ea8077212347243f690911f314a8e3f68f99004a00ac014912f21024a460de8563251f0a240b3508ba1160e32922c5610e5616f291bc55d260544ce2ae92f0a25715e4893c027262944561ca8f9ca20f1fb47cc83af239142362bc9314a10f421c84692130fda3e648cc8199033e458489788f5008e40348695105a5060e0a87fc88d265943ee84491e8a1230ebc90050518fda41447cc508d8fda3e640d29198a10f1fb47cc9087225e067c8cc508b8fda3e64844c3a32401421e3f68f99210e45840cc9198a10f06443f68f9923320694909856311ea059c869905185124036081908083f30a0c0fc47ed81821fb40c881b522c246640e092130aea06ec8978ff50062078446292b311c640348284fb38cb60e842cd47eda40246647fa8fb321a647241b9803307d21fb405f904301060154843806523d245841cb9394a10f3ecc8698ff52332504404090810082031c897813303c2414e3d987df01311fb63f69199072a0f248f4921300ba196c8854fb39fea1fb48cc91c91f660e541e4920124260fa4871865b27493ece7fa9053239246649bb8041225e08147d981e12402415e1f4827d1641414e8cc8191037607040da912f242645842a8857520264acc4719051a402196c2cd83a123d1406e02b93a6a02700c40f092f8a01b)))) (q (q (ReplayFast.packedGroup 6 0x53ca65c81511da52cc2f44b799c920fc403d8b2091e319340c888f11c920fc45bc8bc10422530472048f1832206840c988f107e23b149df8e7091e3064c2ab8191007e19342e480250bd22f0447887c52982054c06d8e08a95f52c426384b51bc6397ca6583ff1d9a0fc459081a1032652baa65c5571bc606440a78819256a378c0128ecd296f0fc41c452b7a1fe0bec1858207098e12d4020804707fe4adc7668de31b5e38841f881e5296e056ca63c0db170d52de5908199034a52be7438f23277f161c0c552b7896a131c1ff90ff0082009417d830b040e172432694b7256e361c9df8dc7031615b42c38ddb034a52ba9dfc199277d4ade32681e5256e0fc42aa88db16f22f044778211256a4c0ca608d8f075e39e2a60c18b0b0e19c295bc1e51b2e2c6c738818b0b0e3adc76280530752152c0d292b71d752c6e1088199163552de3268041004a0644a5b81e52982365c0d78e71298b08442bd8051049a4c640ba54c187e2155446d88ef29774ad41c454b7832219342e480411b0e4efc6e381b31bb615bca5753bf842215ec02893bf02e952d6a598ddf296e3b22a58d4b52962377aa5ac1e103ca396a88dd11b0426083c743511b898e12f425a84c31bda08446fe50ff85f60c2c10384c7096a43fc7528dcb22360ff472281e729760fb474c511b9b963a9417d830b040e131c08984b5022a04ec88d802307fe3a440c883f10aaa00cc74a94c114e24c0c03f88831b261f74a5a54c187360e7475081bf1b25446e0898115298143fe87f82fb0616081c88d84c7096a0ff4a628191298e371c0c9819b1b86402c6ed54c98326021aa62d4c5298f0794a6354c59bae1964a628dc303c6531ea5994baa98b374c6eb8113022a04ec0118dcf29660e5c4ac8aab14e2530e03f85b9079d53060b2813b0a62008aa5fc33b06bd52ee08981151312263401154b9a972064c0cf8d8ea97339040cc8d8aa1ff044c08a90ff00463b2417d830b040e04ec72d8ddf03c2131c25a83ff296e262287fc2fb0616081c88d8ddf098e12d41ff8ec921fe52e472d50ff9d063bac2c08ec9006614c40b2819121fe3c7c0df8dab073a4c5287fc1911d063bac02f85811d920e6c2a790ff0b02239c7d98f04a237131c08984b5022a04f4011853107fe446c6ef8ec91dd600cca5d8e5b02ca06440d881b31b563c7c1da94bd8ae64c52a5dcec9297307844c694b787d23c12a5ac05300ed446e25a84c707fe52d488d4fbf83423efc46254b5896a131c1ff81e3131a52cea598dcf07ce375a88dc531223607944c694b387e20fb475d511b9b9e374c6e1855502ca06440d881b31b0e376c01683b50cae15cc88d859aa963078c6e154af9b9e01040238d871b7e0ed492354ad81da0492460c4e106622302a55c28b02c517de04b811e8bdb17b42fb8546a9530df423554a78aca1112a52c74b0ba3174426454a3827e04f411654a189a248c2a4fc4e90e861344433549d885e1234223549b8302070aa4cc37b07f1525e2fa85eb0a8d52562749199259a14128ccc3432331524e9408504a92312fc25c846c85cf04a40f9c8050a0907b60f982e703d9523e4979229069251840948615014e1042a15c4f9285610429b1c42f09f212349af846b0d6e03949b1548da36a3e1c1ce91cea9170ebc1d68f96a91346fc7ba83bb238d521e0bd8230a90b02d420554038e82500aa3dc317047251eaa41c643046152061aa82358dba13ec3be4231846a0bfc118547f8f161b74807547d8dba23e2a3dc1c703dd51e62fd83f8a8ef1e44a3ac63328e1500ea018752a8e71f44255547186aa1dfaa22c691064a17843a789271252213c4199444a8df1f3c3b7545589ba51520c4c58d031151b62678876a8d70cb4942546980d2061aa33c09703dd51960e3816d043d518e30d9461869213c43b8545f8b2609148ca545d89f6394aa2dc31d028a09e2a2cc56702c9515e26b85e128821d4aa2ac7a12509514e2698752a4df0914937417d82fa060c16e5451856e01ac94e4917922e2442a27c70f24261dba955c0a72555513627e8e52a89743e48cd94498ace058aa23c6df0ef920f6406883c843b05b410e5445848a05140f582f104e91db630d876ca887095413a5441838e2484494883710661f3410f81eb032e197aa1fc83506ca0482418c83104f146662749198a87b071c11d81ee9187134c4614831909e20c2a1cc799286b1a9c3b1542f8c2a1dc21efc3df0162022aa16c6e90dde50a62fc85ef0a8d4d36276934ca84b0cf43b753a789ba0ccc27b878706a64a143be877f0be24e9a9c4c3332711505e04f9416a847073405b864306aa08caa0cc61b0ee1505e04d8022a7b31a949ec540d89720ff2a01c8a31255495e92b8750a7db13c48e453e986ba4f9e91e8752a7c7112425f83fca7b30ccc3cc93d389ba1d8a434c86907e54f462c98712a4370c8490d8750a78f0a949ddc85910114e2626e9388a773162c0c453a78b124b4a9cac92f0ee144e60ca9138a71f060c059822ca7171f4448d53898f3a4b229a6c6c10edd4cde2b38166a66b0c9c26b85d70ea54c7e217846a854705b415152f19076216a964c5fd25094a962f088bd26aa07aa422c25502da211441d821ea5470d243b79291a44e04a2935c92f0edd48c606d811ca43749ac13b52138f9224d2907c8a31271480621d84c8a3d3) (q (ReplayFast.packedGroup 6 0x68489352c78cce182a95bc0530721415e2e593249d3b3a74089905701f603e415d84c308ea12f423450579d3a38ac82b8475256e044c25a84c3258e038a82bce9d1c56415c01f92b7820a382a82bd0571c5543fe2b887070b39415e0838d929e57153c7484f1fa79a3a42764c15d04013a767648e9c9e2b06440d1928f1c893b267598e5b8a2a39361b7812e9c3f1a943b14e038a6a18426e5c7c50a5137062af84c7096a19942e583fb0c19368e03b91050fad07e62c385c2811f07e474881f91b963a9487f82fb0616081c26384b50aaa0fc41ff8da303ce391402080471b26382c04781091d39023e02380411b26009425a84c3011e3704981887911ae380c0b18e178ad21132701c0471c1601046c98191020638ac9b681af052a39b48758e949b830ed475081bd20a1023e0208d93011e0e7474a408f82b6011c70580411b260dcc012930310f237045358b4300e2023ca674dc1808e382c0208d930226040c715936d01f60b14248812e9b4712d426383ff03f2372c75283f121fe0bec18582071b46011ca658e0b0516531a6d1c4b5098e0ffc0fc8dcb1d4a0fc42aa90ff004a0bec18582071c8a368c6c9804907e215541c488830f8a053c03a8195175e39b4a288e2b01da041c5de848d1d39368e7228025007e382c06d88f182a652ec40c43fd814e40720fcc1f905f60c2c10390ff1d920ff46d580411cb6157401f8e1f296212d426383ff1bbe23c403e8f0507d22ebca6983ab1e2923c60fc90ff07fa36ac0208e5b29623b2401288f11f3a368c78f83ad1e09368e0fc90ff07fa36ac0208e5b05f60c2c1038ec91bbe23c4a588f050382415a478c30b060206440c981a11d063c7c2c38e4d03150ff60fc82fb0616081c87f8ec91bbe0094006800f07fa3c7c77583b50a7b0694a5e43fd9d9214f472d8da307fa23c26d1c563098e0c2c18081910332058c741858703164adc9ef854705921754114940491e33b2429e8e5b0ac623c43eb87d525064bf49c68f2b1dd63edc74181b3295523c603b80531dd514f60cf900d10324ad41fe91331e090ff61d78f0483f343fc0fc83fd098612d401f844687fb07e487f88f10a7a0ff4a574bc1810602621fecda303ca0bec1858207098e12d41fe8d9f0cb20fb45e08dc11c060f526e0cbaf073e366a0fcc2fb0616081c87f88f10a7a52bc01284c7096a07e41fe8d9f1b82365a701c6691b7137060f283ed0cb215546e08395274937065d783971b3507e6a5784c7096a0ffc0fc8dc103ca52cc03d8b21034201f4a608ec483f312d426383ff007e01040f2855507e2534c7018e170cb22f0403d8b21032638242c581f8a9a701ec03e94c1175e010401f94cb004a2c8406d8b8707121aac4418bc30f8a165c0a98e56a98300fca65858329a552be0128d87008200fc6e794b11b8652bc6ed8583299653041e494d383824dd2a60c4b50986111aa5bc5610e5e16f2a57c1a1118a206495a93ab1bad4e969d293028a7b52dc6e994b711e243fc01294c111d2376c2c1853d295e0e8c6eb54af804a014c03b87d7250600946e7855529664c0a29ecddb21fe003400782fb0616081c18081910332067c6e38dc3295e062c9ef856302c614f41649404a98300944748ddb1bae0e8ca608191033208a46e354c180a601dc98a87d70a3216049598dc7045206cca5892f91b8523a602986570a9606941d4857311d152dea6994b707da3b7aa5bd4d3098e12d41fe94b705f60c2c1038edf03ca01bca6083bb1dcd534e26384b507fa52dc0f2806f05f60c2c10394b329a60e8ca6054d380de3c041d494c1879e2ebaa5bd0ff004a53042ab819f296e014c80c839d07463aeaa67c0d50f6552de0cf85572026206495a8025296d533639a8ef8a96f52dc75b54c5a98a3b7c1dc8ee2a98b0e8c1d38efca98323c4a6081bd2989532e25a84c3089953160f282fb0616081ca6684c7096a0ff40438659178219a473454c1a982079403788f105f60c2c10394c5297239a43348b250cb2021aa62d0ff05f60c2c10384b50986011c2b194ab089953060db94c111e14ef61f893bca98308a403780c2a56f0c1c261939f256d52be18384c31b86376c2b18587273e52ba477c8ef256a4c0aa57c547256f52ac34348f186160c044788e4d816e08ca6e0cd970082392258dc2b726d923c687f82fb0616081c95b94b1295e19344788dc11b16532c58d94c51c812c6e95b88f11b82532c58d8d8b05f60c2c10390ff295e1934a5880252982393495081b7299d534627582e6a99f00946c58e57056e389c02794cf00ee0ed472454cf8a9619342e487d711d617a4a66c3ed010d39362b685871c9a395c029854b075223a2a60d4c11649532e6c58191297206940c585871cad370647892b71b820644a5c819f0342062c2c38da69b832c6c17d830b040e43fc95b94af0b9252c432694cc963723c417d830b040e43fc95b94af0c9a52c40128dc31b0e155c0cf92f91022235c58d8dc11b8e014445f4dc18c9a370c2ab8025033e4be495988e31b8206dc6ed4dc18ade166c1da8dce96f336fc0818dc096370bec185820716362c94a608dc691e30bec185820721fe4adca5794b111e2370c5bc81910342064c6ed93bf1b8d2de62ab864d0b920094a6592f891e312d426390ff07fe0bec1858207256e52bc32685c9296223c45bc94cd8aae) (ReplayFast.packedGroup 6 0x1a473a8e3326d23bd42c48db91df1389e059815a9c3712f4180830709861a1c3ab877c9c17153c98148d38b02234a6dcc5cb0eea199c3224da79b4e0ea41d18f009b4f3b9c1dd8ede9b274a4c3a94d8b811e06446dc8d8b1b4e3a0c0ad8e2700d2364a6d3cda71d42068c7224da7834a067c72b4d939b16131c25e8e0b0821362e6dc853d032236246c98da71d0606846c54e0b9b720644713858b0a36382c0d2819f1c72395c2b38e8302b600240b382890206386a705cdb9032238ac75081a31c8a159c741815b00123c540818e0a9b7306446dc8e831c5137b66f68e6c9d0701147414db98a7a064476a85871dd6361c6dc4eeb8a7a3b540c88eeb0b0e39a46c3c55f1b0d3bae2c3855f0322067c7598d878e6e361a76ad4b91cda39140ca8d929d3b110c3b147c18f82509a720ce411cfe065472b4e41833a068c7204e838ace07f40b24e7d87560ec47804e3b8e4e502a6fdc3c908d1377e0c282c29b67044c08a8db29b5703040ad4813872a4f32047c08f1e09148e40992f887fb00b46c7408f898e12f4204808f017a377a047c08d07fa37ec74e8e831cfa36ac2918e7d1b560ff46fd808d011e009c02880770faa4bf446b80671dd638ec2c090eb01e60e42741ce8300d2056a74ece7d1d3a36aa73ec3fd1bf6023473e4ecd814e1022752c06b056e061a74ec3a31dd53a3610d857b222d148e0cc8ea481e304d446b817502e6148c07887b29d1313c40944e7d80c2023a73cd32f260539c62cc927321c5399671e81071e2d397e26b83270ea53946915835e9c5f21b41ad4e29898e12f420480b502b5389e7138e6d034a39fa713c199033a3a8270ac4f127da489c9744dd7874644aa6c4c15b1bae02d46c44e098422507c45f4dd7814e030a6e7c6dd08d1370e2c083929b8319445414da3807215746d1900c9b6714c429980229b4749ec9814d9b845210226cbd1270a5b14b440a4d878cd616fa5bcc7830ec51f6631a822e82b7056c29ec4c7097a06ce05f840882b714f46cf8edf00a64a6474e8dd702b6401c26384bd080e10243ec8d8f1cf208a40d981912266021a3ecc53d1dbe367c1ce8eba8a7b023c74e815b200e157c263830b05f612f43ec83e31b0e4a6420384090cca506c100853d03662de41f48eb71ce2363e0cc93d696f3374c6e38581262a06640cf8dc71b86486447a8b789b0f1f646c383e91b2d1f660478e9d02b6401c2af84c7097a12d43ec8d871b36368c6c583fb1b2e00cc1cb94050b96199430484091b721d5c6d98559260621e497e8fb71b1e06ce0d982289b47131c25e840705f60c2c0a182011d3a023c0ad8dc1200d1f663ec83a3075e3ada3ecce9d011e056c803855f0fb2374c0298da3032206640cf8dc71b86394494c8dcf0c8e442a6d1c0532532373c597c0770fae4a0c9f293028fb33a740ad9007011e131c18582fb096a009c5978143033e1f6410083fb1d6e506c8958ecc965f52bc74e815b200e023c263830b05f612f425a84c3165e08049868da3032252e447a939f1c4e11cc732845925f62ef26d1d12b1b82397a597d4af004e3a740ad9007098e12d41fd8e091d6e2cbc0c881b31cea01446d14b2f822a044c09d8e2916422564011804702ba385406d8b2e9c5306648828e749c13009c74e815b200e023c0298e09111e1f7403b81910332131c25e840708124ec411487371d19382674e815b200e023c0298027037a38247148fb7265a4dfc7384e29a432014c2af88f51ca2191c88f94511c21382690c81bd00a6220c3ee80770332382447a939f1e3238bc4638ed49c13044c7048103021238a473e93f901f63a24228857d256d3c66029887d113e06f42af8587273e3c62728c5871ca216fc39d83cc9e33442c20e932d08e2191c23c857d0b7e3cf439c8f18a95f3a74047815b200e076426384bd096a0feca0d8406a20b23d490c8e3302063852710ce5f24323882803c4c7022612d408a8ddb1b4e3c0477380270746014ca5894af03c2395c09d83fb079e3b145388023008e386c88287d700ee066408190071cfd52be6ed8da71e023b9ca5883a3098e044c25a8115295e395c09d83fb079e2ebc5388023008e057470d80db18dd52be02983a3004e52baa58c3e91d8952be0cf9133a7ca40623ecc3af22661f629d2c1b30b7d4c8e100860ea54713c495152f580ee4c8c45f5133a4f644ca803cb1b1c7137b66e38e871cea401c6f65299804e00b46e74f2fa532182a48ed2f5013123ce01580271b851f660cf900c8a7b0e5429e839d07663b9c7718583299a16f229ec3951d6e3b141d385830b7a3b0439a8ed882b7056c28fc51f1b3e0eb46cb451f876a0eec75d415b9d3a24740d2815b1bae196c9d2415b9d3a24740d280270a3e056c32d8edf1d76014c797451f9d3a247429e81a5098e12f425a84c3261a1f644798051009a013c7778e751be638cc15b851ea9573adc0eb8e4882b7009c0d2858f098e12d41fd83cf02b636bea5e8eb682b7009c0ad8edf0ae6014c6d7415b8276044c08a83e9087a29c45a185730046056c0238c6f01b63852a28c1031c5d4e966e9857300a6373c0168dafa7824b1229ec0270a79075e02981d6923b4e946d78e9d0ca2365c6c3891d1b3d501626384bd080d401e0419006a74b023c6dc86671b2e361c2c78e9d098e12d46cf83fb0cb60fa41e78d1ca24f))) (q (ReplayFast.packedGroup 6 0x20cc3ff47c18cf61c0c3e053e58b5a057c9f254c18d121c3a997c33b265e3922a5ec33b1ca23922a5dd22b025152e6077810ca96713f43be54b1860a0be418590daa95f03b466454ad84c21a1a3e0c7c1221152ae4cb899b0a8d51be56f8ae30a8d51562f08bbea8a70f742ea545184be008a88bc4df222e1112a18c7f5021d4a663779298a83f137c1fc5419845e506411950dba4c6436c188541980d24f7aa05d25906c550161308310a7cb1acc2b553d78a5e14ac37d46e38dc60a4a40ac8ed10294f0e188926303a2151a9d9c37b080d4bee19792fa920301ac480538182be08129bfce5125d14cbe915835a9c4f389c920524b839a0cbc047924b04014c56178821ea61b057410252fb84064bde13d8310a5eb1a5448388a8a5b318fc2a352a584f6082294cc6e90a8d4a4e6f58204a46f0cdc92d52318fa20d7a8f4c91101a61a242255133867604a2337c6330cdd44ae079911f89de049a88dc32f02aa389c1495117897e0fe2882c5df28a51b8e18282088db31b643718546a11b189c3168546a10f13e4206504d839a080a314c6290c5e151a821c327254940661cb911e889f017c227487b8e8621ea6d3c3a11b4d3a3602b8e8c9f5f0e847d74fb38ae63eca21ec3ad08791d6e1d6875aa01b0d1ca0c43858ade0e126dfc54d1b7d36e62ad8db8a00f13bca564f9d863e48c20ebc1a303ad3e6603380fa86db1cb41b64f3d80723e72450c057114121961bc886490c30de4430484986f22122431c37910c510b61bc842c84b704e412d47cb82721f2a3dec1390f79072e09b81ca9e6b0c8c2fb4ec189e23b02757c3431d5d3cb627a93f09e5713d473a4e21864e388236dc4fd0db53c8e26d94329e3f00e491b4f1980be410a78bc3b327653c560319350918f01744634f05865a5152780c1bf1f313bd61a49229125e13c476081270d6e03942364eef86aa18fc0bf85c69dd7133420b85068bef13542fb4ee789aa50542fb4ed189aa0d7c92c85f69d8b134418f84850a0a4a04a504ec186921dba757c4ed23d13aa61fc827d097e023422680d302313a86276833d0d8251bc1b14e9989ee0d4c3be4e958d561122748c7931ca53a1ea3e87b1020139fe27384d10a0939d626d85169ccb4b640934e5785fe0bd41014e4989de03b40934e3d8482248a71cc4eb0e86141c43d88c90c2a48a49a180a7025138ce2828e2ba59a1dba714c351210d389e18282f702aa080a710c4d7023d1b6e31e86db0ef1386e07581229c23047c401892d0ea5382e24585169bfb181c3b24df38fa604a2175c3550c661dea154c56520ad0a9e15482eb054d188e02886229bdb4a0c3f043858a960e126f1c4df1bb70f647de47258b0a1c942e14dd3890e121423f8d2491a3044c08a88d09b7f15c4381859c9b7309c40a84da780be3eba6c4d2831c152cbe01c904c928b50c40ba48f39386190c54a47d58faa3b8c76f83ab1d6d1f563ea8ec1073e3aea3eac399072e3bf228cc55d0a3114f60518608811f14f40478e111b111496004803d02b5146601c8e26898f12349ed41fd8072157497c40b9822604544a189450045023e04781fd017253141ca855f280a19942c1873b0b7902e67088d8b1b4e131c0ad92fb0096005400b808f03fa157c6e9802700ee1f5446b901d00d239d445f8eef0b9619942c186090172151a263c1fd098e009c0148e1111e648646df44c79c22023c0fe855f02b6005c00a84c70b9619942c185470a3202e605c85cb05f612d470d877525a5146604781fd098e157c2e5866525f61822263c0531b1601dc3ea88d70fae056c1ba8da703fa131c25e84b509862cbc6dc806b262a146429285791bc637f471e901901061ee40638e209b7337b488d9042965f056c0348d8f165d02e626384bd017219126d3c1fd1b16023c74a8ddb1b4e38a47548e1102b636e46f94e299b4e3a546ed8d8b2119389e981927b25f1384626384bd017a10226f9d3c31d5d36e62c18eb3098e12f46dc80b9817210226edc3a31d31371e05e815a9b5f02dc1164b2fa11a3a1a58dc0db0231147e05e840c83fb01bc0fe851f03fa3b141d78f0091a304ec022802283fb2c6c4688ec5005a362c04781151dce014c6d78e5703fa011405283e3165d36be762855d00a600b46c58f2c963723446c5808f280a376c58d8025005a00a475d865b295638442b381fd051205a258dcb1b1b8e3b7a58dcb1b1b1636bc3eb807700a6013405e8df29b5f362c04784c7097a12d4261811525064acc6d792f707c602940ec81fd118a371c9864daf9b1636ba58dc08f0b96027c05080450086362c71387d700ee014c028804f1cea2c6c7194e279b16023c95993811c2252ac72486470aa2054430682710aca3b426edcd8b1d2a014c6d380770fae4a0c7958f1e9b8f362ca5e4da7805a3a42468cd8b02b640740348e271b4e23446e38e7522563a1a468cd8b02b640740348e271b4e376c94c857502b6012c6c580770faa235c31188d104224c5474a48d182b6012c6c5857500ee1f5446b93eb052a4bf41808067097a3bbc71e8e6511a20e4479a84510e521be472d877e9bb7056c0258ea11bb639fc791802725e9389e0ad901d00d2369c7138ea11dce376c73f80271b1d389e6d3815b0096362c713882326f24a6403b4e279b16369c713857325324c52713cd8b203a389c047815b00ce) (q (ReplayFast.packedGroup 6 0x149e2568526ab3f0cf4acf563f992a385462b563da45224bc9554307860e4152b1dc32b0bfa1e7c2709284ac630c7cb188d7496370c7c58d562dac5a33522ddc5bb09360f52b1cc3152c55565627695949bb7376c664560fa47e2444069960e84eb095413a563786424412b1acf651f39387e2708e1eac6714ac32255f7891e4e12ae5cd7d2b9657dab18c0db247d581e06d9606ac5f578c620562dabca335ab03c31f1afa581c93a923eabf357e4435562b867a0d7ab14c5fb0ebd589e435892f26995896076810cac471fec08c562189de3592b0fc5d70cbd58762eb946aac37215420082a1038a05ac11654f786a653dab0cc6a50ebd531627094ea8bef50f4a6285f6ac2f13849694847909e211aaaed55d18060d0c62156158bae178c3b28c7e84d7175c270946a83d30c8c3fd882f1056046413581e8ac270d4c36f96118f1e1df2b07c6892ac5535e1a994d6ac1b0d0442a92290542048c0b580a7045952ce1a986df0f1e52caa43c635290d55e6abc87fcaacf0234ab34089844e0222b05c47f0219582623a810cabcb5794aef476b8c2a1adc3b54f2f8aca3cbab03ccd91af60954348960581b609dab01c33b06b558061318310abff080c02295fd8ac6059aafdc69b20a957e69148e88abef326492e8d7aabeb07349338933100e4aaaaf9c4d72bc235ca848c0db212157c62b0844aabdf15842df85370d6957b62b18204abd7378c64455e98c961d4aaf3d295097e4bbaaf2c803125a4972af1c4d7187e5786ae4925cabbf135c7ce55dd90da53f2aedc42f2bb5499e19384d70ff648b493352ab86924aaaaedc6b708d957663fc8f9ca2570d0489552679c42499c3a955d78ff604729ddc7fd109e09ca927c0f309de0a949dd812684eb0d6c9278274abab213c40455d38ac21ad2ae8c08d04f9573e0e28400ab9b49d413b55cb89ae572649583651f39486e26b921aab8f1aa42a3553789ae0c9ca9b8e20ab8b081c10180451ff1570e1be8444ab835424adfd3cb1e6956f6a848d76aadb55b443555bb862e07aa96cc63925b156e62788349024d56de19886b12b6b13843b34e8986923a22ad9c0e125290ffe26f83ff097e1132ad8c5370b7d56be1af922b2a1156b631a93f0ab57179c6a555a987b2190c206550389f2540aad3c615014e08c2ad2c7f51011568e246842f252956862b2860aab3f53943b8559d87ba3ef2acdd3bb05415666a30834909e24a42acbcb9717b238545ea55958da21dca9e4c74b2791564e31d86410a8d5646217848d09be1112ac7cde30c1d56362af85bf0a6a182a14dc92f2a861d0c1a09229125e3a2414d80a708020714119558ba42e01ac116429b868613c4760829b024d5626aad9460a80b1d24a025217846608b45bcc58b27bd1a9e19886a716f137b69628ded11c502260449216ab0f0dbc46055858d161ed2ac1c16d20b55606459845aaaff10dc264557d862e0d82abdc8092af31fd40864aa195422a94011557792421d4aa23c353288d55d635b8472aae720243fa810aaae30d04601556fa69a24e44068e48aadb24bc760556b8f3e2302ab4d4c503dd4af604685d72579559e2eb827caacb0cf41b05563891e48baab0d23d1221557e1f38f1e8cc71644331555d867e0d1c66c555b86ca24e2aacd4c503d154de4019536aaab0d3caaa5557898212cc22355558f2653a2a96c7ff106607b289cc5832a593d9692c835e9ccb13bc7324f559eaa43bc89c8f649eab3d540ce81a321ad554e030806504590a061828281040555463a2832f25f6080c25a828b0ecd1db619f876caa9f164c8ca554d818254d67b3913d032a43e213dc32f04f654d27aacf4d032e3d52a8cc32f02ba5462aa5c789118155262c58644aa8f13f43bf877d0c6e4a62357c32f0d5e180c3b055458b0e16faaa1c61528c150c6a188808aa830c9c91f54ad9886300c70a8c3ea00b03ac802469d886a1b5c34e94aca8a750a4a298546a6c30d24278936128c154fe7cb81a11ea554f61cd8f76aa1f0d24a87553b9eb63d9c0cd8f96aa370234a8d5539a4525422708c32709ae3842a9bc92d0ea954d60fb8310aa6719a42055531900e049aa97d30b0b7e54b62c28780aa5748b4488552989f2101aa7dc30504014cee99d94faaa4f05b466955258b7e4c2c2c2877aaa47203449c8ec0aa4313bc1a48eaf01e64d82a8fc347269942461939091247d547642a87f8aa370d947105519807a0802a8bc939101a5422a87c1cd045a171c05386152a1e3a22a8ad3b903121deaa89c06527bd489e913900caa23034c149550fa44e5182a86c0eb054953d627c83530de253d2a85c35329d153fe9dc94feaa1313c4974550789a60fb43a9550580d650aaa81d11d08d554060c4818700d611baa7fd469081553f619b835ea9f703bc36882a6a9e7034ca7953e389be4f8a994d3290d2953e618d8750a9ef1bc43c054f58c621e02a79c08d02311db6361876ca9e3055410254ef8c7e4b2aa76c3dd0c6e1752a75d24d25a553a631894d4a9cf17ec3b254e5a46224eaa71c33b282953860a09450a9bf07341aa863305d650642c685c6a55751849558e88a9bb1d2c0e88310a9b71854440c0a71101536630a8670a9af1b7ca5954d589fa1dfa9aec78b26b9534e0e28202a99f135c3a952418226097c92054cd89ae0c9c08e94cba4d22442a63d47b298b) (ReplayFast.packedGroup 6 0xd2427884d51f3a1fe4914892f1d1240343b880a7165a185494b41e9829a06ac196967706960b34511831f03d224dc4138bd9028a49bc06d93c71062157c62185bf016e1902413c593163639144cd899716f602dc3208827132e266c119863b299d39160a2824521f12c6e30d823f233e4ec48ca4937863e0d2c19682cd0e8a2bac5738bd52d2a036c12288311c8a30fc05b957083d359dc3a28b6912c6257c5918b65069213c4ab78b5b03d22cb405b864116364a6c7348936a537257c4b1874503c6023c49b4b1b8e8a3acc49bd691104f0754a6741e98e86403411d81c712663acc0f480971bc62d4a0d5ca23029a06ac19582cd253506ae511834b029a0b349ad95732b9624dc0a195e12c5e02dcafa81cd2a1e35e4b1e816b0b261fe441381ab1636578e037808d018557862788349063e08fc8068eb51d6624cc49c87fb101a392406d8f9d247e13546b18de31a9d24de27889372c5e0734100963d011a1fe458d49378c3608fc8068933126e1fec9fc87cd163635e404685932c3e0812ab9c1d916d225844ae8b6701ae57d4596535b859a288c0a6929b95be55cc9ad824525354d6e87c944b28924d6c13e9454a5372f5c94d95e117a955ce0a296792d292b7e18f8b2316ce036cb4c4a23869605346bb834909e2288cab98dfd1a9613547ce87f92452392474481271abe029c0728adf15c70cb43a281432d0e01149e393bb001207dc129815b06212b7e1a5832d0e8a05345b18ae315be575603681d12b1f13e4a67842f0de611ca036c201040603042eb8d8b0622098c155806d282d55ce1a5832d0e8a036c18f814d16c62b8c56f967d17a620c461e80b7278e175c6c59571ad22075432094cf89c24b943b14641830a190411853c7865a036c18f876128d61a24265964704f120c61968237038e1384a3587630bae1a2441881ea944735d416695f28f77095406d821501ba0654ab9421584aa0c7c06d95092baa09ca06ec34901d65a7206bc61b063e518449989390ff648b44068e21247e4414744808301ba035c04c80ab0f75053610a84fd069e1df4729863d0c6e288c4ff89fb05960b5c64a93c718ae03ac0808bf1068a27ec4ff8c930d6e18f431b87470322325cab881d92b1e1b9c2a3854902b24fe4403885702460a9c107814ca7f30c9c3fd922d1c42533c046964e829b42c487c934527f2053489e918d22f6204424387eeab1f0c9c62b80eb191203f423f912b2162201c404922d0f92533c32b8712aae3325c62b80eb19262e2c11d85e121623acc8cd958f01f9288e10a84fd069e1df4729863d0c6e040416582d72bc60cb451183452ae1288e35b8a2304aa543442a969e9447289c5119616abc71adcaf18cd718820cfca86960d10ba128440692e8abc7578c1a286b709ae58b4b06d6512a19581e6b195d981b6545e23f80ed295b55ec72453ed89ae3e743fc8803245224b4724925d1ac14f1e1969616842b0b2c16b82152cb9486e8069265220912a6348921a842b0b2c16b93c719b20954b2f80eb063e581c196969f245221549748123054212a420081c5042a310c1a6960ca78f0b2c16b93c705ae0b2cb5593ed065a0954b5053ed89e2545c80693ed295a0c8426b834d05365762b55c2d705963354b2f962d2ade0cb466484f92d4e02dcb5580b71446289cb5283d909c61d9430090870ec61a7cac956ab99aa55bc66484f10ff248a4497812728c23b04b54c0e50c2a1adca1556a789e2300c806893312721fec40696a51d12029c9ab569f8ff2212cb4f56a5997e5a8e26a8f9cad43542440387fb109a5a7e18f80db1f3a09dc26586890ec55a76acd95089073186c278825506861d0c11d95bd038e24cc4038838ad3710bc77a5699a47e49a445e4daf82f636bab4bd2650ea559be26b95c9117920e641c87732cde087ab4acc95028a2f52b49c1cd2d230c44155822cad1f2fc46019683186552be07594aeacc30d04b30526d8abe49b2b46c5690d695a2e16582d104cd549e61e952716c55a2632a9186819b0afc06656879ff2059c2b38760ad0b050400f801501f60b0a066c0cd0d06099ab41c255249f0d049275213a4261c4ab40c19d22794ec69d8930b0ac21d82b3fc0eb166556561a19594acfb2d8c0a28bd2acf7441ca24935b21120ffab3cd5e517ad59de88394490ec155ce1a184f101d655cc0935675865a387ab39c21b22794fb666b93ed1af159c627c8ef4acdf0a7c093566d891e1cf2b35c31506c159a618d8752accf1b5c21a8468accb1b5c3709428acc75424361966190122164a86565f86820d2466c55bd838e0c74415550d84aa54329e3cc9319a635ccade825506921b0c07593c6aadf0d24ab7565dac7e3262b2dc82f105609b40f555aba4da172cb195455a8aa353c5eb85e31ae95156ad585df28a956aead58bd29bfb0ccc6fe469986661a643b15659a4c60ccc576565786660c42b2ac5670c11594e1a984fd2c8a18dc3c0560b9ae6357c06d960aabef1b74afb565190ae1fec7ce564f8bae08128b0c33f22c159362c7806f038552e623f94b8ac970c7c425885308020d942528f9cac93036c18f93bb04e612944235647a4ea3e72400c25510014eee18f80db27763e72b22c4fd0a8e4a6431e87808d0b499c43644378d0a10dc13355f5869a0cacafa56438d8655b2ad7c3492b5d59060bd83512a1d))))) (q (q (q (ReplayFast.packedGroup 6 0xc64ab2507f89d241fc282526f89f249ba7c8cf6d075a3e42ae3c48508f22f32ac7c323023d51461919450aae717fc472557194f2285ca908a948f6f04f43db55659eca047aaaed16b1ec20e748ba552da4d2230aa93c33b1c91524e2759492a60b0cec98254c59196141a235c4f908d520164028506a97712142418d3ea95b0b0423454538a8e0744a295465897e12c4224539586621d9a715ce2b0a0d41fe9ca88c89f5341fc0f28fa8a5bb4b741b1544582765112a2bc4bb098a101aa28c3271755097e219825ea6cb01d4087426184c24d92a25c3b523653b461918ed0a88f0c6408f5445827e080aa17c31b2ac94ff62b38610a7db36540838e2ca78f175c0474ae395c646027f4c1e303c23fa29e1c4851a3d4ec6072846a85030cbc1404ee78646090c77347af86de1eba422c4ad108938ce2748e32a6e3138c1fc5345a68a11a23e9c3452445049627587d3024944868958a4a81430284011425f84be448240ec5671039380e2958e0283e713ac0f98124a6cb1a8c82a5201890a11e42418d288523111c1488444887f10fc900535b865e4f0a98ac7fb023d4bde67c8f3517514b56655912b1a054aae00f80f8a5371fec79a526fa7fa101a92bc2f5052548fe27f8793025d20164028126a44713ac0f981269f9b0ceca5d428385064bda6edc74704ba4dc26c5c48509062d2a58dc30505f20a4a571cfcb07e245aa56fc4cf29f1288e145844a9443133c2668cfa932f498ca28831090ab13ac28348458962101a41cc31b24ad20d62418c2490633f340f390ec905b0d14a6842e789d60cec173482788f21214680480b8a8614e437d47db925e48a40e6835125551a6634d95c68cc7105433145f79e6a4964abe42ad89c213f496a875f250a4b9417a863d0efd0a8e270961883d3025c2f1952d1e690536911900c81af025c2f185f680db0534036810109fa0d3c3be80d71662324c5f8823f284207a416e88430576322407690b083d30d3c166823526ca315ca57816d212d035e0368101029a0d3c0f480d709fa1df435b82dd26ca08d4a5782a32d1e08fc85842a396665a0c5ad41e980da13f4a23884301ae05340808e530c6e18f41a7877d0d6e1d1c151832b03d20ab43a68ae72cb25312156c2ad0b261a646208d6301b603b423f834529591a66348870d122a48b492e4641868a3922156cc3f068a0ab2151c0d7029a01b408084fd288e0a8c34c832d1086190234cc14d00da040427e8e530c6e18f406b9447069e1df415188430e8e1904573926329891906320834516f63104a228c3e8c830ab49f69606855b4fb46bc42a3908607a65968b5b068a57645b240d780da040461e814d09fa394c1a28b63069e1df435b861501ae334ca9382550546215c42d88550ff620ec0d58bd306565a7cb1841ab846e06aa06bc06d020230f427e83451086511c6af80ed1c925694b05406d81ae07a45c58c9319320534598806d18ae597c2789509101a24e41568bf1016e50bc9a142adaa12202c41d861b047e05b498a80dc83d3035c6498c99029a2cc40368c572cbe13c4a84880b101a20ec49c81e917e202dca17840a83d3091430d94648357071c10f40d780da05340f480d716d23364b2f81ab0656190412a80eb055a0a82320c16b02da310c1a680b7261d0ab606d831f10ae21543fd969f247e35f20d5cb6917b2051466c82552cbe0c7c0d5834d016e036c07582732776212c252961a81af0ab43dd8641029a01b40f482ad01ae37f41958a27197e5a9426a87f924523a2405387db069a07349a18ae3045a080c16e860320ae246434c47db80da597c32081e9055a035c6fe96a50ff248a47248cc909f25a9a06bc7bb03b228845128cd701ae57d46014641855a07a4036814d0c820cb470f82dc8c831eec66b8b970bc20514122944a835706ac11f824516f50ab6036814d055a0cac5998255063e036ca84880724521fecb4f923f16cd0ab60a6806d03d22ccc12a965f063e1d0c156967f15be0d3405b961b065a5a7a0f4c06d029a07a20d5d55d03562da45ec8c4319b205140e382552c9106ae15681ab0c821d0c30d87db0f762e5a3edcae70e8a0c7c0a281c7108a4f1c2eb81eb105a20d491483651c925a942718dda835706ac320c7bb180506ae0d58bd7132a266406b41ab8c360c7c3a181ab038e211466b42ad96462cb441c8b3283d335dc5b187bb19a501b60a6834b00da324c64c8b3103d21d1419682cd15ce32542c98b1b17e202dc3208d8b17160914b0a945f26ce466a0f4cc93192e13c41a4814d166207a4afa82cd17e2325430d823f201a164c8cf8933232a1f6c9fc41e9992e324c5c582450bc222f475a8eb32336248430792291c9257aa0d5c61b0646515a036c1ab03d237f41a5832d0e8a288c0a6882715ce498c6c5883115ee354462180db09aa0d147ce8ae30ff21ff491487f51c92359403681d109f2533c217958f0de60394b04846880db498c1888201055a02f40364831869606ac3a2832d03d2053451182cd1bfa209c5738d8b1062164c58d89969b1702dcb494ae7896a58746c549979bfa30a41a484f12ade13546198f9d0ff224de914892f1d12049c3b8876f014e5aa2418c14d0696288c0d582cd065a07a46fe88270e8a2bac5738d4d069213c426a8f9d15c61fe49148e491d12049c6b080a701ca5752413cb6916a6) (q (ReplayFast.packedGroup 6 0x43ac47786cb0da21ed45b885db16b1131e1c085a71d8e152c75f874b0e9204ec26385470b1a16247398da71d9d131e2d383cb07023b1c75f86550bae0ff43a489670cee19c439084c68b4f0e049588ee507fa1d2c3a487450276158c5aa896b0b4e3b5c2c2854712de25642ef896696ab1d2c3a489530a8e160ca2b45a78ac60e0475f83fd0e961d2409d8b550b4e19647494b5587fa3b941c0856312d63afc3a387011d2619645b795450d861b049388e7292d73b7433494568b4f25ac4b385a716d525ae2da85a312d6151a1c0cdd907fa5b047fa84c1096611149588ee50e921d143a39219279e3ecc2eb83e716862d641c0849b091a125c9418b5516a2238c36093cd1e523c9c3d593db0ce14f362b9865525893ece1fe8ff524324f3c772928f0ace3c847538fb311c6238494192fd27994f3e2a785591e493766b608dd924323c0a6ecd6c11d365b24783857307fa3fd478585591dca195c2cd88e325064f3c9798dd91b415b261fe8567251d37660608dd8a5e700cc97956c18966130422687338e66555ab5fc5b507955ac697e874b0e92254c2a3858d1f6e39ca9e6d3cd00023d4237ec7390df95a360cc8ea2a7574eac76353f78e921d1c2c682b90ded4eae884887925fa4eac2c68fb71d014eae3a487470dea1bdc22882b911de3a02947c047251d4e0e79487031e754c4674781991d69169e2d385469dcb3b94988938307460e7475f53839b420e5c6cc53119dca367475c83af1dc14ac61fe84c509660fec74183f89dcb3b940308fc1897613142044ee5872a0ff47e04ec39d864ac477283971dfd4ac61d583991dc13b0e75c8ebf073e3b0a769c3fd061a0bf40b081670ace081a6dac7010e0636d47694faf8ca2066c02b8e089b6f00b49d543fd835e0ff26d2c65b0c9e3aaa2a6c7490e8e163437a43fd83220ff42a68e6f1ce639dc6db88e3250636926dbc54f1f6639ea6d2c54d07fa06ec6c896c11ce515361fe81bb0a9a36dc2a681bb07fa36944708d9d00be5afa6d2c1bb0a9a36946cc4db7a62236826dac7490e8a5ac26d2c1bb0a9a36541fe85750322153c6d28db51b6e4ac42ce4db78e021c0c6db8dbb1f5e4ac61cd8d9c9f5f06443a487450e8e4b1412886471b621eb416588fe9b4b15341fe8575037606443a4874505165a343998da48a9b153446b88e110464de440f928307fa06447d787490e8a0a2cb46872d2d823b72939cef30e063bda7d7ce791f5e15d42cd92731d26196c75f527380a24fda2a6c3fd0a9a3ebe1dd83a91dc11cce3a4874505161cccb46454d87fa06443a487450a9a0a2cb46872d1dba00b47d7454d83220ff42a69273256223843f78eb8a56306441fe854d24e6238c9418e79279d49ce73c819100a222fc2ba93eb052a166c2ce865b0e023c2c6df9273005a4cac9c187d6a4e71d243a38ed711fe3b3a2a6c57500a24fac14a87490e8e3a4c016854f1f5e3ab4939859d1b7e1c0475886f70a9a3a5a939c54f25613ebe2a787490e8a0a2cb468701279a49ccb53454d8a9a36fc75885891d563ebc74d52cf8b364b3c99556b185165a3237ec36f0df90ff60de81bb1b523b1c7408ea31dd25ac41fe56c78c9a3822b62c7490e8e1bd437b8451052a49c2b61c6c11e7d285e54486c3142d49c693888eea7270ea40299392ad83153c1da93cea5e70fc49814da58e024bcc6d256bfa5fa3d42b5ed6bd1d860eb477f56bd87620edc75f56bbad760e841d68eb8ad773b841cd8ebead733aacb5bc64f1d355ad62a983e707015ace2b985751ced5ac67748ec7073a36a273cc54f0a9a3b4a212c3e70aaa39e421252358b02064c450923503f95abe0cd805f12895ab60f192f8ad57015c0cd820f12893ee60f18fb89b27105c2ef8d92ad53160c2c581c2ad4f15d42ce56a580ba11641c956a1872e0f9c2aa932d00024c0a4a2c57512895a7630d887aa5c30cec27592e0ad330cac933543986621374a1c5611869e5842b47c0eb2af64ba26ffc3d91bfd23c62ae88f0a63300d42ad8152a3bf018ca08482191422f043f18820a38b47148ec91b10756477a125c05f042222fc98c824aa38b5a64b4791c4ad330e7cb49532b80a2066403b48ef8b024caa46dc3f1006623bc46d569587560e7c8d85693a37e0e648ec568f872e47dab43c03902a507a60a281e8acff505491054e5a9ca5092b3ed67d192559e626c8444acef13ac28392cd1d8159d625f84b10889597626c84452cb312dc28b5651818209f2715c4e91c5559260518204964f178c5934761865a1d82b18c4850a1158be0758341244548be26c848b245d1b8e19781550dc54a961978305254958b646595678ff648b471095671cbd1196a5386090e961192b0fd5412796049aafccf9d27963922abed5f906c548c6123957c91ab48c446a53e78636091c2f093e72af958763cd946aac370cb43cf94e6ac331e6cb3a56178f2e0a8ab0ac6010d5a1d9ab06c3492699582e18a835eac131e24421560789ce11dc28255f3863e0472034c069277d04ae1a4812aa8a30d1c719475b83361d6a9a5c31928a11c5e38b934a9b7300d46dc54a1863e5282af5c30b011e175c17d8206abc300ac043438f833a0e3a442c05f110938e61a48e38a88308fca2040f180aa03c2a01c31b2805575627c8408a91f13c4a47510b872e442aae5c06726a1364e2678d92aacb) (ReplayFast.packedGroup 6 0x14d629585350c191f060329410809b01341dd80768a47014c01585228eb715442cd4733864a178426787528e130fa46d146fd83ca5b1a365c39727aa557a2f4c5cb2c6618222ccc59916ca35cc2ca8d308b3316645b18591168d16662c985971a5d131e94284dd025d107e370846887fb0c9c92d8e5e870b3a5c75884531d3d0e0602f867b275e241434a42898a2a1bf2030c05103325b1a023c19d0aea196c9674005808e01bc14492b1000a3b941fe8eb907023ba41e780611dda3a0c6ea8e9707d206945a14061800a3ae41c08ee90a9e0a24023806f079e0dcc9588ee507fa131425d874507ce36dc6908a6b168621e4941819d11c639dc0308d9b1de63bc42e4856f2b0a0e121c0c047000a3ae4016806f05124ac477283fd0e961d2409d856307023bb42aa83e7260621f4476841f03b2131c77885830b32151c3238a7126163bec39a83cc898f192c9f7441f800a3ae414483811dda0f9c023802d1dca155498188790ac60dcc1fe874b0e9204ec828900b001e151c20f828b1de5011e14492b1000a04ec02385631d72131c1c08eed07ce515c2ccc74b0e92160c2a38aab0cd23bea1c0c00525620e043358efa898f001474b82892562191c32c83811dd9011e0028d9d0512001475c8ee9008e3bb477283fd1d2e16646ea84c71cee1d6c05d8df4898f515c1fe84c68b3319542a788db277a17a477882291be9011e0028eb90a9e0a249588ee507fa3a0c1c080471baa3a5c32381d900660fa4871887d25061f8c4718bc11bea17a41148ef10ade1664030939924e517a673b96b3033610f22a5d6b50e124a0c47192da8a431cdc2df441f8ada160c2c285871de23bdc73b85c90cf604d43da4289800a3b82030c3fd1fea1cca023c74b0e8a4ff2002c04700c2107c2908f030a963c2c0028ee507fa3a0c2b38e9b034a066c6d08e7b00824e649478ed31e1a0a2470c4005883e3c1c2908f030bd23c242e4804700c2152c785854f0ae60dd47728e9b034a066c6d08e7b27323c3433d8703070a238c470928311b24bf488480050722231c1c68e1908a238d4ae58df68bd3107c783804700c21484781854b1e16153c2b98ee507fa3a6c0d2819b0cae368473d93990b163c3428d87031c6a16649c888c68a973a6c0d292d11b411486a2b841f0a4219a478845218e96160c26284bb0e8e17a220fc061008e4ac477283fd0e9613143a484bb0e8e04eca2b841f0ac6160c2a3800f2016152c29085e98c8a169e05b84088a430c3417e86470cd2081c2d383e71d6a14847008229262202ec6dd45a79d4e3f041148e85033202ec6d6454b8e961d143328608883f01841fe841f07ce0fa42a58f211d0637722a5d45700c2107c1f4896a883f515c03092b11dca0ff42a58381083e3c847e08ea3014e196468e83cf01763ca46ee89670f81107e958854b0702515c0308ee507fa3f0411486cb21c621e443e92fd113e3edc20f86551d09152ea2b83fd0a9617a47418ddd0b4e1b2c6de45e98a96191ca2b8061008e3b941fe896f1e423a8c6ee85211bf208a47408199017636a2290c55500b2107c885889d1136000c475928325fa1f9cb5080ad0a4208dc2f4496fa8ae152c4b5c4c509761024365c04707fa08a4365896b1cde069405d8d9092d7011c0ce819b01763652365cdcd033637222d3c4c509763b322a5d45700c2011c2d3896b0cee191c2a58ee507fa1d247538ea31bde155497986cb045221e43808e6f25fa06744778d9508a24b449ed931292d7169c03086470a96515c9588ee507fa19dc3e093c512cf1c04046830d05fa081c3a487471e4237e42aa92f303ca08a443c8bc71d024bf447784510d824f6c79347c1811a0c3417e82070d963c840f28bc3175e1ce41e545a780c2191ca2b8ee50cce169c79486cb8ae6153c73845a78ace515c02383fd098e3a3c2d3819d2d19169e74780471d6a066c6d48701008e3b941fe819b25a24a3c79293831c3a4eac793454b80b24062263c4c50976366a1c0c74b0e8a5952144c2690f810186958874b0e8a018476385630a96515c7e085d700c23b1c2b183fd0e960c343a482fd0276160c2a3800f02ca081c1fe82291ce6011c749819901763662030cebf008e3b942b980611be20a2444688e71d263b941fe81a50336196c6cc8e7325a201949cf8e791dae36d42cc40618ae63afc0238ee507fa3a4c0d2819b0cb63664739806125a24e7c73c8ed71b6a166447092fd2602231c22884631c61011e77283fd07023afc2638e131fea169c76385731cf2011c6e88e831d9619542cd88e125fa0a2405e8df0851301647a84047811a0e042638e13008e0a2476945a787024ac43a587450ac6169c2a5cecb12d61822263c38125621d2c3a284c71d96159c30494570cce3b72263c0d307023afc9588ee507fa1d2c3a487450e8e04ec2eb85a71d8e15cc2a586550b3623842638953169219c44b396b1264a3b5c3658e7292cf12cc2608e16898f0e042d38ec70a9615cc7728ebf0caa166c47088d70e921d1c1e583cf098e14ac4b38ed7273239ccb6290eb092a44624b3c3810b4e3b1c2a585731dca3afc32a859b11c24ac41fe84c509761d143a386cb28ae366c73944c78b4e0e04763854b0ae63b9475f86550b36238497e92b107fa1d143a384c71dae231c71894570d9639cc2c5851a8d974bf446b8375026a))) (q (ReplayFast.packedGroup 6 0x1c25381b3093636b4220892b06ca388404687b72a82034c246874706f6493421f86e28f6f0dec977444186f6397c2eb941f12221a240d987470f6e11049268e5b1e1d110625380070366126c6d6848d08821b8e0b8800f0042007400b84a7154225ac43695e513fe2b0c3db83270a7e14e429885431b3a1b8c401892d11864414a55946f01f636dc0768a530f26432a371c171001e008400e8017094e2a844b588fd10da57944ff87b7064e1d3429f85390a62150c7108f35011a0fc4a558db714a60d3c3be87810f261854a3786090cba1b8c2c989629b3b12d4561874710162d644ea832709ae52f452983452bf20b144ff4b5989ae14fc29c85310a86367449583651e6a3e745ac4d9d8a7e14e42988543118621dc5acd4ab248627fa0d9c42b095a06ca215c37d08552d5634494cc8367001c1bd81b291db02fc1e647af8f5e129c003848d092e23b23d7c4a700e21ebc476c4ef15851ebe2728021002e0df423494a909e22bdc37880f8894f1edc3d784a716aa142423a88ec96ab1ebcb1684a68f5f05c43d788cb12d71fec9168e2107e2397a3d7c7b709ae21523bbc3cd16aa0f2a253c7b709ae1ddc6de850709ca129a3bbc0071192232c9148d9d12d5129e1be85090a0e11d427384e9153a373c55f417182e21edc5ac800706fa46fc8d284a7093646cc1e5871f237a114c9af8ac2894f1edc0b8800709ae13ac28388cb093625aa0b8c7b716b2135c1bd877702e238843ff87fb1006225c465892d0a0e397c25385d707ea507c6de417186f602340b887af25de2aca3d7c1710f6e46fc5ac87770e9a36d457e923f0f5d05c63db8b590eee001c26b837b02e2244449588990a12141c23a84e5036706cc1e641718f6e2d643bb84d71bb24ecc42284e502e253126ecc7b7237e001c29c85311bb211d41e683cb0cd207042df4dd98f6e46fc5ac80070a8646cc2468dd927b619a48de8703236937663a68dc986de1ec26ded631156536d619384d71b2644142ef84a710d12d668df8ebf1d7625ba3bbc777000e2bac1e683cb12d601bc2c787f3122a2d626cdc0d32a811dde003848d0f6e2dbc1bd91bf0eee102475d8ebf00420dec7cc8369216a41cc08180bf1ed51dde8d28ac30042005c3bb91bd08b234be07d90b48eef14e42a187770de92dbe28a91be8f6f001c6cd8b6f0f6e34bc24d8b6b0f6e34bc5a18dad091a201c1f184d70e9a14fc29c85310a86125c6de892b06ca388479a8f9d011a52ac4ff8ac30a7e14c432089d51f7636d43044db7896a12cc6db4dbd9686201c193853f0a7214c42a191051b6a51ba6dbd4fd06be289c19c924313a936d65618021002e03eca93956f01da42ec529879315ed36b624b8aea9a5f1edc23a84d71a5e368e5a188cb15a134be3db84d71b46232c6974da389ae1edc69788c924521fec710808d245a397c2eb827d0f6e36762468171153a364448c4d9b800e1edc26b837b127a2dbc5b58d2f1192232c91487fb245a388472f808d0bae09f42468171153a12b42048d91814e401a697c47515a12dbe24b87b696d72a9426f890495a313ac28247b780e20f2c56885b50f6e25ac48a87f30b1e0f340378aeb16b32d6406995410216044440180e508fe24b4561891129521a2425695c296b30df422584470d1212b438687150d6e11fc2348ac295a30f2c1e685390a622b445aac07f0b7d2b463db83cb00e21d3429f85390a62008400b800f0a860074a3788ed0c122a8449e85df0e6e472a4b7c50f0a2649323dbc4eb12de0f2c26b85050f6e2b442da88ed16aa11e454e4b55882e11e45644ad18f6e135c2828953890a11e456847b789ae14143db895296870c9c53fc7fb245a27a6a838e2092a70f2c1be88ed12a616d49af86dd157e105c583495392a6105c1bd9529090a2c4c3188afc92a7121455947b792d624cc3b5c37b06fa4d7c3b59528800f1edc53f800709ae0df44a989e90a12141c27284e709d229e454a84690dba121454449e9800e25be465896b8ff648b48f4954092a7254c19387fb245a388472f808d2a0e175c13e8a7092a7201c3db8a7f000e0df44768a71082e2a0c4a9842b885611124a9c845123218c40538e89152924f61f483e71c21240e9348e5e909318c420347b7800e01c61be84d900e210ae223868901a65332038c37d2cf1001e038800709b205c4403812d2a4e28fa214c74709ee49320b8c37d0ff648b4aa0891101a61a242264071800e114423a896b14e225bc26b874114fe141446587fb245a55047108f351222397c069802f011a0f9404889870bae0fc42f285db10ce10ac2148689127a0dc40108017001e007424f8f9d0e0227a434a86e31f76240c4a987b701021ed403887b2800f11d44b58a7112de24f426b874106e2008400b800f003a29e42458a7f0a0a232c3fd922d2a82388479a89111cbe034c017808d07ca02444c386890bae0fc42f285db10ce19f406488491152001c7ce89e90dc63eec4a987b7010201c603881711ead25be2778a79091625ba4b5c96b120a136c4b7c4eb14fd25ae26b890509b629fc4b3d62d0a0924161bd949907f6175c47dc08d1c2123b61bd837d09be1114a0f83fb0d12175c046953691d711e453c48db87720e9c8d247e78e621ad23f1c0c11fca021c0f0917c831f15c41d8854f0e0e063a158c2b111f5173e2e585cf0465) (q (ReplayFast.packedGroup 6 0x29e2410c11d01a62082478c4dd11b7001c547489391262aac2f3899e9127177c2f0898c900b45e487481e71f9106f60038a6282e70d34987414f837a47140a78173072a201429c8531112506f60a78173072a005c0078399075606f4040489383821cdc2e14869800e2bc2410c37d224520562ab96ac900b20148d483b7234920161d2839f23691f5626e87af89e6145a0a7c14f0faa05cc0e087ae8fc7078c0fe414fa34e1f540b991cd075a053a3eac173072a005c00780808f6f07847f847af8f5e46cc1cd91f08f5f0e841cb91c08e4315f4b52417382e61c823b5c03911e11c863908f6d1ef20e5c7c247218e420e8c1d791a68e4346cc1ce91cc8dc713ac1a08804893713d49d94007800e01841b8c37106f60df424d80710a2a143428883971df23bec264449b9d861f544b791c486e30dec1be81b1238a144c2878ec30faa13220d8c5150a1a144476e8ed92499018600386e300c205cc0d881bd07560edc0e091a8837b05cc8d283b10382473a0d8c00702e60e7c1cc83a5038246d20b9c8690ed501863718191000e0e543a685390a620dc403083af127a0e5c1d6849b02e63e0c7bd87350b7a3eac323866b1efe3d7c7be855503623d3c01c81e325f220549f741b1875e0eb41cb81bd1ef505ce1d68397032214fc29880c1017e1edc3d781bf036240d47f091e7229a020c746803323c605cc0ec81e5258e47820b9c20f00ae14e42a18821178215fc3ef91e511ae1dd43908173052a1bda3d7c397075a1f8c3d787b7a2f61edc8bb47e3a21a1edc88947af817e03041d68397032200e42ae81c1206a3f8404181e1123a404a24dc371000e01841d68397075e1b8c7bc814f8382476a030c3710dc6001c0a78061239a0e741cd8f8523e206fc0dc8087229e45f405f87e3246a40da030c007072a14e4298849b01821bf4a468061073a3e3c39a85bd017a54ca030c08d1c42200c4968e5f000e0e5406086e30a6247647bb87351f56474c5b5955d118601840db914a8dfb0ed4a9e449b8dc6001c29f85390a62150c5b5849b100624b472f88c30bae0fc4a558fdf073a0e6c1028f43037e3f9a24dc6e309ae3e744ff83c785a204ba0a7c191000e142446587fb245a25acaa08e211222397c017808d0ab2175c13e838911061f140a780872bbe27c40aa898d03ca45d4aae839b037e45fa1b8c7af237e46948d98007072a14e42988371018202f47b583a9236a1cd446d43718f5e3aec75f91bf234a46cc3718191000e0e5429f85390a620dc400b800f0a863f541e38f6b00a60ea48da87350b7a3eac33591b922d646dc2bc85c90dfa07948a08deb010e08140998557029e52ac4d288110a121ed4465868b2a550f1e3d791bf017e0f1c24d86670815126e1e387af22d602fc7ea91bf0dc646dc0f2849b0a12232c3fd922d12221a24aa080d314a5126e19384d7120a126caf28aea878f1ebc8b5806f000e14fc29c85310a86240c8db88930ffe1fec44a88cb078d224eaa080d30f5e240c8db800700de45ac44989110d1202fc529c37d12321132482c53f0a7214c42a194ab29e227fa449c53f0a7214c42a189271256224c44c83c7878e142432b946e92071d3429f85310bae182472f83e3125622642848b6a8f5f001c3a6853f0a620dec3d791b1234e240c8d483bb1ed2030405f91690cb6241452992ef0c11294e4ac8667235924167e991b123560fb448249598c2a102a481c7af000e469c8d887b71ed214c41ca85390e6a16f43358fab235a256405e890292b346ac8b48eb71d72005c0078fd304fa0fb40f28061131a4a4c89f49038f5e46c42988007072a469c39a853911b754cc2de47af8dc6064400383a307421ebc7ba91c7018206e405f8fdd229245cc818858120351ebe00386e30f5e0e841d188db1ede02fc481841908262416003839506f6246448295d5025e2aac3d2849e9207008400b837b2baa03ec56180ed216d236e00386e30f5e0e8c1ca84d70a7214c439a85bd1f5619ac3db88db11fb02f420548db9ee2008400b800f003a09f47a083ed1542030c05b80a7105a27223dbc531072a14e439a85bd017e54ca3d7c3a107463db40e091c08dc7001c1ca8017001e020400387af0dc61dae3b58f69073e3daa3b5c3ab07323dda371c3950a7214c43718f851ed63e3c7bb839b0ed51b8e1ca85390a621edc1cb83ad1ef23e0c3718f7a8f6f0e5429c85311eea3db47b483a10dc63dba3d7c007072a14e429887b70f5e232c4348509075e0e8c1dd91b1234e1b8c8d448698766236a3d7c0070ff648b43d78e211cbe02342eb827d00ea25623dbc00700ea258a3d7c007072a14e42988b4312d6236c8df91a5075246cc3b5d48d0dc71cd42e144a79206550224dc78b0f4a2bdc529833d2c691106a968f34885704dc09c882a8367090495d417189ae21a472f40718a2a14342888f0f1e224932003c00702e2125c0384171894e06cc57b87af000e14fc29c8021002e003c1bd801d085612b425984b509be2a8424d817115d6102420383cb016e16d4322417182e225ac49984a72392289c220951f0ed62b0a24dc171001e008400e8017094e137c550896b126612d425981b315ee1ebc003849b1b5a12348e48ac3144e547c220cb5913a910ae25381b315ee001c215849b1b5a1234ab78ac2836713f400b844112560d94710808d02b6) (ReplayFast.packedGroup 6 0x26e421484e326e2175c42f44299372008421481670eee11d4268800709fa190c9ab89db014e20b24dcc0210852059c4dc8777160601845234b0389fa1d1c00b837b081202f40ad837c948f2ae420b8b0293870cec918498193023cd4523450395d6140a4dfc0071605224e4498b031352178c55c47ef825a059a3f1c7ef10221f8a4dcc0210c860084214816713aa1ddc23a85390a620dec27e8409014e26e42de80bf161a270c268882c9373059c27e89bf08ea142427e837b081226e405f83ce9373232491480a713aa14e429885bf09d604a41a28341059626e24dfc37b0812029c0b384750a12232491484eb02520cec4df4661847e1982214c0210eee13dc1bd8409002e02f4288815b0851008601085390a7e19143bb86151c31388eb0c812e9c3311d41bd80b7123210241fd84f909ea023405181671c322b744d78e7f0646134498a88ca9c330d242d3c4d120fd008629c853f0c8a0dec01084f50b4d37660028202804300840b389ff0eee11d430a8e0515670d2483f4a9da37e47641cd91fc8e3710642098aaa880b522ca4440218a7e14e46ec84f502ce101427c84e5097a12b432287770c2a393423a853f0a62008454e8e1f06661834268875f0e363862010c7450a7e14e42988021002e150c1a6832d28d618340e68311045a0aacb4593de953b14e42a186f51c32133455f8ab32ade2a7270cc505119248a44979461160e2afc70c841723b138665838a69157e2b74285841708b2482270bc3312869376629c853f0c8a0dec2d3437d86f60df41b4843f1bb1035e19180d69c0b001c58c48f39b3a480a3bbce050a7214c43bb86151c0a20840b3814f151213ac70c88c9125e385ca30834511e53866410816709a212142824e17925e48a4410816706f60df427581270252518407280a708d6102427e8e4915b9381641081670a7e14e44ea864506fa02dc48c8e05088d38367248a9c9c0b0084007837d21b1287e18d910493f348aca5f49bf868a26fa4ead3b70f1e0404a5989f9068227524fcc4eb09fa584435b878f069e08d470288092452216493e88c905a627e423c80ed08be128c28249f9943e54344fc4e05a5d2392450f4ddd800e276a56bc00715ad2c36586948d07360ea47b54b0da34a1bf48e74af786b204ba578c47901da488a42fc08f10bd2bae94d88ca954b1e14a854a27800e2c324ffc4cf099a2ae2405c793069e3a443bd84fb101527561a289b892c744d48d0819322cd23c61a295f89093051412a93ba8edb0dec27e88488e9f0ccc964426789c623c20c5d52701da55ea0b3c12f1bba14fc29c85310042005c00785431c2e099c4ea816728de1d3c16b82cd01c6258c0c58a27047e560a3a7c5430a6214e429f816728de099c4ea8e1713fe0c7c6ee8aeb1c6238143a782cb144e095413b884b109e24bc493876d24ba2bdc57888478f1201b23a7caeb0a8614c429c853f28de37744b185bf047e164c83441679c2e008400780e3108e099c70b89ff02ce289c12a874e82cf27fc6ee85390a62005c00782cb059a258c0b3818b15d63814552906d20c2064c82c4aa58a62150cb1d86b493371e7c2fe946a8e9f099c4ea8e1713fe0c7c6ee8539002e003c3a7827704e6381457582d7059a258c0c58a2702da416c0cf81a11e8a417c2da80808e9f099c4ea8e1713fe14c4007885306ca1d3c57582d7059a059c513899b067e0714b25474f909e249c42983651c2e27fc6ee8e050e9e2a94aa08f9d15e2132ca354aa59c2e27fc6ee879f09522bc23a7c8471c2e27fc18f85d70bfa1d3c578499b908e0cac70b89ff063e377410182010bfa023457884d70241211e13389d51c2e27fc18f8ddd0a620084007899b02d2071c55282d70596038c5758a2704aa0cfc4238e0504ee212c429840106ca129470681e1024138161be86890d22376457848479c0a211c1394aa58a62003c0b4899b13aa27fc6ee802112c6051411b80e3209d21a672f926528c1099e1338af71c32099c0808af684cf385c4ff826705ae0b344b187bb144d099e4348aeb06de1da43a1834d1c2e27fc18f8ddd0a7200842a18745065a2a944b182cb144e099c37b8e3104aa0d0c3618e230622573cb4f4aa5865a0dbc70b89ff1bba14c4010800f003a06440b3806d2c362a9471a899b014a051404b80e31f4538d62fe904c9c63008400780e29c3b071c11d90429c331e244344e17800e2bc4b0c88c10f122bac57b8e15058a289a6eec0d31bb9384e91e94be9bf34e2c38a4df7862a52f26dec33d1b79377606d8ddd13fd37d618d94bc9bbb21a41be86b11bb313842264dcf8c6219ca6dec3152c4e58aa6dbc2550d8a493a6dac37b0c0e028c93c4dada4b204726ced1bf07e23fba5e0c31b29f92dae8b1919b03323e6a5acd2810a112b0e5388097130d298e53884171505294e1a3907e91b70dc424b88da947f06d49ef49f19dba0e5c78849a581ca142a4c6d2cd0a0525be11e94149043136441048f186f651e2410c8f1104213d424d86690a2d24160df816691e313d40a7853f0a720dec4828409093602dc322878d0a2e02fc1e688f092d71354afc491d897a145a482c8210a7214c42de85bf00fe0f32481c4dd09ee1e1c28b48218796053c410812d147d20861bd84f508120c6405384f5029e0df405e92af067629c426a88210ff248a4a9381232762)))) (q (q (ReplayFast.packedGroup 6 0x3b4053908715b9007629c85c10362059c00384eb0a0e232c3fd88c92452007471c92e9294228dc1628a12882348a41bd89df0692523c72484f9139d001e2e081b102ce13ac29f87890a7206c40b38507119248a41a789d50042289c242962f0822029c31084fb0f021bc4003441180420dec2084621a00e2b5a29fc0212899003e2e081b102ce003c2758539003a0cac01085070a7e233458387c913aa2bf44df849b0f1212b427d876302d21a2435b89530e1d17060d884d102cd14fe00783490362059c27585390042141c4649229125e04a40938ec1014e039435b942b1c922b2229cc00f0362059c010837b080e102c27e84f9014e14e45838ac91d12134491488c92a42581c51482cd15f914e60d88167082e008420580b7014e0dec20384fd09ca007429f8db5157e14e44e4453f9c0a377429cd2271d11104627e84108a2313a4806424b890a276a038c3472d39005e8139673233d003e28887a5059a06c40b3876d0042005c007837b09a213ac2e0814f0102092c203840b09f2029cab8969500e1092e00b8539003a1e94166853f2542191c0ec835900423e3c8ec9187240a456c0cc824a8b8314443d280210b4f16dc33a454381d61b8a29fc01d059a008429c834d039a0b5ca0c4531931a4662003c007146114460d881670a221db40108a271c0a13a424284d10a0a2324914840b014e3a22288d63b0039140e069811c89371e24729437d8d121c52133c3491c9105a61a7877a80c302dc118401d803a00840308620829f16d433a4061804223f200ec1b102ce008429f853106f6144400e8407108a102c27e84f9014e01842d381690c2219ac196876304ce053c4c38a71152a56fc74442678e5e127a0b4c1b102ce144400e806109a20dec010840b014e101c27c84fd0ce61e940b4849f029d05a654a834914f22a2423b94d080c31c6c531401d8a22008429c853102d2007403085c10b861e94339406180c200748db91d102d2144401085390a62150c0e082d705963e242de880b0dee0e7454a8a17002100760d8853f0a62183430881690cd6126c2db8511003a053c030808f04ce127c27c837c893714440b4853f0a6218343358611003a053c19680210a724dd44228762803b003c00e80a515863fba0b4c53f0a6205a42d3860c82d30184288802123a247fc8db91f90736169c6e0918080c3018441085d7004205a432b934682d3018428880210bae126c28188db104206c40b38531001e2aac70c87ef02d1140e3cf866c893701842d3889280c3175c0d8802111d619cc3cf849b00c226a224dc1b111d6175c01086730f3e126c0308ab88937144447585d7004219cc3cf849b029e11d40d8816713fe1db42f38b1909d2140a475c5d70a22008429c8531112616f4422961c9043169c01091fb104245fa46dc98714e2178c54148219126175c298800f0c9a267c0f18169810e56dc0b447ef83c6195c4cf47c783ce07848c045118042102c053837b080e13f427295290a2211d40d8816709a201c628288c924523a2403845a7804214fc29886750ce21e7c3084511804223b4205449b94e2261c2f38a8e86e31f1c3a942678042515a0dec30d1bb106ee1d083bb1ed106c6010849a80e3401c56e4021804201c40dd816704ce236c410407180e206ec3f7407180e206c426b8371157106c626a8071804218c40388a690376059c01081b113024e240de41b18376059c3fc92291d12029c2884071836201c2288c37b264106c62d381b086e306ec0b388210a1a14440108017001e00743a29389249a02940ad41b18376059c410861506e206c424b8a9514e20fa418c94612ab6047a2d3c631004110a619e956480e306ec0b38071104106ee2688429037618541a4887a885306ec214861511e623ac538814f069211d42d348eb91e606ec2748615099a104c1a4946120fe24e423a880d0252049c05380e52a0623aa479c1bb09d210a4010861506f651841a48939101a04a4053840909f223cc83f84cd1c1923ce23a96bf12a506ee01088f30eda06ec4b98a6891e723cc010876d037629a42148abf099a18d44ef8345135e19942da8b13090a2a74568c0a729a12a7648c946b1c0926be1bd83cb08ea534491180a701da102427c8adc91e700843b68a9508522afc20981bb14d223cc4b9c79f1c0923ce4b98021153a030433288f292e70084586866905cf46fc8ec839d1f1d06ee010876d08522afc17386690cce25cc54a8b59029e104c58684750a12030446587fb135e06ec10249af957e3cd44d7497380421db42148abf05ce19a456880210eda18d4a6189df047a25ca568c76d1c322a54a618ad09c33104c8bf916b073645d2568c4cd16b20f2c23a836310e622645684b59802e003c54a841301022c32173c0210eda10a455f84cd09d60b9c2098a950c6a530c4ef8973047a2d64332919b07ce45ca5acc3cb08ea4b7428242e7804218d48c391d9237e00843b68429157e13344ef823d12e6530c54a9693153a0e741738f8f041e06e48ad4b03a1f2291e896819b21c9276e5ac94a088530084133842900421db430a837b1c0a13a4268887b0a0e0b8c46587fb023e26e604692ee88530dec214941e90bf029cacc4777ad2e5182214c4d10042199433382670eda18542148b19069241fc23a969507962a3a214c4ff00c100861bd80210e8e) (q (ReplayFast.packedGroup 6 0x11c1d6865b0bae1d2c18683030e8a1d1c1fc8b491a7234ec18495491b5e32d41b7834307fa33aa1fcc6670613131425d851e83af153c068c54d04a1011e1d6865b000a131425d81c3008e390c0d08b490cce147a023c3ad0a9e196c002830d0606066c5a48667045e2cac1088e611b6200e4023403d800a392c01e81e11ba203440608d9881a30014725865b01a100f60028e4b0cb600f46cc80d183ae3ae201ec30d05fa00141fc82010cb6152c767803d1ce602ec7d78df0807b001c01e8309098204f40da87c100ca4ddc06894168a97001c18682fd000a080401e84c10cce15542a5858b036a146c3e0806501364e1a2aac7450e8e028c2f4454b9ce600147258551041a3ae4b5d96ae87f3001472581a10cb60fe46cc856d061a0c0c5da8b1f0cce06d47678e73045e08445bb43f9800a392c1dd802b176a231433392b31d9e238c2b7875a802305dc0658005061a131417e84b30e8a1d1c10183f900223afc7258ec71d96196c099855703c606842aa856b0e5a17745dc8bbb175e261458f8bb70bb60fb46e8854b038636649fb802b1dae23142b886b91b95152e0da854a8bbb15b476345559d8e15542b6c2892d7915560038ec7000a392c0d08ecb03c6155c75f865b096613141fc830d05fa080c3a58749175e2ed44c18b1f07da19c42a396a91ba24c942a5c0bb1ce65aac6f84011896613141fc81770196001400885550ad615b435d854b010e5aec2ee454b800e1aec32b80050e961d241f383ad1a3a177453686711cc6151c2a585891caa399c39c87031a3d1aee002830d05fa080c72c8f0303c60f9c5d783971dd115b600384b3098a0fe4002830d05fa080c3a587490ada151c35d8e591e06078c1f389888d7704f42ba96bb1cf60f9c5364555819605dc00884b3098a0fe4002830d05fa080c39686bb0aaa15c42ba96bb0e360f9c5d781e31cce4fdc721471b9e1a4fdc73d46bb8196001418682fd040605dc72c8f0303c60f9c5d7862187560a247894555896613141fc8005061a0bf410196bb0cae155400285dd010e0f9c5d781e51b8a18840d280c11b191886881859a8bbb195c2aa803903c63efa008c0051e0e3974790865b0aba06841d686210e5a17742b8857500224fdc7424621800e3c84002874b0e9215ac310856d0aea151c09e8e848c4300146f68e5c8bbb4b142a6cb2f11c50e360f28dc4871739bc74d8ea70d963a4a0cac0051cde391c0ca8d9482ef032c39b87450e8e515c334836f0f59032e0658f2902ee18840c880051cd612cc2608eb503263a3c2c3876c8553064c75a41779df627c40658f291df61d1c0bb84510bba0aa474781b70a9a2d3cb618b4a8553001c77d80cb1e5205dc2ee874b0e921d1c1548f370b063ad41c58547071a2a422eec7270e763cfc2298f1c871b11443a487470dea5b0c542438b800a39ac2af8edd0fc63cc2154c61528ad05dea2b80070552032c7948efb000a39ac3a58749097613042c18177129e151c2a48edd165e221c4778e8f11ea11cc39393f682ef00140bb8e6a8553032c7948efb000a39ac5a28177836e07047478dbb1d6a23bc015888f0fba4caa065cefb000a39ac2a882a91e3a0e940658f3f08a61c1c3f7838a8197001473580cb032e068c74793991b75032e0bb8f371df60aa478e80cb27ee3a3c77d81771e6e001473585510bb9032e1d28573000a39ac2a887010e3a167479d88e311c24acc97e8db9057a0e347128e3f1c02032c15d8067110a03fc747845127324adc6dd41779df60aa478e83a50ae60014735874909761d1c26081771d1e162c35d890f05724e6438e86ff1b763cec22881a3256e4e4446e46bb800e1d2c77d82a91e3a05dc747858b027a0e942c784bb09823cfc23484530e0e34a434c873c82ef0e940028e6b0aa2065c02f81771e7e43fc9c893ae82ef017c0028e6b032e0e942b985510b125b1438096a702ee238414a92fd0e350aa677d880b05521ca49fb8e8f0fde001473585511df65b142c48f370bbb369c78842a99df61cbc6dd83a9000a39ac0158f3f0fde15cc2a8858f06ea04cc3a2874705523a3c9c993530eb64e0c4468647052a208487592711e62207ca1b86c10d764acc2948d410bba2312446cefb07520014735802b0ae615443a3889311a21b1444692b725fe4be2468d2710d8232ea446c1d90b1e4e0c38083a9000a39ac01585730aa20dd409987450d8a1af495b8887111a4acc46c88e702a217743ad82691e62191c79748938e8a1d1c6a086c3197120860028e6b0e961d14ad081d91e7a3b72154cefb1d6a001c1d48573000a39ac2a8858f0e9220849a9875b2706194432b8f3705523cc2410c3a9000a39ac029802b27811cbe3f78eb510423b743978f1090433bec405c39b1db91fbe0028e6b03423ad23b6d37308991cbe0028e6b0e1203046f3471b8b121d243a388ff0dfe11441c883a50e4e3ca2310ceb503220014735819f032636ec3e08e8e8b8310bc24584448a7f06840f08d9683db05140f640a1800e02740504539800e159c82b4411800e23440ad437b80164daa0d8c1b106f63f941f38fd686f70fb41f891b2836347cc7f883e92385059e18c94fc804321aca5f4007800e06c4097401d8fa252fa007c3192c55001e29c85c10362059c00384eb0a0e23244979229001e00841bd801d08220d1480681270252) (ReplayFast.packedGroup 6 0x1db246ec113022a008c6e394a2871708cc1c5822c91b713e49ab48d9aaf25502468ce51024d231e26c9289092e12fc22348c5867222fe11c85f6912758ac446cef510d52216a81840b1043039430a9360903f08e4491481d88f21412405c5cb0ef91fbe37686e704a11fb623c8e7e8fc70cf43e7d34d0f9e003a3eec31b27d114e60e69297045a498429c82008f8b0c646d6800e8f831fec916960e8edb13ec3bc475b867a1ce618a872f89ae58d2396c4dd28391ca6abd81268e3b1fec916954124921d4238dc7870e130cc43b1470389ee13743be85cb0efd07ee31e863704a107de0fb81fb06211a0e2c2868304a11b662c287270b791b2688e935e8d7b066445f40858742106c98b8f508087021402180068d77207413e469981420ffa2e5c589250a172c14446678dbe3a622eec4f10bb918a63fc89210c45188626b95650c420ff2311ce211cbe188604685ed8bae3c8a2eec349245224bc7448771014e1854796440d89fa0f7431b840c8b3b231c22c93e0800f001c3f6459b800e4d6a2bac00728a515c600394e08adb001c4cb456b800e533a156c0070559155600386988a9f001cb22454d800e59922a5c0072ca5151e00395928a3f001c96c4519800e4232262c0072a8d10f600390da87f3001ca58438f800e4a621c6c00728590e2e0039056870f001ca144385800e18a21b8c0070db10d7600394968613001c2f64303800e505a152c007274d0a7600393328533001c9724289800e4b4a128c0070a8d008e0038022842f010448241d7899e13a41b841c9817a00f20dcd2371221066e49583652941063e0c7819b170e177c5c6419b8bce1784640418f990a2e3c2f18c9a807b001401e8e471b9a079c753417787163a5a068c03f0c25032e2c381b92a250136335860a805700140d0819b1c850046002801104a200ac2a88e4680570c0c0658011031e05dc0eb80d104a20e141848e6f052a001439f804d0392238c47092b311ae4bf4311833f06de085c733802b02a2231413482552b7a215c16d82a5020e1ce478d4217800a1d1c39186f908a223bc727802b070d07262ba96b90b3501361288011031e05dc0688303070a0c247378289000a1d1c02688e32d4e1b0c0e4404d8532085c1288011031e39bc2ba81352566013446c4299831e05dc068825106060e1414480050386254210bc0cb0022063c0bb81d701a209441818385061239bc14c829d0aea1cfc3a287470cf61af4364859d1a7e35045a788e10e5a0b5c46b8f3319e2188c10b831b26120d72026c0cb0022063c0bb81d701a209441818385061239bc14480050e8e01340e4c1c3169d01362ba80050e7e1b0c2ce88e111ce235c9bc86230c3a07247848e6100560544462804d063a0e3a1c2c005033a068c7214309819605dc008818f03ae3aac181825101a200440028309031e0044737430980a2391c2b793eb11ae2384b5b875a86070a240088d948513094406880cb02ee00440c781d7017e00147378e9b1c8e3aac6f78da50aa2065c10d80571289094600881771d4503460bb80111d46004406841d79d463a6c0eb83b70605075e75180051c8e39bc0cb8e9b0e92075c74b825124e211449ed8289070909467518e9b03ae09443a48747052a23fc758870706070a2474f425183ae3a8c0028e470aa239bc0cb85750e8e34fc2ce88e111ae4bf474b874900be0e4487584510da24f6c75841d79d46001472385511cde065c2ba86150e021cb4391859d1d5a3ac447188e12566235c6dc93691c1e38b40eb803f23be0b5430941d791ce4de447088d711c64acc75180051c8e154473781970e7e1d146ca81c30056188c5a6804d118a05440e38325071d063e00880cb28ae0a2474f8fc10452206c0da82b727d9034674d83ad1d25011e0d081931d0100f6002803d071a397201ec1e303c23782008c177000a00f472c8f031d8e157400881d9008e36a41d7819f0a463ba2023c30d05fa00140608200802305dc01e8ec71e06032c3108177007a032c0088289000a39640cf8da90322064c74087c12aad00460bb803d1d8e001472c855d00720044065874b0e9212cc3a284c10512011c30883e31e3e220c3e2815104d2111439686b4808f12cc26094a6807b00440658005007a021c75f855d0342011c78496bb01a1011e75f8005010e1d2c3a287470cce011c6d083b5031e076430795ab2b420f8c1068f0b1e3e21e494188d711c6188c6df8f0d0e461c6a0c7c3b50cce001404380390e961d143a38519118a0f8c4088819256617a430488d7256a238c10685650c463c2c78b8dbf1dfe1ce438d404783ae001418684c505fa12cc3a28250807b00440658005061a131417e84b30e8a00f4023818f0cce075c128c3fb2645075e05d8fc0831f0eb4002818f1cc206840608302831f196c00281d704a206440cd8e430f824e647038e67031e0a2472a42518ade0eb432d84b309820944144844484a300143a487450e5a159435a828d248e381a0ebc56f075a196c0d08dec808f032c008803d075a153c32d8005061a131417e84b30e8a011c1fd82010c1e199c0eb81a5060615bc128843d11c62cbc6e24303800a39843848de483af075c6d84047819605dc008803d075a1d2c26284bb0e8e011c18181d71b62199caa4822b0811075e0028d8d0342075a181c0cb002200f40d280cb02ee))) (q (ReplayFast.packedGroup 6 0x3400f812f0e3211d423f8a4b09e610bc358890301c6299494a8ef514861d663fc8f348e3304bc3a287010a7614cc09e800d027e005400f8545028204ec35889e305b6038c06d8913137638a41a888dd017e02f421e81c30eb21d744c488012d0a1c647d488e7092e52da489c9e301b61d14344834512261c5409e813b0b1e070c037807f022228ec3f8859124522954724879d1312292a489c34506460054489891524521fec7248f350232292c521808d02b6378a518c6b105b527fe2ee886a852f13cc70540b993fe1304023833b0172268418b812f052e2c245188787297e3b44587886b0bba2aba518c4dd062e0cec09e813f02761d7c3b182f506620b6c509835b048e08e457c89d71c5208bc05f86650385284e43592292a4e2b344c4c48b13110a5e26b8741062e0cec09e8015003e04ecb1a94bf07fa5594502886b03ca079c0ef82c721ae100407c8a2b052e42124a3c4eb090a133c28240b993fe011c2a08533028204ec0978947058e13645188331272a2304149879d0f0e034c3068a130172287470a8ad8946327fc18c94bd297e21ac43692290ff628c42814a3781a648ba518c9ff0676285c4c88ed10c422a6250bcd9b245d140e5168ad325d248bc2508502942711fc0c5494793fe277c00f800d01c6011c09784c1245e284c475c8eb128e062c4c84a13a45e285c06d8a13145311d42254a17a97a27d2509c13d0276062c509811100de070c50b8a278ff6254a50bd22f09b214ec2998f352a82046454c8ad3011a231c2de879d2c51284e3fa886f297d27fe2608047001a005400f813b14b625f49db8a4f064627fc16389e301c6036c9178a4b01f603b423f9049208e04340f096230fe527fe00a801f05b603e450a80eb14b613644ff80d30b82280650a8a4b120a5694a5c49ff942a296c29d8545028204ec149922f06621bec525890514be1b1440384d7215e424c3fd81e12b1d27c610d8213226d130616a84c093bf0c5418b897893ab52844f649cfacea4bba4e4c70f27160d8a4dbcaaf08fe2a624a3c9a108fe2642400d04f1f4a079c83547d986aa04f409f87d88e7f50c4adc46f7aada003a260c047097723cc09744b3848e466a154c0152555011e1b3804683b703ac85041c98c2a005c109821120410656241962e82ef071c98340b989be1702026c4972839011e05c8047009a007c00680e30a6615143a286b509661304226404d81720b5c1b7804d02ee2502026c0b906de011c47982d7059a01340bbc13d02763a3c1548e6a809b1cfc3a287470276251c4b6897112be252419084cf04aa0d0c7358eb503b6078c2009576808f0b4c16888010a7614cc2e185bf017212ec3a384c1027a151416286f7008e05dc02689a1161e28ac3688acd039237ec0ca41c9827a04fc11b89d7045a08bc33281c882ef04f409d8eb11cce064c745404d817201343a38a33135614ec29985bf027a04fc00a801f02ee08dc4ee822f0cd203e40758e3e809b15143a3853b0dee14cc2df813d027605dc0268e8f032639aa026c7450a8214cc09e813f027619a4026822f139239847218e6704221b0c4db49c9827a064c7458e850d86078c4bd41778a661d142a0813d0276391c75a804d02ed200616880b905a600ac023c2c512d225242a287470a761bdc4b886c306de3cfa015c13d027600ac7518e47032e39ba015c13d027600ac0238e588ecb1214b1740b9827e050405c832d0622023c2eb800d003600540ad80a506de1d9205cc0b9027e00540a0836b1001258e09e813b12c520066d5831081730dac05c47e79ea6066487240b986de2724299813d001a04fc00a8545028204ec188815b1daa2374096808d017220040e182d10fce04ec7598e691e72078c476480192da25a44af84d71c421214a4940b9801a005416b82cd05a625b44a080b91292251c19187411c42071c1a288009393023c1b59262937f04f409d8b02936704f409d912922ba064c8c749af89ae572472f49a9827e05041959445278e0c424cfc6070666511249dc4f51275265e006801f01c526369fc95dc8c471fec916862292e71b4491c494f8932507249dc7a30a2d23ce479812d1276036c4f1849913120c644fa9527245221ac4a7800f141d253e4f1866729fa278249dc8f3025a1e343d180db13c6283c5008319129e518400e893a929f04f430a861b00c226ca479c12d003e0034071894f12e623cc52f84d72a8213643fc9229131a1e34a668a650d120d24ab195f91495263624c8989120a292c3338e4913030d2453248f3863e0cec4c0878d0a1e1454a5f88fd297a21ac26b88f32d362b4a4c0c33b063e005400f89810932262456980fb2a4e03b4afc8807209613543fd847d156a0464545808d118d262626c87ae93030cec3ad84d72bf2260456c898789ee260e26c84990a2d26062798493276925ce4a789e314121364aa087f92452549c4fa8b552ac5254e43694be929f12644a749518f321cb24a7c01f001a038c3cc84dd0d4a596422449458f323caa487c4dd1cea17eca064905a242285247fc6a52ac523f618f963491e7134426b8af30f322c52477c4fb2bed23b64d089790d22269a475c0db12f1239e27b94748bab2a645578a431d422aea258c6f111f10be62f584b10efe12b425c928505f21752258c2f505fe4a1425885d491c70e3c96148e18dda) (q (ReplayFast.packedGroup 6 0x27860c981a122bd148629d85330a4126a64d480468f9f09043e749a58bfa51124cbc34d135125e609e813b2a9925be4658eea927f0a3416d48c786a20b0a446d2ef001a007c46380e30d6259d243ad43911e5215618c84d502391f3e278887520191a4e30d93608d1b042c576401d803a278a294c6930d1a14a20d6c10b15ed04c63fd88cb0fd9007608589fb141204c43e7801d1192232c91487fb245a488456f80d30d122154a9389f4803b265c0d68689003a2b7a0d6c7cf09a20c640d6888d023d06b63e781ad111b1fe491488550fda27d242ac42f091e558c37284ad134a11b20d6c319003a06b472f401d803a24b20d6c4d10fda27d4b0784df035a27523e7c9e1066e134418c871929fa0ff4ab2868910da175c04687fb2442034c3e783ff13d91f3e18c813b088226344bc41ad87da2152098c10b13f62824502833b09a20c643e7848526b1042e098848b021606b435b888d0261042e0988533001a007c2a2893f12de04c40d686b709e614ec2998015003e10bc4db846d01ca03e416382b30b7e0cec1638747063204f409f813b06be21b443787fb0fea283c06993f32a82042c720896c941f10bc891496f82620c6419d835f10da1fec4b78b150e3223b4aa0496f82620c641af886b09e65a6a446c8f3059223cc279801509b210bc3559563253a11b20d6c131035a140e19d831905530d7c38c886d0d121fec50b41ad911a04c4299800d003e1514281833b127e13cc18c835f10d621b43fd842f08da039415482c71dea234458a84a1035a0474476c689146d0aa6279842f055211b2281c31911e60b24516833706be23cc0988451063221ac43692290ff61aac281488d911a1c8c26c941c911b04c444684f306b223b43d6898891db005400f86f101f24c7a446c13109e60c64476896f0d1210bc446833b0e31223658a888d001d25be098922f01a625bc58a833d001e1f1443584a124d525be18c8a272a8124fe35a80e3245d23b64db8130835b1da418c835f0e3221bc584896d0f921c342c98aff09760c6458a896d035a243c19789d912de24fa3e7c4d7063204ec1af871907fa559443681e527f223b2363c78d046904c609887cf0d8e1e443638a0f0632050409d833b297e1c6443686890ff65504069925729d11b1e3638a0f89ae0c6419d94bd2c6a27d200ec31900391b1e09f813b141e388404692530d8d283e401892d1cbe175c09f813b244a1b1e19d831906be21b491694bd0d8d277e3c684f72769275e3c68986934f125c225493f956a135418c813f0276047c04682008f9f2b4c366c31929791b1e4c888bd1589131e1fe81e52ac904c618c94bd026106b64d3896d1dce2ad2098c13111e60b2418c8a1d2b5e2b62098c3190262275c0d6833d098e24fc5848acd09da1d6c00783fd0e3221ac2a9892f0ee250942e486cd0d8e4bd2263c1ad067a131c3e78ad2898f06b419e85450a761bd418c813d028204ec26b87e30e321f14344869101a627d414982f52d0906b658a8b0f09ae04fc09d81ad135627743fd922d1c42397c43b808d0bae131c50749dd8632254a0d6c31912a6135c3fd922d2a82388479a8e5f10ee034c04681e503ce2aec5078363118e0b1c4388a9112e220a42cb80750359275e4eb8ad91466059c43592292255275e18c814102760cf4007886b10da24bc3fd922d13ae4d3456983fd0e325504710925d0bae1a24069808d13ea0a4c791832f1532025c4c849d7959a3abc51544bb89ee12ea4e5c5d711c92726378846c936f136424584f712271e4428b490f89ee51da482c42f11d71b949af475d90d648a449788e68e2f0c6ca5f44c7865e0822260c31b1c2621da25dc7911ce906e6858829f2345062e27592e8817302e402384c7037213044d086b114b60c5c16d812f03160cec28787870a2a52f41af8b0f159a0b3eb4d886a8317281406d8a5b062e04fc097833b142626241ad8acd048e08e4afc818b15f2275c26a8475136e38a405e890e837302e40dc85330a8a0b1c16786b48373011c05c8689098e1c5c18c84bb05aa2c240dc8a2a8e3355841af44bb808e02e4299854509761ad238bca5b12fa297c16a82cf0646135c4f18a151f3a036c12a95cc898f02e434480470a66005400f85450e02131c35a82c7025e03e438c897d14be285470a8a6509ee244450a80eb06822484495922906ca24140918f35085e122c4c480a714861c5c236471986320cec1af94bd10d621b4914922d06761a2448889a7145a2b4c76880eb085e13cc2458989156a048c23680a70e2f1c5c7964711890a5252387c47f0d8a1c3a263c71912260b1c4ef875d003e005407d8047025e1c0405c86890a7604f42a28141067623ac263879d0f0e0d7ca5e86f510d62b6456282c3125e13c480683511395131e19d801f001a038c00a80fb025e1c4417a835306a2131c2eb89c904720d6c435886d245220bca93947b15b2025c2ee8a9893932774ab789ca8e231c0429d813d0a8a050409d82c30d6e1bd427b877f139228c411c8a632a4e03b423f88090fea1f24087964d0e21298e5628633139528c619d835b10d648a4a9394e915892726123906f216204144e4491381721c040238a308ebb011c097898901721ac43ae48e79d12569ca30480192f638544d5475d808e04bc28a84dd001a007c071842f088d1c6605c804712fa) (ReplayFast.packedGroup 6 0x4d649a6847526be256a14fc19b06320cec09e896d06c221ac914887310ea1e0c29e895f227a2524285829f2256468c36e895a90e70cec0cd831912da0d84439889910d648a44b489410f0e1e144af896509d6134497084170252581c4aa80a711b6256a4b6c01d047229d44a187d912c925064a0895f09a213ac4b4831906762aea4a0c9690a7614cc4a089650b7e25b453ac247003925b60cd91950b220c64a5e8a75120525060cd8359035a250418b94bd12b6210c16f453d86a614f20cdc19b1296042c097419b92da04fc09d819b008d2b0e1b093f910d92afe09f813b2746011a55dc48525bd290e52f85e714852ae6974922b243d2ad643a810a8a7b210c36f853c897b0c0425e877e955f025ca638f34880b0f9c7ee43b5a91210148fe83b51f1d2aae2ef83fc954f12343644aa192fa025c5214a9d89a61f7254cc4d9092e145a54ac32f1bb529d624b848b14e92a46072957488db10bc245846c951f13ccaed46498c9218d427c80b7085e123c11894ad263d107e217848f09f2107a391c4d9127519262db86350c921c8c33a464989f2123c3244a8b8f4604ba3bcd3b903121de23d7c7a30f5d2a26360934d08fe484a542c0c700aa1eca541c05501064dea296c81503c614b253cc4b9096e4bbca79929494e3138435287972c2e17d42f587630e7a0bdc2d0905504a129b62188dfe94d315842af875e922713dc26c85c30b7e125c48940ff8016002407f4a6382260c0caf541318262528229cc351039a08b40c18745066614e418181132c0114e6199874506a20734af592bf0a7128ce18c886b10da48a43fd850b020a0472518c351060a09941c547c78f8e3f2a13ac31504e907de00281f6923b12d448e46fd875a1bf2516c0051bd528ae26c804c8d7b014435e42f98f0a0be2341c1410d05289e332926c91ff138447f45c189b2170250ec4e32c29285e2ae96868ccf09c498c412b89e204aa186c2ff06190bf63c68666842f158c10b41bd85fa06f2509c0051c85283e0028d8c9413001472349fb863a596a4fac3272c1d27663a294ea93ab137c75449d186a25a4213ac33704e915d628c85748a9f0d04b3144c586a6153a13dc00504f50a0e002828287f30d4c262430d861a0fe24e2d01d1bc526ae27d87ef0ef9269627d89a1865a0d3c405499184ca1a1a4bac42f091a11aa405c7891016126a46ac4f92b5920063c18e1e8e5f1e14a734703869e1e3c11a45ff8866111a2fec8d50a0914f609e968486af1e1c38141ad8666269200ec801027e05044ba801d065651142eb808f035a0d9c34641ff839241141079164835b04fc09d832b04020234a2285d7035a07fc70889d883ff0caca2285d7027e04ec100808d1c2204fc09d832b040202340518ab509aa0b4c1ab811f05c60b9416882c512da14f442e880d113207fa29eca2d02da03ac15043578ff21fec91488cb03fd06b60d689d914120c7c09f813b06560804046813d001a007c29e80a3156a135408f87f90ff648a446581ff05ae1e944b680e3059a036c516816d20c507fe58481ff025a2bb20ffd60715a6076e1a284eb0a0a04a40938475014e0394a8141ad827e04ec0cdc32b04020234a2285d71c210076400819b288a0ccc0d6813b040a0234a22833314be3884401892d027e489400e84d710ee296c488868927f2232c4798a4f001a007c07187ed1496123c225419b92ea200409f813b0bae076c1ab82f5066a080404681ff0336267c4fa89ed138907fe09f813b040202342eb85fd0bfe27b40ff43578bae023c09f81410d1a0d5c0cd468d8e8a595a0cdc53d06260cbc00e819b067209043978afe8337042c4ec89d10336397a1abc5d7027e04ec2fe85ff021607fc1ab89d913a2384472f808d125608041b2832f13210d5e2fe813f06320ce411e83570d1a25b44f6835f011a21b492a87fb1323528400e43578672175c1fe41ff827e042c0068015003e006c55a89c51542384472f823d011a24ac4aa836524aa27520edc5d712ea20044c8808d03b6384452f41db83fe175c04785fd017a04fc0a0874506220cd44dd8015003e04bc0ed89fb06a61e1c50a80f92009076e43a8a5b027e05043a283111376150429d813d041e084c0ed8a650c8a0d5cab7916521060ad4525851526bd076e09e8015003e0d4c3c38a1501f2076a4c8c5d7100204fc09d820106660cbc52f89af13c525d64ba8801027a04fc09d8991065626764638172932304ec4ce8a5f12f626444018a43125a028cb278e5e933b04fc0a08745066651142eb808f06220d441aa8a1514ca04bc70a887514b5264609e813b064e4fe44bd8933100e200c473892d14ca44143ec8a5492f7135c09f813b1c423e74046925313c525d6400813b027a0c6419d875d297e21ac436887324521fec9fc889912ea1a3426884eb0a164884082850492eb04fc0a0813b0e8a0ccc4cf94450402175c046808f13da0c441aa8aba918f02f41004801808e25f405c8941049208f44ce880112e91d763ae94be90bf04f409f885e9003011c4be87d9067626ac09e813f118e2684400835110bf08bc116861510bd231e366899109e204f40a083192b5e23444bd80e50dca231a502ce890426518229ec5410a6604fc09d82010a7a51124fdca5514ca13c4948946293eb090455389ed89aa55924dfc13d137e278489e81972329)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c1019261008a006a2cec17b0eb915d624987ae8ad748a44978a048aab3e74a8e92388a9b0ddc1bc886688b7128c25086c108b5152e18a80db1eca04622a3c4df299a2444069892b2a364dba2a2c4dd0ecd15067f487c68a7713841c04539a82a047a299c55f0b850e1e1a7832d09c60e1a290c78f02d1147e2ef8a9c8a3309c4287d32902a113162b285cd00390fe68bd91ef0ca2195c34091ed23d652942b2801c801b0034538438f801a14e21c6c00d14c50e1e006880a870b00344d04381801a26921b8c00d1355010e006804286db003447141fb801a07ea1aec00d0fdd0d5e00685ca861300341ab4303801a1a62050c00d0141001e0068006856b00342ba42b3801a15aa156c00d05590a960068554853f00342624299801a1532144c00d0a950a16006854684a3003428f41ad801a14620cdc00d07f10596006838e827f00341c6413d801a276209dc00d070d042e006838481c700341b840b9801a0d7202dc00d0611011e0068302805700341524023801a0a6200fc00d05110076006825080370034011401583ee0592006c047025e003402d80b90322011c2908791053e016c05c81910a421e743c8853b1b0e04ec09f80470e6e0b8491285330b86163c00e810b10e6006c2489591051a038a006c01d00b602e40c8813d001a005409d8f550102066c1c0801f06da4fec4d3401f8336016c0d6879d0f2202e402383810276007409e8f550056007c09f80150216299452d85150182143cab7815b1496498c15a82b3270906b605c8191008e066c1c082e1003e04fc0d6801d002a003409d813d1eaa020402d85150182056c6ed87ad2b6e011c02d838101720644170813f003e00540ad8ddb0f5a0a142a08533111a18320d6c0b90322011c1c082e1003a1504299832f0662042c305897d14aa297c2f081ac8703007c16488f2857b175ca6c4285827e04ec929419b808e04ba00ec01f008e0e040cd801d06a21f6442f8a64803f011c05c819105be016c545801e835b02e409e813b136643c40cb913a803b06b400e401f8172064402382df050a007415e801e850b02e40c8804705be0a1415ec047156a04ba142c1ad003f011c50a805b0172064416f8737027a005400f813b01f203ac8429097032e42a20d6c04701720e041228a5483370e0415e404780b602e40c8853b008e0cac0cd94451b0e00aa071d41f097e4a5202dc05b0a7606b405c81910a6626fc2df887501c604ba0d6c2850172064402d81ad008e14f646082e0850b0a1405c8191001a005404085b5137d0a1605c813d027654d405c813d050a064c16cc19f1eb50a1605c813d02761f9a0cac1991ea5050605e822c80b7016c071c04703b22afc05c801d12f1016e02d80b9050a0b6429e8a5f0282293c267801d048a29543ec8a65032a038c50a4195817226fc00e824514aa16d40ca8a3a828314f416c828500b602e429d85330a8a0504479859d0e8e1f641aa8a550932091448e859b12f9167602d853d050a23cc1648a5f142a29941a188f30a76005400f8545027603e407584f12a12587c40380d30ff625ec71086ab245e25f40f08a4b0dfe4c6a29ec05b07030e0405c42d980b602e416c83818486007216cc05b057b02e44dd823700390a1602d82850172064429d8533003a26fc12182370b7e1f644dd428580b602e400e8243046e29944dd80b903220b7c071c35110bd016e05c81910a7614cc09e813f02760af402d80e305c20b7c1428eb31d6a26fca9a82b527e6170c1e482b308dd038e15e800d003e0e04071405b85b2016c05c819105bd0b6616c805b857a02e40c8813d002a007c09d829500b61c0407d913d137e54d485887310e4e50444b191a3072a45ec2bf867b0b39016e00a801f01f602e40c8853b0a6604f489e89bf216216fc02d89790c8e45ec8b9918720323f4216cc2bd0172064416c8381851a09a438080b9032204f400a813b21f244f44df95350e4e258c2ad873b2822468c8c68395070245ea00dc5410a66003400d8611014a2a844be8a431f9d0af605c8191027a003400a813b20de43e44df9535006a0af438087310e4e258c8d182710ab619ec34a8909256a02041ca938d22e50af605c813d027654d44df913d21f2064429d8533002a007c2e18395079245cc8c6917b0fc2017c2c0887925fa0af41c893af216211449ff91a2817302e41b780b912863ad40cdc367135102e6097819b017214f4199944512921d5c2e0853d12921e1c09d819b027a04fc05c83330402267c06081c30b1e21d40968141288a175c047868d066a02344a1887313da17524a4c19b017214f409d813f0666080443a81ad0a7614cc09e80c1038628ac2de453d825a14cc2a2894911e61ad44a1810b14be278c29e800d003e038c06d906c929305040cd80b9065e04ec4a482930d1204fc91282d124aa02342eb810b2a6e297a4a4c19b058e0b4416a80d3127e042c52d85c11401250e0cd80b903b200724a0c347246521ce5328a5b1512292a29eca5b0d22278a14fc33b1301066e0cd8745053e252c02389a9132e267c0d68335069e250c096895512ca25c44af84cd082e5a7214fc13d06320a7c4b8853d003a08e43ae89428a7b0a7c4b884f103360c6419d813d06c221ac914892f1d12239c7608771014e250c35b86150392186c4b2879d0f2e257c4b4908309a2) (q (ReplayFast.packedGroup 6 0xcec48e84d727ce21044d14825904a22563e0804d150e14544c4891c904b0cf415687c115620134543891d11c613cc585889515f61774435960b1386281c4d186b11049247656783f712911f06156891d093213643068abd09b624740268a9306761f0423e8adb131215d43cc8b0500222c5c26b93e7135a21066f180a32bd51f0619d831912922b6c4c48799162e1f04420497192922a6a48ec2ad123a25c44a488e315362adc4bcc799131125c648e804d12d212644a488e3128a2b524b6c04d12d300444b2cde3138a258e05a8dc6923b11d448e84f3059d247623a82ad009a2474471894515aa11f454648e389e2135c471491d94de11f454d48b38fce115c760489595622c2c3ce8e74912718a426b88a4855b2254459889306320ab43c38b01067652f438c8ac7297e1a24436922f0ff6034c42a42ad89b2224c27b82ad0a2d22ce44982ad108b1e4427b8631108a145a449c2ad112a1364459889312c62c12449c8b3055a2254026833d12ca2a0448e879915f622bc563842f12d256dc50184f3062a224a4b4c7570b81247648e89659166136415689638f3a507248ec89511662304501833d11a3135447e48af88f622ba459c4d9055a225427a89631276145c4598b1716221d0426987ef123a2b6a459c04d0e8623444598a8c91a30ab427a88d11616121c167895e91c71d0c4714963960a2c04468c743116713c445943f788fa121c56742ad891623441568adb08ea2522156c96312ca4e2428a848b08ea0ab44a48992855b13541b98377012e3cd43ff889707ee175c1564965891613dc28a896328ea11d44a489cd15aa0ce44f683fd011a0fb46ce4963912a11d42458949158d257e4a48ad492af13c445248d189162342459c37906ee134c45948d186b22342353cadb13ee1a9c567489587c6008444a84751292145426a833b11fa122c46089f6929313bc13192d72a4d2256026889506320f8c010848b297a2b5244ac4d507c6177c4af48738f32387a37fc37306ee1bfa3e3c24728163cd21dfc319282a3e72010c96310e6013418c87c7120625241df80210e862a4c20a83731d790efe3cc833b009a0dcc1ba84f115262c4420a859106be121c4388895077d252619d84d509b223044a4802109ca145a4a4c74311fa28423e3c4d9009a2a3420a89490f8e00843a18b168f8f13dc18c94bd15aa10bc3e34949809a2a341b984f1162e183458584872365008626a831906f20ddc010487392c62adc18c887309e2240c55e48738676255c1b0886b245224bc19d812701ca240c43984511291255e12089c70492091c4ab898b0666259455e96412b5e286a4b2c3550611258e26b8699867601344af85df12c61a6455e496392c60cec026895f0bbe0c6c3a0837906ee09044b281b292c70cec9f3804d12be177c4b14965907221ac4368689114a1fec277811d146e2a6a4afc33b27ce0de41bb94030fba13c4120895f02e22af44b1c9c72846262a0b8c37306ee10540b8495f93822a4ca118984921321b400748af86f20dd427686c12b024d322a3c5470d12445cb3a85d711f64bba22ec54d115e11723cac6890ea6175c88b404d8f2a013448484dd092e240c53387a1283924263ca8497120624224a1c0e5263d24260268795092e13d419d89091c920c6456d835f10da1fec98f80e5024e048c25080a71f3a04742048a1101a61ac4a324909863227e2442c86b06bd01363ca804d0f321e844a18a5d0e86125c44289091499250e02687950f32250c24b888512aa2ac43f18a9a92b7181c47249558bba252e435800e809b1e5426e804c9293392454d4943892e1e5426e941d0f2a1e8424b888511a32344278874306f20ddc526800f09aa51ca468c4f106921d0c07684d50fcf0de41bb84ab101e049a3caca2b0fce1e5458b874311a22b544848b0b0f4e29846fb952114160b2451748d18fce1e5458b8497110b13c41a4885f910a029c3d7c1292546203435b89392a8649ba167c2cf001d1e563f387950f1a2984585880b0f5e2b52405c4ef2a4e11fc404927d04c51ebe21784d90fce1e5453084f7092e0c64a5f886d0ff61f1c250811d01a61ebc22447c7a97e21ac914833b11a24ba407289c9145d1ebe217833b094223f4505935f0f8e1acc3d747e7825a1f9c42f84f109de2b6c48e849714ce0cec405491d864e1ea453382a986760aa2484c37508fe116c3f7485f8fce217a479c42f1dea22322ddc07f0b75238e1bc837711672294446c86b0e2d21d619d88d090e72af454d8a8f2849217e3a0837906ee135c19388a510ce1fe44358921100e55043a880d30d120dbc42f80ed297e48bc526485fab72049c19d8a668fcf1d041bc83770f22135c19387e710be0086452802090bf0cec24b84ef10170c9c38c835f07fa1a2443685d70ff6445caa080d3245e2b1c2ef8a9a8fcf135c3c687950e8229743f387ef86f20ddc277847f10ce22bc13147e78f2a293421784d909ee125c9af931f0eea1bc4a4287e1a53a52723ecc5d724ed1f1ea94877526bd1a6627886988f5f0f741ae475d8bbe397a37fc5df02e11a663a0837906ee12ac45194030fa224e4a17864d0ee11a3605388848c1b13dc3c68516834f05140d345d58d8a0d040798e6488b7116c459960c8b9713bc13188b5101e099a131c37906ea03b422e41f583ea0a0a022c1cd05ee) (ReplayFast.packedGroup 6 0x17d42f5846d8dc21b5c00e4171804205c409741b3885e59c20b8c02102e22bd43a184f1069206cc56080ed0b961f9c23f84d715d2586457741b3804206cc26b84d515de2a8c3a28964836700840b88af5069213c43a181b30fce1fe40758f9d144a0b144fe43f986f20ddc23641b3804205c44718af482e300840b88aef09fa0e145288319036652f4560437589aa025c13ac33b2ac906ce010817115de1d1c27d81b306ea1e0c3c2878915d22b84528831907f24b2c3c094f70676274c17a82ff060228941208e3d10da21c43fd87cd09c23ef46f18aa3118a21544f6899901a6023425e86890eae1ac410489fd028609d225ec4e100421d9ca3285d7091a198c53e43f9804205c457783f90d5a0fe40fd802102e21a7c57743f98c2a00840b88aef06ea1e24528831903660fe42e681fb086a1a1c1328a25097a53f22e6c02107f20dd40b88aef0f1229443c28ae1036623e418c80211c7a56d443685d70c06180441789991546025ca1e44bd90e21f34010817115de0dd43c48a510f0a2b843c18ae9036613843b385d7097a090447c44bd885e0084449865e87f300840b88aef06ea1e24528878515c21d1c17d83331332091c19d85f710150dd61b98375236104f63a3877f097a0bd409e84c90b9a4a1217cc62505f106ce01086f1144a05c457784fb070a294419b86dd09c210bc37386ed036622bc99c82fb066652944cc802306ba3b443af8601154506ce01086f1144a05c457784fb070a294419b84e1085e1bb43a3896515463b444cc83330366008c1ae86030ecd06ce1ee85f111ed05c6010817114a20c9c26b874d0e8e0cec0d98ae907f213bc560835f0e320ff4ab2886d0d121a442eb87fb13fa550406989651546110448e83ed133253d488d9423144a2584a7f89d3047a05b489b41b3804205c4528833b09ae1d341fc84ef158251fca3e8ae113a609040d9891d0fba21b455185d70ff65744a2343f989ae0ddc1bc8741114a21ac01081710e2e29420b8c4d70e8200841bc837702e22ba43818ac109de219c40380210e062b043c794d711d905c6010874109ae05c43f78ac082e3008427d874707f21a2434889fd0dfe550406982c5144a23cc49092292aaa2b844b2870d154605c4075834114fa048c24680a728ca1022479c32709ae1d4c386c74700422594aaa88f315451bfe010832709ae1d1c401892d2aaa1d4c57085df12ca2a8a1fcd4cb004213ec26b83270ea22484914955515c23884046954101a6249c3e4842f0e021d1c1ba896515463cd437f8999082a508caf58a7d13a612341a2935f263e1adc37886ed0dce039409180a70e1a1024205891928ca4ce41fc4927924e244247cc8f913a524760108ae114a22bbc2ef87dd04823a1c4e948f38bbe2b82476d12b1449238e1bc83770e86255a45ac42f11b60f6494a804325dd22cea48908691631dc43b786150d6e49ba457c77506ad229e2428b0a912f11e4567447795aa11dc585489586f20ddc9078349116521062178840910318544408e889127164453e8841891a4d7a412c6f108e5202e6f18aa28e172b543818a6089770de41bb84eb2221116e3cd878314cd10fe05b89c48787555458042e986f20ddc28283c311920ba445243c386f20ddc2fe82ef22210e162708384870f13f41c343c189fa0e12131ca3d150229bcb0d8a8c809b05b41534021878200840968a4d09de0f0c533804d147a11f40768263116a203c72482ef068a10fc4de84d714c20fce3c38100878704b41e1802114ba0f040108a4d09da0ddc1bc874307e6291426a8867100e099a1f9c02109320fcc4a28a6087e70f040108a4d09da1d0c1bc837711250f0e1f9812d07860dd4010804d147a11ec22d43f58b221c2a1f9c3c1004204b452643c3878200840268a3d149a11ec3a1837906ea0ddc27686c111610f06245812d00420f0453383c3025a00841e08a67120629844b68a450dfe04b401083c114ce1d1c27983f3097629121f9c12d00420f04533804d147a10541e1c9b714ad0f06010804d025a28f41bc83770e8625b4522880b025a00844b68a450e86013451e837306f20dd41bb84d509e2219c45388a51122225c3fc83f307ea3cd47ce85d7011a25fc4f294f1129a01d41e083c3090e165452e8a5709b215d2405c41514ae135427888a50ff2248479a897f2712298419389e8897710bc4e289631bfd11b6aa084d7257111760829540887f0de41ba845c804312ec0268021087e0cec405831906be29dc435886d09e610bc34c8ef508da2a3234cd22d0ff65504476891088db240c549443f89760084026848b101629da167c79d11810ab6279846c80430cec25d82ad09ea00841678aa9104a136428b87910f3a2af455b88af11e62a6a167c0210976013434c82cf12922b1c245801111290b3e34c83d909b613d40268011059e39d43e0898912be539c2fd82fb087e1d7a167c7910a2a1e7427a87c112be0b3c58b4699890e12ea314c5dd0c510fde4ff89c28043210401086990632013425d801106761c041af886b0bba22541fb895f1206252456d489589b60f641ba84871dc63ef2420c8250a2a11d434c83190916257c4a488c1297e27dc43680db0ff6046404692ae904b11d4156848b12e11a6626b86990f830cec31044bb855a01343e08a87156220945888747112a240c25d8b0b15f6))) (q (ReplayFast.packedGroup 6 0x102c88e84730f6a1bcc3224609840e228c30448ed89f2102c88e939708e5238627c840b081250241ee88e091c71bac4c848e18b124cc246fd5ff040d065e89e9195032e43e221bc4c3086d22c62959016915322a49a348ab869a073419592771146173c30448a98cae47e432891fe8caf193432b91fa8b6b422c102418989f212542da86750cee599c316813a830f51a49dc818703125412453c1c910f51916a528644914b160c20548a3840e159c10048978dc217ca44ac4cf099a30ba21bc435086e537400e489384aa58121dec3bd07623daa412c6750ce6168409d480f8b0a0f4a405c4851ab5200624a96be8fdf06cc95447e7873a46fa3e1c1132afd1efe0e882068f7313ac6f947b589f6209207ac0f701ea006a346c68d25451ece2578ff68c0b097416145f38c0a17cc00e420983a208223cac1cd04010b6616c90e48f075284646477185621b84085822e8edb18b433a4751892e0f323a4d259288d14e618c85388dab03ac65e466f8c0617c400e45b79dde18cc1aa85b70f1619bc3bd86d502751c8e45e935511bd1a6e2a6869a8e1b177c2f08bbc8e17096c20046ff8aa61a5634a89070ba11b863a492be8dbf1d2453646db8d4a2042010c02115091aa60108a828a53008429446a780421f0a352c0210f651a6e01088aa8ba3008445445cb80421ed22a6c0210f7d12f601087b8893b127430644bb86a612ae3c894e88903528464544778f2a1d4215ac78b0569116e1628bee87f322f491e9230808b04ec022430986660c221e1c5e7155d0af6b3092e8829b0cf4120814c83af133c0eb82bd20fd0de63fd922d1c424af472f42b5a01e18c436a86db02760ad42d5866c86ef015405483738ff648b4189c021064e135caa0811f220a031c017905285df07341a892432a1e50140de818502750ba65758eea84c7126439141718ff223244908e212a0e141a09ec48d0a8d00860b884d109d6008409e84bb0a0a1d0446488cb24521fec1898a611f3a098a09ec02102e20ba43a082ef114e008456a813d0e8e05c427588ef0e1603942e5850b245223244b28eeb156d0bbe23c817085d304f4010817109d613441bc83770956228c407892b05d228a4344891105de11448958477145e1b7c354869b05110bbe1bb837902e2134427584ab0fa24c14010837706f205c426884eb114624ac1748a290d12244456a842f0a9a232c23a813d14c24a5455b8eeb07850ba60b884eb09a21534465837706f212ac401813d0042034c1fc92210fda12143858b0a84c7282c16292e9145d04f6010817109d6098c268837906ee2c5c3a0832707f212ac451854d0976034c401892b119611d408f89110ea6141c04695070d12175c9f18abc804305c4275826309a204f428288c9119648a43fd80211f3a4ba45088a3505d20b14533402185de13841c08020827b0bbc21784e108ea116c1b984fb0902529c25e85d10eda238409e45d186ae11a225ec4fb05ea0bec3bf94a506e1120627d842f09c21d143af92850d5a0bd417d83710ba21dfa1b9c45b09c20bbc0b884eb04c612f4588848115260dcc069949c86e7098c4608a11063e05c4268837306f20ddc08e87f91db6229225ec2631182284418f82ef0e9a05c4b0c88ff097a387c53380d306660cecb3f82471359116e189845a80430084097445b84c6116c37f8a5d0f122c42189c02115ed0bbe35386e102e2225c353847502e213ac13184d106f20ddcb0c82ef0956203c401831314ce549c56d43138d4a05c4268880106260474069844a85df05c426882ef15e2098c1b98adb0f063b6a353c6e102e213ac13184d10a0a232c3fd84e10e1a5284353470d82e2134425d82ef15e11b86131817109a2008437f84bb05de488c09786e101da2b6a37fc48502e11b861b987891db5173623a88b284c705c427484d106f20ddca4f88cb0e86444423a89330fda12141318acf069222c2131c17109a217344018f9d04c605c426885cd10060b8c08f808d023a034c37084e906f20ddca4f88cb0a0e1d0c8888475114624acb0c95e70dfe0b14505950713dd1bfe0b884d10b9a200c171811f068613a41bc8377293e232c2838743114624ac51795071435098e0b884d106f20ddc3a184e92222120c370949f1196141c451892b12661dc413186ff150258643258e5f15191bfe131870d06f20ddc0b8949f126613a43b884d10e8617344018f9d11961fb43708507114624ac37f864b1cbe1f9cb0c8ad48fcf05c4268837906ee527c3a184e9222211d449988b08dff2b1c5018aa90d565642131c70d06f20ddc0b8949f126613a43b786b709a21d0c88884830dc20d64451892b0c8e1bfc34489110fce098a386c37906ee05c4a4f893309d21dbc35b84d10e86444424186e1114624ac38686ff0d1224443f3961915191f9e37087a506f20ddc0b8949f126613a43b8873d8c2a053a386c17109d213441bc8377293e232c775874322221fb423a893311622b1a37fc17109a20de41bb874309d2444424185cd10063e7437084750f4a1cf416985b513cd1b861bc837702e2527c436800f02e213a4268837906ee527c3a1911108ea201c4999461112a3a24adc8ec10c2a293405380e50d6e22ca31bc63706e11b5e19682b28cc71384011875e8b9b05c4268837906ee1d0c27484aa8b9751fc58044bd962e2c14151848f001a) (q (ReplayFast.packedGroup 6 0x1546b178c088a47142446492292b723a2402a84cd069241fc7198577119648b43fd89b101ce26ec0e144c5ac5e338a1d4d62f12be338c43b8c5c849f13341a289c70f710326127867d0192218441f41c393b62fda0d7c50911961fec0e14027899a06bc013847513f223e421784fb2761009e1d493b7069e487427d877d0d6e394c30a8027035e1de400f84cd098a0d144cc87b8898b142446687c9119e1f3426688f30506206c389865d0bbe312a208d62f09890ea60d78027243a007c26683a9068a1ee40538187133d0ea628488cb245a1fec464892f24521334357962f1d123b04a3095b9180e26d460480550aee1ae407385e4835f4edc266921d108627e428488cb245a1fec00f82c503920d143e987b901ca029c05580a909f210444538f3513b6328464e8a0d06e5009e90e84cd004e11d44fc84fb1086250c47c4027a76e487428488cb245a007c16881c9230e4a6c8ec81af133e456c05e80bf1fde3e3c01387e71b1d06be0c881af036e06d404391fd1f1e15441d4852291f3121424186e3196d18de31b89f1204a084480f48f3919248a447c481b8b2a164c61144c59e6a2dd20e4c9db17ee1d745f941c393b63cd45b9401fa76e58649db84c50f3e0cb43a2801f08ea138494287630bae17ac2fa869f0dae023c7de81ad11e619d200fd3b7098a007c0e184cd1036104c4ff84cd039234fcb1784eb19763b141628c7a83931e7c266834720fe185433986750bd61b5c2c38ad1039127fe6138c2309d252545fe82c51d8a2faa40dc81b276e13143cf832d099a13843b183450f72029c356481ba76e070c2668761103614224d8c9db136113169db9619003e070c26684c513f227f62098417090a34da4fcd4bb12fb11d43f7c4e90fdd131600f84cd276e1314274897d0826105c69b962f196a0b147628c7492fb203c26248e39e6a2e62407c4cd101d13160e1801f11c64edc266897d098a27e24bec4cd0ec123fe79a8b9c8ca325f416582d113b63172262c1c3003e238c27093b7065a487478792850ec623fc3a5869f098a461c3289205080655244cf46518ca208448fe858722b527e64ed962f193a0b1466f49f7858a2fe2471c413082e34ea239d34f1f550d5e14189db058a2fca00fc01f024b58649db401fa76e0cb4092879f08e611d4270842f250a4d7c2f58357003e1f862d1867488e74edc26681c3024a11cc27487e090371ebc4644473899a11cc62686af09d60b147628bf888e713343cf832d08e51ebe497922909f2523cadc87af1d81203e2748507119248a427c948f2cee56e43d7c4bf152104960e18125101e11d432280a7069211d427487ae901f13a426687e18a0a1f844644125a76e070c19684cd024a203c20b8d8118921214239480f9e1e206c23a864509c210bc3a580bf26be203c36b481b891a47da239c34508e653440538918824b070c2668125082e36046248485103504962668975091a039447080a70249206e1a288ec8ec31abc16289db17f11abeb178c0a8c6f460c8aa820f20790a0eb178c04838714ec9db40898f120e0448c8637016202d427d87891ca61c0cb04834f0efa1624373881b038602241c084b5065a02fc05e828311c60b72141c745050615b49f9804883871e2433786af0ec20b7405f85610ad2070a4fac7890cde53043b048b589064f0a2b3c48d116900562b3801493df1344519497f92fe54020ffc79303fd195e32c865693d317e49f246378c6e5132449c31f112525ce1a189728e330c6438c497381de25ca46ec30111b9279e60d84191855279630a80a721063bd2356c69f0d5a26b2364cd1f0832354a322c40b0c8a1624364494b8366252a4f1c0e512e9276624285fc9167514483f94d124461adc30a80a701ca22ca49bcb430b9b13ac499880711963b04a3095b91d12141435b861501ca029c2e647e1869224da033c97500ce1f824e9c0db2c3d27364a3832714fe232a239d4d12446029c0728472939353444e3d07f1383029c4ac49bf890a41fa4dec0e50f6b029c3da48eda446534407280a711d911ce27c840b223a0d5c23949bb922219ec2f2ce211cbe025404885db0bca1a6a459c48f116526de2b5918693673cd45d649ad835a102a3dad01d0f6926ae06386a8934f269c9fc47758eea1abc1ae4991885e123c4c889a9a2fa40dc107914e934f055416f49a597c611046ad49a3975a110467e49a18ff648b44fa499fa08226668ad820f230d23a67ce8c5e903f0c5c40f4531890a13a42984045839a0112014c02911d1265e2469384932723dc33b499189f2262e9a2846a930b0c9c6c94981814e0394092497fa8420adc23741a3834643e24bec18709f2508415b847292f7186c529474b8e965672322d01d0c891efe00e866f0f7d191627c840b123244743224971834a06648af496d834a067c89648e38b66238a0ffc62506e1005e0ff801692c700146f14961827606f24afc9db193d255e2418485184525362d7801c929315941494945837a4bea1b8c34f06e118de1a7863688230ae49d64183a5d2301a022c183008a10441884927a5d232ea132c067253d0116132818500892476141820091ff1d142708fbc91f3062c59448f78abe57b2256c4ad273923ce2c2940891db407447648efac5e331a476c7b511d9238e24683d280c7018c98f4435886a238a3dac4f91232) (ReplayFast.packedGroup 6 0xd1e6ad928d1086330a189c4eb0a0a232c3e9882d015602a491687330ff6007c1a3841314320c4a209d22d28da1ccc3fd801f276e0b144f58312868f1ccc00f8aad062507fe2758d570e06354c24285052c5e232c660922d2c1207fc6aa42f389a2032400f93b705e60d1c29180710832104a291c3472c3235521a3c3470a4613a46a98485292a3304293c2c51d8a3202179d3b70192007c17985270a22186c559893326c21fec22e45278a4e120c9b18d1c8a4f0d1c45942f3868e0bcc291c61b00e226fc24ad3630d910bce6a98485292a251c66088cb245a07fe162946d1901032600f93b72aaa0bcc61881ff0192586444a41ff89d207fc61642f3a76e555400f82f3092a148c28084cf2c323572291c4831002348a280c2cd11dd12562688d5b101613ac47783d7858a3b1464342f389a24edc1eb82f3003e0ea42418413ac324d8c69043d785e64edc00f84d107ae10469b188b487af17341a384e90e861144b17882d1c6641fc91180a70aee185407390870a4e0f5c433867f10c6242c36981db065a1e7c356876283b7331416281da85e74edc00f82f3099e17343fd922d0752120c3d282d31cbe52842eb92e718dd0bce26785cd245a1fec1a384e90e86114420884851c2a26fc4a3946d105a38cc91186150432226405386b901ce421c1eb8867085a1f2c19382f28823133ca508c8326c60b1445a962f198507fe70a8bff058a3b145f641db9d8a3212064c7a5059a03245ff41879f3a2fb2064d62f01d6120c9b0873d1835009ea3682c517d9007e0648027082e007c9db81ff030e311c461892112561ebc44c8c49128e1c0c6224187803e03240ff8027082e13349db818703b6360c38187b31afd076e26688c3124224ac914889903b507fe9db80c9004e104c00f81872aaa07fc40084411a8107fe26684410ec10626072865c830f0324266929b0b99032601384170826007c9db80c9030e3084623936318921c0c4e68c44830f03240138413003e4edc0c39555189e2e0461381ff0f4a06220ffc9cd1899061e9db80c9004e104c00f81870f4a14045bf81891849061e266834903fe148c62540c9804e105c209801f276e03240c38703082234ec6c184950c8a029c275834502522d0c40344118192009c20b8413003e07fc9b18d38830f03240138417003e13340c384111afe360c3d9c485068a23b4b17884319b910461a287b309d610423d9c4170826273469b4779882e27346c041878192009c20b801f099a0d1c0ff85231afd03260138413003e4edc06487030f4a1de40c38d4103122f920c3c7030826061c4008bba830f1e943818413099a0b340c48cbb168658bc40381868ef34edc00f80270826032426685010ef220045dc47798f4a0b340c48cb901d617349b087fb0c2a5284412869d18f114060ff80268193104c26680c90a021d86aaa8d85090a13ac2628ec50cfb0b1465045518f26210a291c485139114061d49363090a34f21d4c347139103260ff83a9090a0322208c97516860394a9840c98a02104c5a188072aaa032469f43a9899a368a0ffc4cd126d06be62588c316f9060e2418d40804f009c0c181ff099a13ac28388cb245a232491481af003e0ea49748c050eba30221d4c49512090d5ea508bf2830707fc26684eb0a0e232491481af06ae060c23a84cd07521bc442188e1130211ba1d4c4cd09d6141c464922907523a244de95b886af07fc26684eb0a0e232c91681af003e0d5c141c4cd0aa21d74141435783fe06bc00f8411276d07fe1ab8026835f009c00f93b7099a13ac28388c9119624bc9168357035e1c0c3d292e7029e175c30a94611cbe313a0d7c1af06ae07fcaaa83a9890a31320ffc3a9035d060e2758485030506be291835709d606bc0eb8793108607fa0ebc4cd0a0e232c9168c4f189a1abc43b89f6835f0d5c266867d099a13ac28388c924523a24053834906ae232c16287fb03860c9c71081af27f2075c04682170185197623a95028a4712543d291f686af13342758507119248a4064c34513c6049a013d3b7004e032438183570752120c61343a988ea13343f74357899a4edc00f802701920ea42918551099a13ac28388cb245a1d741ab4523a76e007c01380c90752104616284cd09d6141c465922d06ae1d740e143a98e0613342758507119248a41d492e9059a302a1d4c4cd09d6141c46588c924520d2471595b90d6e03941d484750f66268441a43a98f4a123c8fb40c9a76e009c38180c908ea133427583450a0e2324914812701ca25f427c93850dca061e2758483124d032626683450f72029c4c88027a76e133401380c909d6141c46495550ef1032690e93b7004e007c064818703ff0ea428488cb0ff613342a8865d0ec213ec72981ff0822057c9fc43a98a4613ec72981ff075206ba291c4cd0a461aba0c3c0c9243a4edc013801f030d19462fc9380875317e416e85af0ced061e266824f07520d143dc80a7133e0b440c343a9aaaa1424465922d0751032628488cb245a1fec90e93b7004e191c00f84cd06b21144162865109d63cd40e18e5f2a823884488874107ca0fc443380c922e51946421842f052a13341a287b9014e1f9c328899e8fcf14244db88c88ef352ec23a81b28cfb154432ec509119248a4adc8e8900aa13341a4907f1c6615dc465922d0ff658bc07389b51375)))) (q (q (ReplayFast.packedGroup 6 0x13ac1278509090a148e357826d2c5e3342127c4cd0a461214a4a8505119655bc6008ccf1686093a291c5230a4f1fb4464922904cd148e6668d6d03af4ba491481708077001c275803b099a075c28484850a0a232c5a18d7104da313a284cc4d1ade09b61a28af083af001c275803b099a141c46488cb24521fec7ce826d090a075c68286411831075e26684eb0a0e232c3fd8f9d03ae0d145788495858a3242136cc9f058a345201dc4cd06922bc4291803b090a26fc76285051c66488c2bb88cb0d72039c07487fb245a2d0c24a82c51a0500ee29184cd06922bc43a18c371a022b2c6b68509127a05c41938933100e232c1628ec128c256e40948505191a1e0c2bb861d01ce03a40548219020e04143ff880308025334496826d0a52541c01d86a68a4713341a48af10a0e38ac43d88c9119615dc91487fb245a56e47ce80e701d2142435c8495058a29244dd8d028a131fec3c182c51a01125664789f30bc9107e19d937e87af2884b178ca4854b0c6426884eb067614ec2fe424b9016331c0c4c4d12c5d001e00393b6804f1e6c70b4007800e009c12581890e06134427583d70a0a11d4217841f04ca02dc31d8919054a11121ebc4eb119248a497482cd198d062600380b709a225649b081891565092e013824b09a2001c24a848509d60f5c24d88ee87af12c41eb44958936356a208c94724fe1cca125c007004e092c29180270822125470a8cc108324d8c65744958a461044013849508320b1427480271d8a4d8c637449589d2149a208c0270929092e1068349049610442428e150a12286446584d10ff638e491194d10a62563c07386e48823330c26885428497083420884850a12232446592290fb61fecadc8e89058a039c12589eb170e1344ac786e581261aa2208c41113b60b1464146d3a942314a298cbc30a622e4a364c5e31a1d17de12385f68d5b107c152463f86a24c9a2edc79f2ad61b5c0bfc18502fe0b72022c62f0fc100160028044804f009c9db453b863227bca5f449b8c8609921c5c0b7290d099605b840a83973e7479a8b8e804f009c0e5800704ca1c0c1c584eb2c3213346c18eeb11960b4c3fd8f9d19410e2eb0c84eb069a0e2c914963d25d20734166849a871713ac26687f911923e7477582d3193509962ed802683d309140f440898c2a0182013c4eb0a46072c003834d099a1ab4044838b04ca009c2428ec52c5e141446588cd0ff61f2479a88ff11c62e0c27d878905a21df458e86b727a1009e275853b004d099627584cd04ca1214b17849b97360ba466e438b89d613341c596090936121428288cb0ff6192224dcbe305d236021c5c4eb099a1b4c13284850a0a232c3fd8f35058a2e3a132cbe105d235fa044c4eb000e0d34266832b039a1b2437287450112121428288cd0f92099432e92412aa2175c301808f2496501402380b3071509961a684fb0f12126c3be863f0d6e1b9c4fa4089899a1cf47ce82652c5e03ac371841713fa02246c0426599c231643c482648e7b13ac3fc87fb2452232c9748eeb19b51b9600386c9099a508c26284851b091b4e27594a11d8a1fec4b78d7e8d930b1436480b7071d1b2627584b11b0a3b1465046ad89d60d3426686ad1192232c914963d0ff64ba40e68f9d1e6a1b4c16286c917311b4e5c686c9882e203a356c4eb099a1414283936313f9192616286ac839719240e58007064e1104381834d09d6364c3648bdf02e20a6c1668b9882e30c9c26681708d930c9c2758d930e060cac93395f5100e4ba4217848f11d6337a356cf9d1e6a2e4233fc0eb0682274a32ec8c9119648a43fd92e91f3a3172324c1cb0bb7192400341cb800e148c0e585db28461916af283270882121426684eb2c5e364c5c682c51731176ea1184eb0c89072e2918007041a11442ed84850cba232cb4c81ca8cbb1334282850909d21de22edc5db134a13a4322c441064e364c5ed45db8e9a02dc455808d1c22177cafa8d80839757942208947039623244658b9112ee48a449787fb245a56e4a308ec101d2039c2bb89ba839757941938441090a1d0426684eb128e58bc46488cb0ff648b4710811d1222397c04883e501aa1a2c2ed911110ca10b416281cb0f962e741a484008a47001c280c0b70c6a102a209c1cd0f2a57ac45180050ee10d1e87d887683570cfc0b681aa85e71a9c441426589f60d3c3be86ed0dce0e0425a8e530eea19bc0e88944804f33840138be283ff06b433941f19e6a025cab440c9864a179c3a08f35012e1fe43ff9537080220cc0f84027ab7e4ba200fcf9d170d001e268801f276e001c27580c918621c0c61684852c5e14145ff88cb2c1248b40138c2e8193007c9db800701924d8c60d89e709061424b1788cb17fe1fec16294a117d9001e268800683b71adc1b7877c800f13ac17993b709f2007c003870303b611d421784690d6e1b9466382bd05a6321a0edd3b7000e1c0c179801f0a01001e9db801f01920bcc0ff834509d613e40ed84751016121445a8747069e10bc1c2897508d2356407286b70de21b9c376812726da330c40382bd245a320c3998bc3068e02c405a8265000e0e342cd86b308950d1e27c842f062711a4373840b123207ec359844483b74edc00f80c905e607fc275962f06260bcc9db84f9003e076c66383851989076e9db801f05e60d1c1eb960903b5) (q (ReplayFast.packedGroup 6 0x27620c4c4d1000e00ec125801f031211e407e962f01da13440e488cb245a1fec6628cc31cbe09b471085d717fe023493b8b930822079466087932161062665e87651a89061e0c3801f000e00ec27f8e2308ba139c23c818901b65a3c7628cc283130624629445d98fa35142758ec48507156c28c4187803e00ec00384d1030e11e40e488cb0ff658bc36941879a8e32f41418c7c803f007c27f8187025e0d5eaa5824a830f00ec00384d1030e105c0e488c9119648a43fd8f9d06ad061e268801f049600ec003878908ba072446587fb04da04040c3445d89d61172284d5550495117622e8c7c803f007c9db4507aa4e33ea266d52719f10d5ea938c60803f0b1426880070076092c1ab81c9119648b43fd88c924522bc4136900705c6061c0538481099a3e7408f8c85011a1ccc3a987d9003d13362688f9d190112063c9863312190d5e275835708bb3b14a598d4488b700ec0038417854a33ca1c2c4e90ff21fec401892f119624b4a3095e90a0d092e15283850076092c26881c91192232c91487fb1f3a105c0e488c92452099c1698cfc882f099c643424b870a00ec268845b082e038c125441780761344162841688b7038c67e44178392232c3fd88c92452099c7ce8c86870b001c275803b1a921344679800700760e146a284172c32351a20bc41705a631f220bc34901b6587c16686d4870b1214a4a8ec5197a0d5e1628c7c85d3040460b42b581b655e2141c4eb0cfd07ae79a8baa8397071c11b81ea8393139c40e403b854a00ea0d7c78b0c6616dc9ae94de83371a8c14f418f86de432a0b8c785118100ee9db803b031e066c0b8954b00760d5c16984cd08f2139c28288c92452401c05381c9099a09b423c84e70a0a232c91687fb035e191479a8b7e82e3063c0cd803b2a9600ec003955502e213f4b09845d09d60ba45e7864517990726321840a838702dc0bd9482831f13fc097819b00760ad42668007007655540e1847909ce1414465922d0ff6072c7ce818f1cbd070e15a84cd08ba13ac77588cb0ff648b43ae81ca8337066c0e193b70076508c01d954b06ae0a0c0e44357aaaa00ea0e4c03b000e5554aa581708387066c00381c3099a072427384790a0a232c3fd962f294231420e4c4cd194e14243fc92290315070e0e1819b099a001c01d81c908f2139c28288cd0fea0d5a141c4cd08f2139c28288cb245a09b4141435788f209b4b17845b01b62f9a0e4c1c9056b13f41c241c9aaaa05c6275817083374edc162819b0387508c01d419b8076001c26682b503860b340cd41c389ce11e428288cd0fea09b422d80db17d1066e26684e708f2141446687f511961fec136845b0902066c20b955506ad066e26684e708f214144668af105c609b43e488cb245a0d4c0e1819b0391120606d8bf483871e4cb1d84cd09ce11e428288cb245a1fec0e1811f0ea602346ce42b5890213ac26685051dd6148c16682b519fd148e41395552029120626688cb119a1fec3e48509059a13ac1a98783090a12040cdc78909fa066c3be852f0a561adc4fa4481899a555424089851f3a323a284cf9d18c500ee152803a898b1ef42e84495862a090c0a295bb05e209ca22dc4792c4907b612281ec824b148c61c403b807613fc092812f000e1334275845b08f21414465922d119248a424a85090eba1314ac3865c8a1344ac66f4495899a13ac22d84790a0a232c3fd8f9d245a1254284875d0cfa192426684790a0a23249148d91071d14261628c9c892b1334275845b08f2141446587fb1f3a27dc266826c88b713ac2668d6b1dd6232446592290ff64ba47ce849519a1049601d800709fe04bc26680e309d213340928531090a116c20b8eeb00e20ba446492290a1238e49748b948a13148c0b8445b8a1205c2092c4e908b614a40928eea8a5313a426681250a761412092c8c911961f6c3fd82cd0249116e27484cd0a52105c775807111961fec7ce845a8a531334294853b859a4052294c4e90a0a232c3fd82c5090105c6266852901d64ba43719229082e05c46b44531899a1414464892f069258bca6894611996029c30a841700e20ba46009343172914a666789851995148eb0c8c368a13586480a445d9ad211045e543a98d121c3a127c0b500f2030a0ebc4851ad900ee280803a834f50140854125899a3e7479a95c7179a2e24a4a82c51729038e1a48af0807700ec0038125034d0036b0b800d0bea17ac07141a789d613340d3824f03ae11e413686ae83af13ac66881d71ae1093e266824f0fda232c3fd8f9d04da30641698bf8849f0b3468241a78a4e069c1278d03194e54e40b8424f899a093c24183a90a0e1e9422e8933100e51849748615029e32c222ec4cd0ff62d0c7ce82d3191d0ea646587fb119248a497495b908ba333a127c4cd0a0a232491492e9180213341d441a789fe0b34097403b8076001c26684eb034e093c2428ec50a461214a4a956f194e55ac62a424f89d614242938ccd1a024ba440387fb2ad61e0a0d3c4eb099a069c242850511961fec79a824f0a5214c41368c188a631334b1d86488a533414b1d8bd0849f13ac0d38ec52ade093c5c4956b1745093e27f963b025d069e27585090a4e30dc68082c5059632343c18b5f0ff21ffc3fd9229125e15ac41488cb2b723a24a308505020e086cb1d81a72b8d00ee003803b099a) (ReplayFast.packedGroup 6 0x19b44ab86af09be0e0409e8c4a8cdb13440eed62f058a301a0d4c01f0daa077416284eb090a19b4268962f0a0a30240d488ca83bb007c27181dd058a19b6275848509a258bc282866d136a302c465832306921fec08e811f2446534406a80d90d511b5600f954b0dc6251c46586d5035348b40d446d5890a133cb1782c50da91b8e242954b09a258bc1628c088daf0f644dc46d598122dd42088c048da711d42a343318662539a368d55517f1009e27180268d5f121423c8c368cdb2e045be871116e9189e6f180110acf159c4ba4613811a273a2dac05b04f90bc618e84d50b6a0bc49dd45f391ca1b7c2f945db86764aec435886d245204a41bb81268adf0cec1fc41a9a66a23920b7c16f043e15bc0d445238a460ef62ed83bd0a15176e1d583b707723dba291cf911f09129603e807900350be62528dd31ac109e604f930c80c3018472688c081ff03fc309406180c204bcb1d86e284d708fc29141dd8146181ca19406180c20774ab5812e849724cc4038a04839717ec3c282f90e5e198c17a862b0ef6161433640ab815602a434d4061825e58640ee812f039601845cb8b8b17aa092c2a78bd8839704bcb0c81ca83e34f2cadc41cb83e20774097961b065a1e7c03084e10ec61a2412581cb18fe570464c41cb8396224ca9c884a8397072c93a889284971e7c270946b0bd60cb43b180230c560b742d2867483e30774097806118ae586c65f832d0f3e036c79a87fd109e1384a3587630bd61a24011945b166616943b641cb9e6a3542030c1dd025e072c3cf832d059a1384a3587630aca17ac34f85db021601820e5c1dd025e586c0e58b8b16f62efc26a8f9d11e21fe45e496090f5e2f620e5c79f0596586c0e58b3117e231fc0e38237064609ac0f841cb8f3e0cb4b0d831d04960514270946b0ec6175c34480db04f22144429883306ca3cd40e58c2884971e7c165961b059a2d9459686e7068a036c3fc951724522d6cb048b691d12029c20586270c5a1b5a086c0db021a092c15a434b8ff627520eec1dd0d5e35dc57b8d070696334cb0c8e151ae50d2e1a581dd15ee0b14683434b83ba2bdc683834b0dca35ca1a5c34b03ba334c64986af0a9e35da1a5caf703ba341c1a586d12cfa2d8c6498bd3063a1abc6bb832d0e8a036c1a484f12a2e357c27086d5187a0dbc573876328d61a242b2869f28b6212c91481270252039405389d114621b4c18646d5846e071c2da89651a951b460ee8c930d5e35dc368854f19a51b4657b81dd0596341a357c1dd15ee341c3c488c103ba2bdc4238d068c8b2cc412a8b328a6b14d49b340f3869203cc368933d2b2910366218cd902da2da2125c24b0fe1077657b840d03ba2e94b0c864515ee2e9416295968c8b2f6457b8ba51716191416682d7172e1eec59146458c8a2f643a28bd52ade2f24357843f177d1b4e3798dde8d5f2f54ab78bc9171613547ce87af0ff1191657b8ba50dca2f645bd861b17aa55bcacb946326c22f2449c80e5101a1ed4744447b86de39120eec12f2b0e1ba4097840d08f61b9432286af2c7e597c18e86d519aa542410a80db100e1fec36981dc8dab1d14ab78e15087e3322357c645069a58fc18e86af0a9e0a6c3ac8d4c8d5f32fc66a8f352ade1fe43d78cc88c8b1d1466c8c990c8a1abcb0c8d7a8d5f36dc21f8d64857b4ba415e968f100e1c1435746458dca354464c8cd901d6597c6bd8f3509aa1ff42aa82b5109e1c14449447b8dd204bc3a286d508f61b9427886450476071c30d894126c2029c4e294ae88f71b54374847b025d19166018bf10a9e30fa23dc06d0f3611ec70a8645197d1b5620686d5025d1ba609782c50dc51b9e79a8b528dcb1e6c03646e3825e0dbc03646d58e8a310c64c80db068a035c6a8806d07b2138c3cd8d7b2a2e359427c87c311b6028605a80a107f51b4e0f08118881b1034aa5812e88f711ec6a646af909a224a206c847025d0c5e19b83170819077666a81dd1929129623e847f1a61077606d825503b9103606d966b04aa0774436427789e258820eec84d0ff6047408c827304ee12940f381dd13f50c1e50e84fd09c64fc4206863d115e07ec01183070dbd1a9e27e8685816e56a233ec311044a0b0a330d4070585197e0a28b328cbb02d400d453989aa14e2215c319067a1d0c007886d085613c418c84d5067a003cab288750f8a21ac04a80c724521aa409441d183a253b2324d2f100990f7e0e783de8c8b2e5c06b8c028a47164c291447b81ae30fa09cc433003504de09b813908010fd6b0686c108f624d43e483f48c7f186c3bb463b81fa425a319c0fd216114ce70185328bfb136422445e58d0a1c5a023c04704090bbe19782ee8b6f0c9c38e413f86a63a643bf813f0dd21bbc312894d0ced06ce24581b281731a8405c456b8ad61fe22dac0972ab23cd22a1d6432c7114ee0b287808a630974149452989aa511a291c65f07da1982140c2812b89146619986030ac21d9a285d1b523e20ecc7c3450785c218fc16f44cd87d2461a22ec5b5060a252222dc6910e31105e3c6948087af0394156435781da0ad615a8f9c8497128c4564189a76e007e00f8357030d007e12584d10312007c01d81c9119248a423c83d701da142a125c45b031306241698186831300ec00f84d10312001c20b81c9119248a423c84e70a0e13341eb831b0676))) (q (ReplayFast.packedGroup 6 0x5e00b84cf09d60624ab388cb0da61412038c30f192100ee0c48327099e528406d88030c6224b423a8476802f005c0c18071007606240e4818b0152323a0c5c2a50076134427594a11d8a1fe43fd92290b9a062c6818d6d059a333a0e4c1890bf64e6a054d36312d101c60e484d1002e02a41368f9d191e326c9b18071083231e2136c7f90ff624bc2e694631ad102a615284d1068a005c0c4830f0152322c631861b2c3226fc64640a9854a13aca5087f9125e518c054961919fd060e26880170312007c0e4826d194235c418f80db0c62159c0c1426d868a13ac00b8189061e134400f8c9111fa3b1468296191add07ee098818683af13f40eb826d014207ec9f8426d83ae0284183401fa76e007c3538188815304c47628d66804f073419592772bd6225a00fc01f070e062200fc0170642061c00f84d12aaa02a4381826d004e322c4f984e2804f009c00f426d84da323a054c01f2aaa10fc0138607082232344f984850151181e0138411191510fe268826d0822323a190c43f01b60c84267801f0da618c221fc13129421fe4914843f0f1e1c0ca6b818b199d10fe00f80db063e134427586311d8a10fc2b38d6c8a4f02fc0c644e7816e23520f9c05b0ce506a605186070666498201dc47909ce00ec0d486df026203b40d1847909a20a94b17826d03e631ac62d8187014e12020d4c47909ce06a401dc4cf007614120d4c13103461b8c0d4852719411b8e09881a3054a149c63646df8396062236ad56f1a251b46051859e89c31384222465d87be1972140c30505010cfe18a9442843b0cfc10e43bd88ea0ef226fd5732cf5075e26f81d68c030cec300440f813e103a2adc0b511b509de27582768a1f061c5f8401784d2005a1efc09b07bd0a0e2ad850e806b00d414145418a82021a35ac6b5106207947dc46b5a24a1edc8c5463189d618c428245658aca1ad2364c5e70d9118061a483451831154627584d10a0a25ec46492292b72232c3fd84d106461544ac78093018e162e9148743069204dc2c541fb85f61b7c0fd860127351aee86491f508aa475a064c1c7019104960928c1083af044c21981d68d5f345ca908caa8cdb2f2c3868bce8b1756e43548e888a7f50242c595288a1326cc67e44ffa4ce201a0d1c4ff04d2005c0d18189025e0cbc0e6834d014657ac48e41a3834609a42808016887f12142418d3c834713fc0d1812e87f7133c193850883470b4c0d143c1a456270a0d1c189243a13fc26f812f05a20fec2e2843f08ea48046c583c1085e0a440d19011032d10fe1348017243a13fc09782d107f61714162820d087e03f424f90cf231a48343368f95017e030435d818d1fe647dc32d853e8cdb46340d29095077647da21fc269002e0fec008843e87f709a400b921d09fe04bc1a688c10b3e02f426f83fa87b7461c043819f1f1d074e0598dc6813b074c05783db013a022a31fd591051a568a0cbc197148e27840cb4631abae232a309c3a323b5068e0d1896d2a7d068e8ca81a31ecd182ea9d89712d0246522e7c231045a160c18645a980824c7222cd0c308b247322a8c32309a20472288c5a90b66007225cd4c922b50fee9ab84b9095a0fec06085cf079e157c305440f839a0cbc76443c1885e56ca050c4df07b2028200bc1870392005a0ebc74709fa103a0e4c4d104d900ee46595670311009e267962d0391005e00393b7002e06a40c482d309d613440eb80272c5e0b14667402783ae259a00bc187276e001c013803b0782005c6a18d690146144423a81d70d56273a288c4cf0c25005e1e08189002e0b4c26881d7058a25ec2a8401789a2028caf58345069e0b4c0eb94d1014e0b14168836f2a2a005c27e863d0be50f064ad818880770f8c01d4027830e4edc0038189004e0f045e5898f179e138e36980a887830f0416981d788ea151c0eb43c189a213ac28288cb0ff61b5cac7402789a2009c27185111796571c4bd83c117a1144601384d10a224054309d62f058a332a288c02709c613441e082c50aa214444bd893308ea1fec35886132b1d15466b7876519a114261c2811c800f0c3c00344118e8e25921c0c6310ce9092e436824b257508760e3823704390dce41e81aa864b1784192863e815313441a284eb2446534428280550152232c9168372861f189c187896486e722f41b941dd9022054a0d4d61b0a11061e1c081dd0352061c5f7847908222fdc26780e32c5e2fe4a598be6830f0e040d4818703ba1c0c5fc834908222fdc267866d09064d8c5f5441183ba58641c0c1a903ba2fd41c0841117de55bc368441183522fd40ee81870702586c5fb8947119248a424284cf2c5e2f9c2a88bf9069222044df438183522fd40c38bf307022fbc3578bf7099e251c2088af111962dcc171922d13961d4a357c1a92ade2fe40c3838703b90e060d48bf317ea061c1c08bf7128e10444658b73014657ac4b193f8870306a45fa8485030e0774271838117f20d24268866c83bb06a41528be8835306a416993b683534edc0d4801f2c361abc62584d10da60772357c485003e586caaa84d109d658bc28288c9119648a449787fb245a0b146058c09136a3a24adc94611d823884aa089111cbe020c07480e70b921ae435f802f0d1e1a6a0d4c1a9276d19b655994db29a106a60d484d10cda31340718c3703ba4d8c4ab466d803e) (q (ReplayFast.packedGroup 6 0x1d6600394ae80db001c036473d800e597a399c00728a91cbe003928a8e57001c6644729800e265238ec00716f51c660038c40883b001c20e4711800e35d2387c00715c91c360038d788de7001c6a746ef800e3532376c007153d108e00384228913001c24446e9800e300a373c00718ad1b960038cbe8dc7001c65946df800e335236ac00719ad1b4e0038cd88d5f001c5e446ad800e3492346c0071ac119ae0038d5e8cbf001c6b14631800e3592316c0071a15184e0038cf48c0f001c67445cd800e341a2ddc0071a1115d60038b8a8acf001c63f4551800e3222291c00718c914760038c928a17001c64a4505800e325a275c007193113a60038b9689c7001c5eb44d1800e2efa267c007174912760038bd28937001c5ea4485800e2572241c00716b511e60038b3088ef001c5964465800e2c8a22fc007166511260038b38888f001c5b3443f800e2da221ec00716a510860038b628837001c5a34419800e2d92204c00708410fee003841a87af001c61443bd800e30ca1ddc007187d0ea60038d4a870f001c6694385800e35ca1bec0071a650cb60038d768643001c6a8430b800e35f2183c0071af50ba60038c4285c7001c5ec42a5800e34d214dc00714f509b60038d1a83f7001c69841ed800e31ca0f5c007183d07260038bb283470d2427886991266201c760812703171adc1eb4187800e319c6498319297a52fc645886b10da13cc245842f1dea1a6464e878719350476278885e82371ac427040fb8f3a262205ac4f1067603acad792e905ca566a050d07320f60e6c83b40058bae17e4047800480c7001c68580630142122c68140a1800e018c68580a11a2e55bc07d40a1800e018c27780ed1a161454050880924fa02d43fa88070ff6114423a811d19de046c22f84a31f3a31ac0c382c726ca2cfa0c3c06308ea047467780fd021e0e8c1ce90b48237001c0318d0b0d6e3a6465586c501f7126468940b5800e11d468584610d6e126468986c10d8a345c74c8caa8143099c320818680c7001c685818b09ea018c26c811b0346028468780fd016a345cadc9361100e185430d87fb182e02dc1a893f1252e07ac67d40b5800e018c685811b0142136405a935101f6033c22340b5800e04746778d0f1a16046c05080b500d6247c2058cfb0c8610544d48c168143001c08e80631a16062c26c84f50346343c0088cef218638dc20a8cfb07b237fc21980a10811068e0038d031a16211449d86d51a2d062e03180ed1a05046e08e8cef08ea11f40318d0281c719dc31685c280c7001c685811d19de136421785c1088e1a24069898900c6023406080a90b1e1cac6898487061e33ec26a811b21c21ff2031c30f000e342c4c484d9085e111c279811d19de33ec26a80e30aea1e446898d17090e3bd40d887f90cd63cd47ce80a9175631ac031803f0102037c14e925481c7001c67d8d0b1312170421784d909e604746778d0f082a038c23288b11dfa3aec9228e7c81c7001c68585c109b206c4a5a848701c6344a0c4c6ed29dd04760038d0b023a12440c484d9131210bc9af86b70d1a345c033c49b0de2019c470411d800e342c24b80071a16340c0c584d9093a344c08e80d30346001c681847f1a16136465592d50baa202421387c9075211220d1c0071a16047406d8c6b01a6340c0c584d9093a344c23f80ed09ee0624687835303460b1c59f8593219a44e4af889128347001c685811d01a6340c0c584d9093a344c23f80ed0312343c1e6806f00fe01e40878b3f01f61fdc2c980cf12360df4224411d800e340c0c58d0b09b21274689811d09aa33ec0d183450d4e305a0d1d5171a0504760038d0b09b21274689847f09de03b439482e32af204720c5c0071a2e062c49c8d0b09ea0d240c48d0f2ade344ca3086150c36305c05b93f119f6135435795f9059231aa0c5c80d04cd06260038d0b1456001c68585150f461e446898d172ade13c41a4885f1a05061e1748d16830713743cc851682770d5428e41318ac64e92092c2f51bd1042ea9195b881c71d2c35640a98a460ef405486130a1502a61dd944a80e313d4264403b8d820d24a274017800e005a00fc5e10bbe2e8200bc65f172d001e0d180070a02005a003c01f09a2062401d80e3000e01c41878c8a80e313a419384d10312005c10683fb070a034c06c80d51c42162c04688c90a0a11d4af34007800e134400f80e30152062401d8017191e322c0d48b890aa21214b0c8c8c803f02a40c4803b003e3274085812511961fb403841258076005c00f87fb245a38843998e5f011a1f645c8410b800e007c01d8017031232840d48b910646134464887ed11961fec36b811e815300ec05484d1031200ec15280e3061e318a054c01f054a31b201dc03b021602a400b8501031211e42428483024a0c3c6954125a9421ffc4198189061e06246b68d690b762d849cd859f0bae023405181ed179d042e9db9619276e062400b832d069a02a418f8131294212143fc830f0312287400b801f1ade13a4085829b1999042e1a4874506a248a4497963d0ede239c182830b03aa1adc0c2843d0047008c86f40a989a2524ca504005839a0d44370810b039a0d4437085c7030a001409d8202802f005c054803b030d02a60548017030e13ac26882a50262528476287fb0b9a0492054c017003e06240fd830f1875) (ReplayFast.packedGroup 6 0xc64ad7413d825e00a43c9879f0f4a03de18586d51c2a1c32014c15b01ee0e1c0758341027a0d640148141065a13c470a89d30f0105060ad813d028200a20adc13d005209a4036414181b603dc1c382550f1e1e241c284a90e2104f62e6879501ee0e1c19b87390053061c014812e82470d3c27d945d0efa185435b8649035500a609182d30051048e07b80eb070d00a6014866b070a03dc1c38e15065a13ec1a7813d03b6048a09ec3270f29048e07b83871c2a0cb427d83410f2a10bc09e84750a8e0ea4220849d0282201c09180a7062505063ca84d7085e0d3c3fd922d0b6e4fe47108753028212d40fa815a827b1e5426b80f7070e3854196832900c2245c46c868901a604f43fd922d1c421d4c04685d702820a4c0ad83ff0e65056e1a783292bd653740af836f06e105062eb808d01ee0e1c1a087950e82094c952882b03be127209ec0f7070e1fcc42b8915021e0a9c389819d05a21082014c3850f2a03dc1c384510d8a11fc07e83411c9213bc92795170baa4a9c403880905ca128c91687f524fa1f243a9810f08c200a438940f7825e0b341c28061058a061caf2871080b707042e2403d825a0012013d1930c9e4672002c50100c20dbc01e82b9000a0b2c01382c5057201843e282d911761e6c0cb402780c2009c1658446804f01841628505007a064407b82b9000a138c883944921120584005800900b60c0c38881e90de5001601e834d065607340b985c7017a02bc2c492771146009c002827e81ef00f415c806101ee138c19581cd133903de16280610a0a016c23d871080b70b140308505028a036c18f803d059a1c3402d8231090218542c4830b2b120d2408c8f352a2e0234379865f0dd616d202dc061059a1c341b5836f007a0abc162850501b60d3405f81d32792016c18882270ce619d42af858506da0c3418586eb0692545c32f405b942628240cc8a0e807b04b4162803d06de01b201ec12d059a018409e870d05960b14282834d06de0dac17580db063e0c2c1a495170cbe03dc0a084e302d20adc0bf82ab02fa08ac30a82252b12046479a808d0de6056c01e86e100b500f60ad803d0cf908ae0308505046607543398061088e138c18f80db0cea157c2e18611091a56444cb86890fda29e20bec34d03a608ac11193c90ce619d4370855f003905a6030844705d60c2c0b480a7017e3a2440387fb1e6a1bcc26f819482d31984410823082830dac1a681cd02d2050420940f781ee05f20f9d18f0c9646420c2c4dd00c105a60c28351039a0cac1c686e112c20ac209ec169064e1d3416582cd058a08343fb836f1002175c0f9850b09d657d4ab787b90aa204f433986770c2a18bc9b99461069624ca0f9c2cd02d21fdc1b780db2bca577ca6683070ff21a24afa9229125e437c24d946111ce110430a818503e61bba400c4d7064e1d4c70884a71242036c06c80d50b1613aa3cdc74d05960b3484095ef0792151c22587330f350b663059051032b0b64a9a819303291fde16282cd0e9a09463d5806c82d30dbc3a682cb059a0b140b482eb04a21f143fb850b070a59bc24d47f78fee57940c347f78e9a57942ba82450bc2517c513919a84a3073419583510fc20e34370874702d2274412880bd114505f616682c502fa02cc33047ef8616579418347eda4ea516a3f3d36105c501c626d83d900e1179e2f387e7164e2d5a3f3c5e10bbe2c822f3c3a9164a179c5b647e186a24e3a3ecd5e509351f4e2238465088210f23e2c44708ca11e4b3784208f7314142ba84410acd19861a886608af715eca09476589b23ef2173c76505ce3dd41cb8f828f6f42c48c6810520dd1ed60fd82a50d861b8a1a1c2a503920d0c200832b29a50b6616c913c87c30cbc1f0820488bb0cbc13c815d07c311741004129864e0f8409447b38c822fa2215c7cf08551e9e3c689828a630b7c358853086ef186ca3193612b320ddc499412989e21d0c09447a1885e0a42397c4f513051bf667384ef01da587a304c0ed286239220b2c35302ca18141704531865e14c229dc3530a7508261bd93768377082458686fd03750f86278921a84132c3410483af072e3dea104cf6f074646a204dc3330be20822011c0230039022e0e7809b01160f8430443a987521cbc0968cf68e5f0ea4397831909161e82397c3190e5e355c4a587a1a97a350a397c3a90f42136427b85170a061cba3d0c6cd1a851e6e06984a68f2b018438846c18d821e2e19e94e48f0b21ac217848b1de91c6e26e871a8e13137438446ab8d5648ba3c1c48726c91e063c085cd0e221e6c1c247818f0234343cc8d0e8f031e9c3d08d7e889311241248245099d1dfe31682410e3112ce2f084b28ef7466cb4491948ef308fc11d84648b2716442c98b448253177c094477580c2138a3b8c49102391cb63ce872c8edb126c0a2850a83df0c8ca1f81ee8ecf136c9be476580de0b9c1d183af236109ce12a80db04e51d8603087b08893112423282470841195e2ef84a682530c9c3ae84a71c2224840179229026e049c4d581288ca7195c45486530cb6484228ec385047e0eea212d30b08150bde17b94fa85f30ebc21241878a3a0be40c3451d85f2319c18c851d297a322a28ec9890a390be6096851c800f001c17c4645800e1912206c007081901860038060810b001c0424599800e1662212c0070849))))) (q (q (q (ReplayFast.packedGroup 6 0x53605a831909e205340ef842b1835077e4aa8af681f703ec11180b5067a48c4435892f03be05049a692290f8e2bdc68c84f509e244cc4f29460844702d419e923110d624bc0ef8141269a1f1c57b80fb091634620efc0fb016a1f1c19e83f915ee06d469040fb816a0cf4918886b0bba2bda05ac31901f613c411580b5001a050457b879d27120cf4ab782232b3e3b4430a8d190bf619ca07dc22b016a03ec57b40b5816a08c457b40b595ee08ac0ef87a3016a34ac076822526c22d3430a85a6816b08ac26b8af70f4613644c18499096e16dc05a41df83be0502115caf7045605043f18d27046313cc3c2800e845708ac69c81b515ed08ae18d822b297a349a115c1a315ed06e60dc913c82370504096811b045608beab78ce6845708ac0a0812d023608bc3ce87e30461046e279842f09163bd44358233001e046c62f4233891610bc2798ef50ff25a8a117c8c1045e13cc217848b1dea1fe4435800f09aa23a2117c8c1045e4e24ab78ce7046310ac693422f973e2e146de8bb0845708ac030844106f908ae94d88071266050426a80972b72039427883492c1a1dbc35b82ad025a10a467341fb80c20df20a0c23119da05045db822f1a3e07ec3e38d3683f707ec1158d3d0f3a26240fd822b1a7a1e741188ced1a5223046fb8c76845708cc0a0c22b1a7e13c41188ced03f60c640a08c23029a34dc9c48d3d049607ec1158d3f09e208c467683190282308c0a68d37271234f426b95731a3e1fec91682431c420f94b344141845634fc1188ced04fe02dc69e838f028201aa13fc22b1a7e08c46768909039a499c17a963d1119090e68f81fb271234f426b822b1a7e13c41188ced0e861fec9168b4310ce14a4b34842707e22dbc26c85b6846304b40fd422b83f608c43c3822a846307ec0968ced046208ae1158d3c84630cec1178d1f03f613741188bb70e9e0c2469b835509aa308c12083bf118231da118c33b045e347c0fd82311a6e243c45f8c22846308bc68f80d7046108ae1158233976e08bc2208d1e845707ec0968ced048634dc1158232848707ec0968ced06760c9c3c8824304fe4fe4145822b245a397c3fd81fb1a3e2d0c29483f116de597213fc95319d9090e676873918ed08ce676833b1556347a118c101184508be0fd822b025a33b2115c22b1a7e104418c822e84570cec0fd8319045634f44ad830f0bba2edc694886b2a420d8440f89c300d6090c6118d3707162d2a115c62903f5089e69386991a7106d63cc81b4844b08ac112822703be0c6c117d4bd1a5108ae117822b00c21e64a1c8319260a52f44368c71105e213415193d901b6175c24a8bb0845f13c418d841f297a01ac3ad82c918e108ae3668d2a844f08940ef8d3c844b01841128319260a52f44358d270856177468c422586b206441a4879d2712088c18c8ee7297a346419882e084472ec4ab78bb683eb136424c818b1d2907a669681e90d9a33c20f4c12d0549077e3f18d2b14e600be18d833d06be21ac497946109e248a4899887510da48b43fd95411cbe244471085530d1600bc37b80e901ce020c35f85c90d35062e2579658801b1d34323800d03be0112050c18b01410036006806083bf1e5c0dac4dd129d062e0c59079072e41d20c5c3a1075a41c20c4c3f107da41ca0b5cb85117e31ba006c4990019042e26e848b085e1ac422240cf8f3a0a5a066c4ed0d81029619d831b019a02941b040cd8ade21b43fd922d1c42287c72f808d0bda2eba052c56f04922c7c1208b7706362f0403580a50b3a12c45dd40a5814a02d64368716814b0cec18d922d143e52f4038c6211a3101ae0388ca300d632e418d86e3014a0aa465840a580e2328c0358df5197101ae03586e3120601c465186e3063252f42458cb080d701c465186e3063232ec278806a80e304b4371406ba97a1e2c43a818b1961006603888f507a601c447a80a9056e01ac05a93df0032118c0b580e5014a1adc066810b19750336153885d10b2203443783412b72049c250855518f60b449828cf0816b118c2c6853e814b039407c80cf08d2139427982a50dc61cf4974880910b20a9c15087b504aa07b416980b50c0d01c615b806b036a2de4231939924dd006623182b700d613ec0388189147e0062038c4fb00d6262c06780f88033033415b806b08c60d540ed874726da4a7407c80190226033c03882230ada0a1c917812e80e31d1c1aa9241022600640978747018601c405241db89f60adc1a782d11202062428d40cd88c6076c27d82b7069e24043a3806b06de0daca38877d044a18e4066835d06224db46d941db88c60adc16d84fb00d603e4067898b082e04ba0eac9d70051074e3ec8574835719ec2e486cf0dfd067632382cd008906663c7806c832f135c192837682ff1e743ea417d8d622c6a0b9c4f1157105a638c84e30de6111c11b814505e105861938ac2802f005c373413dac8e224a022c029027a04bc03086d5008a1414aaa830b0a9e1c3416b87bb088d011603086d5008a0584030834109e25424406893902d21b0c169870c82d31dcc30a8674808b018416982d1088e0d9c0228161aaaa0c2a022c0610e1a1b5407583410ed213c4a8486c3101220343fa885912721e0c02682a70ee60df438c816b0c2a01142d685c7045e19cc0ea830d0c22098431f86f882b713ac70a850a8283) (q (ReplayFast.packedGroup 6 0x277c0a084d92bca317c3c88ceb085e33940158291088238442538b9f011a034c1f0406b801a00140528cf10c0e01ac1a980cf016a33bc2558ceb0eba11044908b9f2452508c3208c0c80d700140068607014a33c427b806b0f4e0502035c06b0d8a11fc0068005016a33bc26b80ef11b2035406c80cf064e02946788a3909de44ac40388090ff61fd442c927d1e6a047c0878461173e02440299423097a30343eb804d00ed033e002800d19ca00340028607016a33bc3118807000a003430380a519e213dc3208685181902d60068005016a339426a8607014a33c43c388c118be033c23a848b06ae339a067c00d000a181c052890319e102d60068005014a075c67840a5801a001430380b519de02940d18ce6814b0294ab78140816b02940a08005001a08bc0528005001a181c187811b19c90296002800d014a33bc0068005036a181a052c005001a0d2430380b519d61e8c052898919cd02d6002800d0692181c094862919c9029622884d7001a001430387a30dfa57e406981f518bd00160968005016a201c06782c500d6542405240cf83da07ecaf28141019e0b3403540cf800a07b40fd87412bbe1fe4af2814101b6129c2eb87fd109e033c26b884905ae106a067c31f03920b34195806b04aa09cc0a18343040606bc0e2916103d502d600287fb019e07b406d95df2be60df426a80b4819f033c1698140819f0014162806b1c2a0292002c36f000a01ac1a080eb00c20df406782a51c2a13c40a089d30215033e002806b068201841be84d7069e033c11a86ad2bf2042e16981ec819f001403580eb00c20df40a095e503da042c9b680cf05a2076c9bb841b0b8a182a085c2d10b32171486840cf81fa127c00390ce800b01841be84d700520a6c00281eb068a065c152810b10861ab4afc80ce821700a414d806106fa00140f58197054a1e3c0a095e5019f0b140f640b5ac3609b2052d555054900ae0068ce50bbe33ba006c00d06322bdc05a80cf0f0e00aca5e89891a3100ae05a81d7019d003618c8af7016a033c3c3800d014a00ac3e38b77067609041b0886d0ff6215406d88c1170900ae067833315ee02d418482ff0f0e4f4c344802b00d61354006810b10da1fec4269447011a08040a1833f027e09042669172827f033c05a8af70f0e0ccc9e980a505162faa085c0cf016a2bdc015816700d5033e006810b019e287c49687d10e2d033e08584d7019e00340528af718360cec535824125764f9c2ed886d09de1a6468c410b95ee00340528c25019e3484120833b0c8e0c6406b84d50a720d845dc808d10d621b491487fb10aa034c26c83bf1c9231e469583e109161e82067c00d15ee0c64067833904820d84436862310d648a41878e491a55033e0528af70f82309205ac00d014a02d40f48c27067609040678d410a3e0c3c69140cf95ee02d419d81e90446348c468810b18f501c60478626801b02d457b817102822bdc03880cf0f0e0cec006898906320d6c4359229027e3924693413f95ee1e1c46080a52712072c552806b04660c5c0b58bea819f2bdc26e80b503d2033c69d4071801a089409f9251001a029419d814d00e230845da83c307524cbc2088d2680e32bdc3c88989014a2bdc6fa8c1d17622314038414d95ee003469c8791044d04fe006814d03be2bdc18c82250f2204fc113c989265e34aa112c319016a089457b41df95ee0c6405a81df044b07a46a0833b0d3238ba0efcaf706b212ec16f414d95ee0c6400680a5184234e419c836110da37d4113400d814a0034112814103be308469c8339047208f418d8bb5029a2d220efc1df014a090c61284d704622ddc19d84c684632bdc0528c2509ae05043c8813f0676116c1fe956517d6175c04686730cee19443158912827f029457b8231027e48ea121caf703be1e4419c8239047a08c45dc8b4d07022bdc3c8824b027e01ac121900e849717bc312867284871adc2d785a5028200741ae86830d0234ac8959683101231e43fa832f02aa5444a5c413f8f2213dc09f423195ee1e441fe85d71b9d077e0a080a5016a309c6a08339047208f418d8bbb169e116c0ef8c7a844b02d457b817182e21e8c1128af702e21e8c4c34171816a2bdc4eb8d3a801b029457b8171001a308411c93d9176905c605280b515ee0504118938902e201ac5528bbb0472309a0b8caf70f3a029405a82330472309c0b8898917d636dc60e423395ee1e749c480b5177605c44c48b851b6e2ec2118c0a5016a2bdc6108d3b04721e1c4818bb508ea00ac6fe806b075203ac26a82b5118231d20a6c14d03bf0b1c0aa898d00d502960ef8231014a08cc2b7810115ee077c27b87870d0a3482119caf70462077c48784f70d0a0ea2118c375014908ae3fd89dc83bf0cec05280b50446348c0ef85f71a75077e05a81df1a822bdc3ce8225931207a2111c0b5061e07a20efc0b503d206a62818af6829b34e422d8c74814b02d41ac80a51776073419d8011029a350419981a91a46077c1118c7b13da0234af592550a0d088e19d80b5029a35040d488d11a45077e05a8af72872234463d414d867602d40a6873918f5053619785e4814b2bdc1f980a528462ee2052caf7121e0294a118bb4814b508c0528af681f71e644c140b5816a03ec0ef814d08562eba0a6c319029a56bc035414d829a0c6419e87db1109) (ReplayFast.packedGroup 6 0x86a114c4510a4d058600090ed08a611540b090f68443000423f90ec82c30aec8424001800243a2016d283102500ae01e812e8003439c043802d0056096c0c68161050200b487783e9044208a44928000844300b487790e310f24bf42b9822121ae017c12a428180fe088212dc48d044300b48778087044e439a016c02d1e9a0f2410dd0e921ce076c043402d805a021a0b7c88725060a02016c02d0a2a43e2016c02d21f21cd487c80611b9100b687490e70c8e07cc029802d050a43c444d866525fa43cc2bc825482c302ec7d841438366086c0a186e502c20cdc18d870106b20d7c4d3886c82c30cdc0b0414384360cec0a1816188b6159a0a1c2af0366086c15983d705620cbc13484d706760a5418d87410dda248c41c87dd10d621b4438868f0d16175c41b87fb10520584ab295410286023406c80d5040e0714200816f04b61ef43f285d101321724041822085671bb4a11802f06410ac611e82af858e10f210dc1b300921bca0d9c4d106324c14435886d04362f1ca5e81b31779086e26894bd177a1a6424589031789084e0b6806b1e91084610d82110426083c84f42119ff60844801421ba12e42b410d8ffc84032e9c5ef8bcb0fc62f6a00ac25d065e57ac0e6840f1f760d4400a820082d305a428242ab9e6a0b8a12cc419087e385422f42578cca102a0ffc69d03fd087619194668157087412b825901550aa618786ae854f0b8c2208320854b18c432082e8854702a40e491f085430a842c981cb16b90a866b3823516bd0a6e7ef8fe508aa3eb214bc5410d6a07ac03b4293a2ee45340c9910c8523450c8b7819322010a1e1ca841c850b0e542114281872a0e0a13fc395260509ce1ca848884db0e541c84255872a4cb2125c3952601090e1ca8470800b0f1400242398766001211ac595000908ce1d880048463121c002422f875e0012113c3ad000908961bf800480e701cc00242238772001210fc47d000907ee1d3800483eb0e9400241f3874600120f6c3a1000907ae1cf800483d30e7400241e5873600120efc3990009076e1cb800483af0edc00241cb8b2e00120e4c591000900061d08000837719a42394199aaaa0662016c02d05f106d602b857a8263161c09841af859e01820cfc70900c1062638d8060830306149ca417da87201820bbc4d70b6d05ae2c5892082cf41f40c48fa682b70bd49e941578f9e1aa4abe4141814657ac2f9413f9ace34045e68d6f07ee2f343e38d44824b0494363830109261b743a394090ec904f61d58004824b1c0c0974123864e1d040bb88bc81f7036c1a080eb01f6128415e40fb827a0ad4382855481c31cec0a0409f813e028618395e509d5027e278809f0dbe5794373409f8cfe056a04dc653115207cc454864f0caa465a03dc58309ba1454534850d092e16f4332875f0cc610eca5240138e62016a005c00b00260202024c0a1013e03ec0ab809b040a01ec03084f5030a0ccc02481230ec6038428a844507aa10c42884123830a01843ab84430a2d038605080fb02ae0ccc04f820101c20184096887300f60814301938905b60bfc17b81850ec6170428a837b09c210c4337818129361b6416140e181c205f207dc0a100c213d4096812302ba03ec170412381420184096812305c203842984123836a0182054c4150009028603084f5271202a40b380c3014201fc0918183024a14ac21283ca824b018427a8123030a145c05481670186028403f8125223a1112092d5eb06661d143ab8205024a0a042b48ff90d42166a091c0a1092e0182050c16700c213d49c48185066602840918517027e1d8a050c06109ea02840c285170152059c061911d088a1d5c9688204814300144ad8061025a4e240c2833308ea145494287630be2180c344819f0916230415984430d3e06bc142863d0142036c0c3816b18d2327c3e78bf482d74e240b58186835f059c205416b8b2205ac0d783f518c5067e03085150e5d059e05f802b033e018427a81850a2e059c20384bf0cba02a42ff84450eae486410241af9a0a31b467e860112d5067e03080bf0a2a28ac0b8c2e7000905ae6fc930482cf02fc32e80a92bd6018427a818506661d14201802b099223dc2c184390f7d05360768cfe82830f2402d412380c21e640c2851902cd02a603081850666048c94280bd018205340308799030a00140a085190151048e060812300c21e64301814d017a050600281670151048e0a0806109ea06141998122828317c403083330282030405e8a2b056622941da8004828306143ab81408153145405441679f56102a0a6c0c127b9050622681410cba44720a0c433089904fe45294b682473a7428b411b8b821d5c4c4410b868a274a080c64700da06441a7864706520b4c16286df068203ac08094230a3a0eeca8a816d1cda425c07e945d09f618543be86b7009a215c42d87fb1076388410f808d038a2472080c2d3058a126c12281010dbe03ac0c8834f077654540b681230c75033e162806c810b067c232400187f6021444e80011b1102d6af28718814b132c26b84d513361bca03bc80500ee3ed40f18fe280ef07840f2910e80eb1db420c406b80ea001201dc3d301520012015c3cf03760012006c4ef0075001600680050c0e01ac6738989001a00140528cf100d6339c208800d000a02d46778607014a33c40358ce70916))) (q (ReplayFast.packedGroup 6 0x5d60c691b682a30aac8dc41218382050c2d9916b1ec207a48ba4007800e16c42d985af02420b4400885610abe06040a881430ac61ec41f192031e1e461c2ef87330efe395c713412182a216cc0e081430ac6157c2b085af0b62021c0038061024206ec0c681750bbe14120ddc0610375048600380610b5e050c2b085b1024206ee6e49206824316c42d7855f028605442b18087000e034c03083e30376177c399850504de04820ddc0611b92480a090c0610b6223dc04684d502421fec401886d125a58dc38693050c5a0b2c07d86d4800f0ac40034175855e09c40f48f46800f05440db81c10286157c2d985b10322001c030817503823e2411c81bc82eb14ac29785610abe018411686f50bc6176405a85610abe0184116854525da158c10d864d02ea021c2bf8549026607f440885cb0cf6014a0bad155037602dc0ba421b800204cc0fe8811226e15242bf85cb0cf64612003c1430abe16cc00381c1031b47440f48f88800f054400383ef07e2177c13a8062800f050c2d985b1059603f4096849f000e1d6486141518b5e086c2d780290b66157c2b085b10b1e05441638187031a08b414085c10506134c1128df71acd08961188224850737dc6b442819a1a343c11884d3044b1a441a3418d8b5e0b1c0c385b10b1e08941408d0d19fe0634688428186762342112c2b1005105462b085b30382089402985630286021c2d780290b6214ac29785490322170437d82db016a09a433d81510506205c4838697050233fc3628ca885030cec1fe83f113d908b63c392ec843704b401441bd8436480a0a1c55f0b5e16cc0a181bd075208b4014813d07ce076c140422d8b6615840a185af0b6207041438029045a00a428a8f6d043e08c42e08d668503477428a91ea845b07cc11182870a2a469a0dec55f0b5e050c3b38028831b0d2454441438abe4e6c0de85b3015216c40a1818d0bc219645e188f7011a135c193822d19f2538ca23422d8b62050c2d980a9025a1bba0c6c5b10b6602a40a181bd0abe063414b8bc2831b02a4377812d01521bbc67c824722e204f415e4143837a1d342d980a90abe16bc2d8822d031a184c0a187b10965063611681bd0b6602a42b1855f0ac20a0415c8241015208c415e82470476303c70885c1016e02340f0818d01850af68cd851523150ae614081bd052f23ec47b4281837a16cc05485630ac2178432c8001046257943b585c122e6497c8b6424183662e82116c1bd0b6602a409695e505a2159a0dec5b3015208b40de80610de506f609681bc845b157c9cd41bd8b6602a42b1855f037a018403186f304fa59249be833b011a138c2658749246106f62d980a90ac6157c2b085b10ece08b4120806319f201249768231174214540de86b484831d9c120804925da06cc28a81bd052d090618c94bd0b82351a116c55f0ece16cc05485630ac216c432c8281048e09040d98e5711ee012405e8c2f039a06dc116428180c633e402492ed04622e8428a86b5050203047c941bd8a2a03040de4293872616047ac81e922810a4614881db05250ade0758ca685672a5c0178d4882b71e1c27b81c906c621bc3e487130e2a1adc344815b0ef906263588188856315842e042afa0ee09c48ea42a381520724151851523f90aae0f4822f23a50a36035810e82771e1c09d4287850e076c0f98f74850f3e0c11791b080a7014c8ea8f8b03d246ea142cb611a8e3b9c5e74281845e088c8e1424b8c1e179c90a42298aae15748db4221810e578401c8f6a80a7014c8d781f31ee5014e1178052803f018c00f8ba70bc21b241d4421b8a2a47ca105c3532a5d06f600c916d22fa08bc7b141039f9a4c12070c5232bca16ea051c7190c82197a038c061036a1d6407580710e7a1b4c094830f0dc901c60758061036a1d6405186e9284613a422085e100e21b92051c0eb0eb2039405180db0dce040c069812f01c208fc168845e81c3049436f864706de0b443db8f6708be0384aa740a381d601840da8759094e175c2ef85e10dca13a405181bd2bd6378a0dac0eb0da90666169819882c308dc0b0419f838e08ec391417585ea50020b7c24502c1050e30981430ddd05860a2800082130aac19041078d76116422b8453217903fea9992e281730c1c2758691061502d68de91d703d23e32029cf8103b63e2a027c0b9033d010e1dd80b50a1d006600c8223027a3d7200ccf61047245aa000c00121da05bc7a6824b00a61c040b78f4d000243b40848107209e4214874801921ee1c1c38290dd21de43e487a888f11ea0dbc146943721ae24fc1708295032243aa00cc16f00020f4400c90e900a6088400090ed02de3d34083908511ea435c2c0826d111e50dc15d8109209e1c0487c836f05be021c0c885b902ea08349cb90f31bae06d47d88043201100660b78f4d0002013c02890850032435a029c16f1e9a014c8428001020e43b2029c16f1e9a00048768109209e014c0b78f4d21d2439c11490ef000243b4228845321ee1614393820b21ea3c5c43f890702c21bec33c942704d203fa029d0e9045243bc47a90d70b0205bc7a68053000243b4873821b0471096e44f82868497088c04342298b1e05bc000803a8437092c136416fa1d205bc2be858121ee4e6486b416fa1d2030487380871f620fa4019821b02de08a2125c88b117209ca114c2290496) (q (ReplayFast.packedGroup 6 0x4c2c03085cf0b8e02f4022827d0e662daa052c15103220064014823f227a467c30d840c80e70d9c1b78019013e028416882c504b254942af8563009a38447cd91312336023447b807281430dbc00c806c813f0184386844700c20b2c16886d501f61412034c06108ca138c16881d2809b018422380190052177c2f0843d2c921192022c01900c2563200ec06521f900660979555009a0b4c02687a5003a053c04f8673008a01ac0508501014a00640ce82cd104a0a640a1804d212213ac373816d01ba094cafd40198142140403080190e320ba4287834909e2274a00cc04d0f4a007433a85ab014a058c04f814f00d6140405b823700d2102c05f8018816f01343d2801d0cea16ac052816301c20284171857509e2042a050c0e5008a0134217848f08d5027e02680a5013e03ac166845e813f013416980a5087e0d24278809f00c202dc223409f814a01840798446808b00740528061008a027c05083450172111c22f80ed04ee03ce16289d308f102e600e804501da027c050834500c202e418586d3058a03ca05cc04d0f4a00740a7806b008a087c39f40a1809a1e9400e814f008a087c28080a508ee0ba407680a0813f01343d2801d029e011410f8501014a03ac04f847705d20286035873e813f01343d2801d0cea14040528295225e03f4075814f008a087c10880a7013e10fc095880910b225cc1698478813f05b439d909a808b01343d28675029e14040528483077a027c3ac80fd225e1cac10980bf042100760268501014a191c30a801d013e01143ac82d30142050c1a280f3017215443dd872a817313b405c89d30dcd02e60b680b881e713ac13b89d281734cecaca40a188be10fc32280f30905027e166804c803b0134166804d05a6007405286150142512404f40a1809a007414c86650f4a59b43238045064e135c00e85d70141007630a804d0f4a029433b85ab0b4202e4090832b11be0c1417f85d3086e11b400e87310d0d04860529051013d02e602687a50cee16ac0ff409f8c8e011428080a5016e027c17184e90f7615d204fc0b90a1e1b9c1b9809e817305840a28120816f117c21f81bb08f10296498804c81431a243aa8921125648a41b295df013f13aca8486e6809b02e405280a10da60c1c0ac8807225618c442b87f3025e191c02280b705d2027c0468e21100624b492e891109d60b4421f80eb02ea013405386b70e0a2a9c146409f814a191c0508045025e1b4c1838159100e44ac31880b7013e0ba205bc34d09ce18d405b9297054d027e05280a10da60c1c0ac880710ae04bc3238045013e44ac31882d1087e03ac0ba804d014e0c3c35b82a704c219444d64159825e191c02287fb245a388492e8e5f011a13ac2eb815929e23eec206956706422d0ca7f836f22b50566ab382a6814b02840978647008a027c1348329014a1c3c36f950901d6201c4069361245a24e44888e5f03563b0208cc61f0c3a1a52052c26909e20d2432380451c2a55bc395830f0dca110427480a5019324cc4038214814b135c19387410ff648b4aa08e211222397c06a808d07ca1a2c2eb8867040e10b40e287cb1055028609782c50141028e18782a48143018405085050e1a04bc05280a30bae023c01e8043068a5764313865e8143029405185d7011e397c49092290142032413386270aa1032605185d7135d028605c80a0814b028c2eb812f0172029408c8061007a010c1a280c90f7104663ba80610a0a0c7401e8043038e1bcc185809709aa036c08f856b03dd028e030812f007a010c1a280a502b2028c06482cb02d1032603081e92bca032424d40a382b2018405c87ef02b20c7c097803d00c20c3c06d827d011a04643fc8803245224b413380a324ba1a320acc06101720294275850b0f7255bc187855081c30184282844702c21dd2052c0a50173555409740a5825e0b14070806101720294050830a814b0184ab980a50436141428589112ade24843d78550817301840708689017255cc03080a504361414285956f0aa210d41108615035a5664a3080a712664fe42d4815906de07ea110c36f0ce6175c72f87af1241086e7ce87f9245224bc10ace8913825182070caf700c2038403140f987b23ad410a90b109f2156c3e180f8842b1d6431941fd839a0bbc3f0838c80d301a420541fba66e57f433b41e98de6579437741e7844607ac09e8f68837b574c2b2867682530d2409441bb89e219fa0c6c33b0782049a0bac3411c35054637483bb1c2a0ba20a1c4770dd2143c3dd82e882430ba410a86e880333d5439d80191ec502d6338809b00510216224802880e70784042405387e201460f38240806b017c6e14007824206dc0e081430ac6157c2b085b30b620644043822100e6001c0298175102a204446b92fd031a3dac8a091a520e601448758295052611449eb80b50cf61b1401a4073828607042d98011802246cc7b581fb23490046008823903d24732008cf7703be3e12003c563028607041108087024206dc2af85b30b6215240c88175102a206495a8011093e11440038175102a204497e8f6b234a01cc14940118ac6050c04381910242070411085b30abe05d440a881111ae00440db818d1d763dac8a091a50d7a234c0a8902b09ea100c1b4418d8ac6050c04381910242070411085b30abe05d440a8819256a1524003c0070711) (ReplayFast.packedGroup 6 0x58e0b191b482d3008485a416383be473a0b0c15103ea08cc8d2415b885e050a0acc245012e2cd20a8c1512366469c0f691c082a305448e681e523e105460ed822723b500060ad8000827704ec000414f854600020a4d2870001051e15e8000828b25440004143a246000207fc0ff0001050639680008237046c000413f827e0002098c6ab000101ee03d8000825f17f4000412d83160002095c17f0001048e4c1800082431dc4000410b92f20002084c183000104060d1800081f30fcc00040f796de0002079c69900010386306800081bb0ab400040d195320002067c263000102ee4c48000817328ac00040b585fa0002059c903000102c69178000815f597400040ab9e5a0002052cf050001028e27980008143125c000409f8922000204ec4f50001026e26c800081171e7400040898f220002042c4f7000101d63c3800080e71ea400040718f1a0002036c517000101a6289800080c31434000404d825a0002022c00109b64ab405d891e8087122c000402b89320002014c0392229006693d8812802f1d44000c12f014204bc1628045005603840008043005600640148807101a48b449c875d07ae518c1904001805601140708019005201c40008043002e0184026808f1c22129c04680d307c20d9c1b7827b21a9013600b80190052175c2ef810a8003011401582d101ca0374079804300020064014806105a60b14752836f02a2029411f85e90ef501161b78045058a03f427d936d05a20d3c000877d08ce00ec1e59376808b000400c8029058a0dbc03890b121a2196c0c74043878e04bc169801900c2010c3d582c5005653fc000802901c201c40a880f3047e182c07c80bf1231010e00b84fd008618f40a04043869e0dbca6a402b802e0cbc00c806100560274057808a805704bc168801728460064030812f05a61eac014803d00e20d340e68001005602ccaa9958b1e9642c486881a504b100ae00b812f069a00f420781cd065e0e342b89217128a07dc46340178002006401480430bae0184399809b0c2a005c01586a700e21f9c2f080448087000400c802900c2010c02687ab00d2183c8cd92150cb6480a034c043009a005c2cf808d0056384405c404d81ee04ba022d3610615010e00b80010032018432186a70c1e02d200bc0190052018400b80430e3217847088441011a167c1eb4043825e010c00b8001003200a40308045009a01a4386404d802e006401488bd124220dc0228e1d028e052409985e1064604bc00083450246510430b861901560134034c36f28bd013609780430eda0b1436f4045802e0114026801900521b5c0cf404d825e010c04f4045803201843998029002e08ec3078e4d2335010e0978017003200a403080430e321784030871905a626bc28740438332005c00c8029008622f426b892112560c94914836501460422021c2cd01c1005e38e83450e5201842718001003200a419384d706ee0b8c00b87330c1e13447088753124224a491487cd1c921abc092809b09362bdc267871d003200a430a826b00d1005e1ec8017100e3924154401780c20de42714001802e06dc000812f05a6000409780190e6e01b2000c12f06de005c2c3801926ce04c409780010656080c0e680cf225d000600c80170b0e16fc2a49367000e04c403080430002466c8b9873300720f8c13f918704b621f2021c0170b0e04bc00c813126ce146c01480610ef2010c16280cb008a1ccc03890d4808b018413e808d008a38440da90d4808b0064014804d0cb20f6a021c06105ba00f402140078b8a001c2de4017825e03dc00b8073018223dc05f80890032109200bc073038201d403980171e02006403085c5008a01e41e480d101fa4a74042800105be0484058408580ea01cc00b80d101fa114400c85c500f24a741e480451e0200a403080850ef20404090c7ab069e13ecaf8952e8203006401481010cb212e40264101a2c647ac89881930b02017c78c93a104d903460398017008a01d478080d12ca2006403087330202427484781930fa5040600c8071005103460398017003217141e4804500ea3c040148061000202c43d580d10e6601c485540d185be0d3c00c84ad2a5e158488b40b1a2e644f48cd91870d9645ea03ac073002e3c0400c80b1038217141e4812f003200a4030803d058a010c3bc800100ea0404068846f0de20942080c0ed08fe429a068c0190052120c357816f0aa102c603981c10032005c068876100c21eac03985c5058a01f41e495ef01623c5422540b189f61bc407a846901624472068c121025d005e00b8089838201ca00bc73700e63c0404480010e4e04bc398873b059a0b4c00b844b01a206e2044c12f0e0201cc7808019005201843bc87370112175c326804d048a138c38e8101007a01c43f34089825e1cdc393806101120b3409285210eb203f451390d481130064014877901120914171871d007a01c4095408980c2111c23b843f011221a2039c073025d04ae044936081bb0064014806101b9048600c80ce80e701cc07bc36f01ed042eadc88e5064103ce00c8029090a03cc23b40f780320b4c03640f3832e10fa070c019005201840da80dd86161a4c38c40b980c203da05bc289053e074415f85d7011e5372039c01906de0d9c0398191032a158c9859525016e033c05240b7803206442b185bf0a6e)))) (q (q (ReplayFast.packedGroup 6 0x46c40f691c6800b00142cf8005017a01849ab40058056010c050804d1cb601ac005804b041202fc060806500120094020803f0a4e04cc002801d006a396c015804d014201ac02580c1001600140ed802100860824032803f05c2230405f8f9f1f8e00940208527026600743238fc300a6064c107852d01c50086050802b009a396c035800b0096010c10480bf01820194012803f0082149c0998005003a076c004802121463ffc01a90990b02064c80d4021814200ac0268e5b00d6002c0258043041202fc0608065004a00fc02085270266001400e8009006a396c015804d014201ac025800b0182010c0328009004a00fc0208527000a082405f8133003a00840ed82e11182408c029820500a1008605081db0266191c0418021030603bc82e80358a024efa010c08300ba076c06380210d5212f444d820d110e10249df872107da03b401a9145228e157c392401d83b607b433a82df031642dc0b18fd9205a0a5406381350d52450c106801c800b010c02580650082149c099803f004a028406080bf0412002c002818b00ae089c2ae90351fc242fc1f4808300aa031c179838880af04cc0b191a9216640a47e98055018e449c04186da800b010c02580650082149c099803f004a028472d806b018202fc104806f0016013401584750b1e020402b807722d242cc00290291fa641c402a88910106031c91686a5097a1f7c40887e905c20264333826907da0fac08b814b015a1d5411e806280ef02840158e5b00d6012c060804300ca0104026808100ae149c04b876b04d20b8202bc1d900ee157c02b409780560134021800b0142012c10480c100d6396c170808100ca149400483e707d2038c6ea80530abe161c9758056810300ac29e40659cb60134015853d0096028404080651cb601ac02180c1017e0824005802b012e03ac08788a50b8504d6041844e821f043c8f381db02c6450c85b8fd902f240b2087c22703da46c2075c5f91325025e0508e5b00d600ac02b80970a5e1acc0de4097814200ac72d806b00ae012c04080650086002c04b855f01d6058c0ed822722ed03ae021804b014200ac72d806b00160204032809728b2149c02b855f017e013423a810f01d62d5c59a8df516a1043e0d0829081d701bc04d84d52696447422680d321a5025e06080bf0412013433b900b0a4e025c02880e303c6101412040e39fb6076c7f1405183c2014412083e90122451485c91ab01de40ba04bc097031e01461f68050812f3f1c0ed8fc880af015c9a480e280af19d429986728097002c72d80a1050d002e72d800b008f02840b8400b8142010c72d80c1017e0824005804d00960204a0880250082149c0998057008e1504114824102ce036c0a988111fde025c075903300ba4002075c09102d20fc40488021218d015e015804d021e02840218209017e0304025941101020094020852701d6015c2af81f881d704cc8bf90c520723f9c8da907b010607842ae82e1004209a40ee40578142012c04080431cb6030405f8209021e013401581911182014c81c91cf00b206548bf4053805602842af87250b86380ca8c82ff0269012e0358e5b0056010c05080650096030405f804d0cee19cc2c185c30ac623dc293854104822b8c0298fd520564504018819300ad014e07580531fbe3e8491a8fc481d7474481d923522a5012e032804b0142010c03580c1017e0824087819922fe42948128fcb22d644dc8ba8665010600cc2c0863701d5066608780a10086082405f80c100d6012c0328257032b431481c8fe7236a473c8a885810106083c01980ea83230134170410f9cb6028407b80a983ca4762035ce5b009a00ac02180a10152043c0358191046a072459e4191814200ac0548e5b0b8a47f2035c5c5029a343459d806b03963e1c10490c4821f17148fe86cd054102a601580a10b8a396c0218195021e02a40c88235049246520c8c043032a043c1d4814f89aa0c6498294bd04ea21b46b4922d2a0d02a60a780a916ba37d45b6414f863252f45a8410f805602842e2804d08ea043c59e8b35029e2cea087c04d005602842e28e5b008601ac08780a9046a33cc0768f9704124342087c0a100d600ac0268195008611d467f814d1a1a043c39f81cb0fe234440c892292846190460941958056396c026853c832300ac05085c51cb6010c23a824b00d6171402682e11182183c1258191003e0cec304866d050a178477383a88323171490a418fa2f2076c8b840978266035404b80910a9a20640a9418b831607b41139070831741e40ed9074830741940ed906682f3020c077414384ce345206fc0df0285058618c959e827b0c6443a413585c2181416f40ffa31605848f940f1809a018c00f84a6815f19a40bf40ab944e02aa009c0130021016e39b8731015d004e09e80f10026016c39b80ae81d7039c09a854d104603ac0bc40ef80b2083c22780ad01de1fac444803481e304f407f801080af083c04180570c8e03c404381e10a5a38248db8665237103c61078f01037e01040ec9377049a42d4078883e82ff027404d806c82df42ec0ed90ca82db22940034163a2d645bc0f6916882a3018c5d4844119f104f609e815081ff02fc07f40118022079c00881631eda076c7bc4163802207cc11791a682c3196c32c920a827b04f40eb8160827b058c0f5813d2351) (q (ReplayFast.packedGroup 6 0x10cc54a827900b900ce18c94bf10e21f3443687fb003252f40188353016a00540068085067635b46a385f713da234442a8bcf011a323c069832f058e508caf5825d07c253745b08c3902be14ec30a826a80630054006833b0632006400980fd0136028407094bd297e21ac91480311a8e333c2fb89ed11a205d45e7808d191e029c12f83df094a030a018c319297e21b400c94bd067601341fc873915562ef44d38c7c801b0034009402d81a2004a00ac02d00320ea419d88d1030e08ac42a80d3260a21ac9149527002a04c40ea8d6a802b006419d83a911a2061c016822b1e6a4c14436886b2452549c0188529011a2154069804907c2055402682df005a006419d83a911a2061c1158f35260a21b443592292a4e00c4294808d10aa034c02483e102be57ac22e922d09aa004c1638015006635ac6b38b5d1ad2053c61a80a1010a0d4ca9794f9047a4cfa019c049009a00cc01bc7ad017500ce009809f04ba0cbc0268353152a53740e7897f01ea0592018cbcb17be03cc0c48bdc805b004c016809f129500b60188769009a004c0198201009200b2019c01906ea0ea2018c0310056252a018c319297a00641d4833b06322344ad781870592332a016c7ad017100a6127845d003610cc74a40218692048200cc0192736004c05083cd000a03043ab89ce8033011400980a1004200ea00bc4ef01da0632004c01300a20384105400380d60044014801700d600f4004804d006e004c002807f00f201f405f8003145a4efc043820d009600cc0188019237640fc2ae8059010600b200cc0310266004c01c90252056078400c82690e6e0b8201cc01300b2020c05687e90fd64a0c25e888900da0314121845108aa34ba019c03d0026001403f80bf0006012c03e8017006e01e45168087018200a40358fd51f4200e402c8feb00da21e497e8255048615f414d82c11fd9000e06080bf002600a40198fcb1faa3e847e280590b02083c12a88871112223c94187eb286e02b44508003032601b40324033817e004c01e807f000a00a4023902b203e00cc2c0805f04aa221c941806d207e012e147840a808f004c02c804b04aa090c2bc858100c211448aa871f0cd2011c9ed404b8106004c443888925061fac0568637051e013c107916b00964612027c0132282455c025c03300d900260098f8522fa02fc06090371fca0164041804b0012453a025c0131f0a46cc0608fe5006602fc81b808300b201f403c807f006e28b49df8087041a1574016c0ad005a1fa201ec01300d60f2a004c581001100de0098115022612946cf401780de005a014c029002f005c0094029800a396c01483cb002500a68e6801300fe00148d28737009641dc01b914b005201ec03b808710fe158c10b828b120e09a48ea8105217a00f48eb8e3b057601cc16f403d8cf61c14a134037a39a004c8d2804b20ee00dc03e807900fe00148ba8edf27324efc0658587145a146c01e8d87010e041c8e881e3009d012e00980050e6e46948e6807900fe3b8476f93fb2432021c099855d00f64ea49cc93bf0196161c8e991d7007a361c2bb804b27ea474413491d50b9219ec382869480f745d48a58193005301ec0438013234a45d401481e101823f7a03dc0130796085c90c8a2280ef45d40098193010e085c90c828b20ee475401b806d8ab2204a009c01300d7396c0024065810e4b447f5404f8aba006402782690e020b82030c5810afa4562004c255041e503a002c0b9002600ac0b88009017e00140b64035817200d202dcc6d0252061a00ec0ed00b50016009801d28760014004c00900250176127829c80b74bdc0f88d1480af03b415b404b83820b82021c0010086004c19d800b04d2152c47e808d0942040c05380c300fe0b82005c0010056042c092800b0676252c39c8d5c801733f40808cfa80030004015804b001633cc67e80db09de03b41a4961f028a33ea025c08500e2048a005cdf7005635243ad81451a8d0006025800b0462016c19d800100ae58e4278886f0fea036c081854b0222029caf140018096002c118805b067637dc22d80fb1a8e32f40248aa504820ea4123800080b733cc1ab95d909de03b426b956f068a043467d8cfd181e1adc09d400b8096002c679956f2bca33f467d800d814202ca005c00b0752012c18a833b297a582c54b886b08b623f42a592291a8e128409380490142039c12080b3048e024c0ab80568017012c028800b011600346a382b319e5002e028804b00b633f40058cf280b7014418a833b00ae13c42a180cd2b3e1e2c65e86150d6e579404d80a10ce619d46a3812d294e008e2f585a30045015eaec8d48809733e46fb8d44801b11fc6fb8cfb19fa1a440064011879a0042023c52f2b61001605780050cd2070402340078092506c0c280070cd24a1417d85830096029402b82e10b7201ec009400780ae160c00380a100ae0124a0d858300b60f34003405b814a0704960818105c1015e015805a80ab007c031832709ae397c3bb892b06ca1422029d229125e3924a308d0480a3022404280d0809f09cc45b88128033157400c8a168097013c0a440418d62034c058403f80560422010d39b0b3e1b4405e80aa8013002472d8020806b05bc86040258146027c03640099cb600240ed822723cd008607b80a923f9007672d817080170d24aec400981ee) (ReplayFast.packedGroup 6 0x4c0008051003232844688d5c800b0014003800900260004028800d179e263c0178bd0800b001c18c80130142000402880a3085e52fc435886d1dea03cc5f24003800e006400980a1000201444f48003014610bc982886b10da3bd43fd80f31aba215406980b10d4600040d68004801b1b340034003800e0c64a5e826900160004009800700320cec0288d711a920ff44f683ed0005002e00383190032002419d874309e2003cab78e1502c21bdc081813d10d61ae407480e7026e00bc6a38ccf13da1f6c04a80911872153410c870a8013001c18c80090676004c00080cf00a2006498294bd10d621b45658d6f1a8a48a43fd922d09e2058437b8ed12b7215dc5e680e901ce01244dd8d6c8013004c0508007067600040678051014604ac217831906be21ac4368ef501e63612003c0130002014400c804d000e00240058cfd1a0a135407684ef08fe0ad463681af00c6268c4f48011100e4ba40068cac80232d0c001400d865e004c0008051009a392480383350c02029c0e687e1081e4a5c46e81a68017002400380130002014400c804d06923854ab78ca719e6002c031804901162e8c79a87f9125e014c76086150d6e19cc33a85f50045002e003804d00320024ab78cf31c2a329c00084412bca2e8c631800b03fa3042005c04d00320024ab7800719e611045d18e152bca318c1938a4906921d0c009800100a2002c3fc8803245224bc029892d2b723a24760861d0c3e086448880e70d72100434784c480170f7c0098e21011a093c06480130142026c9fc817702ba04e2004c0070026000406780510032013467c8a591a2a340426a834901da57e4133801d26c231a4403880d00920cbc916893900c6499c4888e5f1d8230542a9867b0231001e0098001019e01440268007002e3452003c04d0002004c04f812b00c6014400c95e5002e268c636842f07be037c2528010800b004c04f800d081500060008019009a004c00283a9000e34440048ba708823cd403187f9030a01d407c9229004a304c3208cfe801300040268005000e34440048d0d00320ea400980492846018c60980272bca0d140a68cff030e447c23f809b01420cbc40389a727f22d0c0bb835302be430c21880b6800f006400283a909aa00040268349002e33fcab795212bf2343465482c9030d001604e800100320134003803f00c60c9c004800501e2007c02a89a301aa036472f8e110c3605aa004c04d024a02d4038805701fa00d2002c3df0002013404e8007007e018c01580190026001403480090bbe195c70880d301b60234014805a801300640268cfd1482002c6308101032e0cbc6798c0f09fe099a003c09d009a001c0248021013a00b40038001009a01240319423004e00c404695eb0026093c3a38019002a57941ef809d00d2396c0198e5f094e248406992290012318c22e83e10036057c219825f099204bc07e83dd03350026af580490032013423f87b322563924320845d07c215c419a8bfb02be05540fb800901fd00ce72d8069009a01240318031011a0064af285d70bbe08146308c0f19e60574320801b100e10cc0bb4031864e135c00c804d023e38443fc85df2452303c3208cf2804f004c04f817f11c2003605f8010800f001c0068007002a000400c804d0026018c30780f1003e034c72f8e11124202349148027088202840188ba308fe06c2018c0a102b5009e00c804d00260904050802702b633ca013c019009a11fc8958641028e329460781c302b1001e04e804d000e00863d6802c800f00540008019009a001c0108e152ade329c6798ba30bc6035c79a8c110ff21ffc1a89229125e20ccb1e88e7038a05ec10e8245166d00860008019009a33f46828bad0a121354076847f0bc61fe43ff82b5245220cc636912b223e32b4176821d048a0b1c5a040078032013400b8bad19fa004c04f8019009a035c60c8265000e0f2a00bc021002500560008019009a33e400a815117524bdc06b87f9182a48a407c81431a2a1ebc09f4015803201340008cf9002601240318327220a177c32b81291242023c70880d301b63454914808d18d2508c1f08c1502be190400b8d008003004c000809f002a026c05d80671081005e04d88410e960d7200ac0170002013401b800106760064009809f002a01340138043023a0064643811b2b6d009e0248319297e21b43fd833b085617dc468885500822e4200bc001002a0cec0858125004e092400b82d5006600c421588d1194100ce00a8001021604940138249002e0b54009809f0676006439c8aab1296321a013c0010632580c43680f3000204940858015004e00c6009809f0032252c6ae40278632580c43687fb06760494085842b11a2215465080d30261005e00c81a916e210ac5ab4001802a00c400b80051cb600c400a8319003201343d68049297a52fc09f886d0ff600cc79a82470002352463e81732b6e1ac427886f702c232f4163853526821854013864f0e0a4622019c01917a210ac0d94017863252f401c8017006500e618c8019297a013421595af000232f41648c7c80670cec00c8d49155635c200bc33b003201240be80171a9217dc5e840178676006400b8bc712d62e42018c085005a396c0348031002a0cec18c8019002652f4a5f886d0ff600cc1fc873915560ff47108177177a31f42eb808d0986))) (q (ReplayFast.packedGroup 2 0x48a419d874309e21e2cadc81370d6e039406e802f001a000c002800700320cec7688d468007001c00c833b0006003400784f100221bdc09e86b701ca037400588d11a8d00463a1800700120cec18d871710d604dc017400f801a001c00480130002014418c94bf10da003c26b84c101e63242007c0070676) (q (ReplayFast.packedGroup 1 0x5040018005000e0c6400c833b00260004028800d297e21b4004800b1da23572005d22d002600040288019118603cc6a44009800e0c6400494bf10d6) (ReplayFast.packedGroup 0 0x80130142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41114 : (runProg 6 (evenMask 217) (s41114,get4 s41114 0) p41114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h99 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7060 u104 104),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),Z4454,(R Z7810 u104 104),(R Z1142 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5526,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2777,(R Z6168 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z191 u76 76),Z3639,Z7285,(R Z191 u76 76)⟩,⟨Z1342,Z4575,Z1342,Z1342⟩,⟨Z2259,Z5621,Z2259,Z2259⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3830,(R Z7525 u98 98),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),Z4715,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2440,Z5740,Z2440,Z2440⟩,⟨Z3052,(R Z6606 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z971,Z4328,(R (R Z7662 u88 88) u104 104),Z971⟩,⟨(R Z1733 u42 42),Z5430,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),Z5870,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3263,(R Z6853 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7106 u64 64),(R u65 Z32 65)⟩,⟨Z1172,Z4493,Z1172,Z1172⟩,⟨(R (R Z2054 u8 8) u39 39),Z5547,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2809,Z6218,Z2809,Z2809⟩⟩,⟨⟨(R u72 Z286 72),Z3696,(R Z7331 u64 64),(R u72 Z286 72)⟩,⟨(R Z1381 u28 28),Z4602,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),Z5652,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R Z6470 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3873,(R (R Z7545 u64 64) u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),Z5318,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),Z5759,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3084,Z6656,Z3084,Z3084⟩⟩,⟨⟨Z1002,Z4358,(R (R Z7686 u64 64) u88 88),Z1002⟩,⟨Z1824,Z5455,Z1824,Z1824⟩,⟨Z2659,(R Z6000 u104 104),Z2659,Z2659⟩,⟨Z3306,(R Z6893 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R (R Z7151 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1210,Z4517,Z1210,Z1210⟩,⟨(R u106 Z2175 106),Z5579,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2832 103),Z6350,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3738,(R (R Z7369 u64 64) u99 99),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1406,Z4675,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z5676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3005,(R Z6542 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4254,(R (R Z7589 u98 98) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5372,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2517 113),Z5788,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6721 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u92 Z1035 92),Z4383,(R Z7748 u98 98),(R u92 Z1035 92)⟩,⟨Z1840,Z5477,Z1840,Z1840⟩,⟨Z2677,Z6038,Z2677,Z2677⟩,⟨Z3326,Z6957,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7224,(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z4547,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z5599,Z2214,Z2214⟩,⟨(R Z2865 u64 64),Z6388,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z3793,Z7495,(R u106 Z505 106)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z4695,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5706,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3033,(R (R Z6572 u99 99) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z930,Z4295,Z7625,Z930⟩,⟨(R (R Z1630 u16 16) u64 64),Z5406,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z5854,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3206,(R (R Z6821 u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1107,Z4422,(R Z7782 u99 99),Z1107⟩,⟨(R u109 Z1917 109),Z5506,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6084,Z2749,Z2749⟩,⟨Z3373,(R Z7003 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R Z7083 u88 88),(R u65 Z19 65)⟩,⟨Z1146,Z4462,(R (R Z7817 u64 64) u104 104),Z1146⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5530,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2781,Z6182,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z7311 u99 99),(R u65 Z232 65)⟩,⟨(R u92 Z1347 92),Z4580,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2263 u42 42),Z5638,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z3848,(R (R Z7531 u99 99) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1495 93),Z4722,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5744,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3066,(R Z6616 u104 104),Z3066,Z3066⟩⟩,⟨⟨Z984,Z4334,(R Z7667 u88 88),Z984⟩,⟨(R Z1737 u42 42),Z5437,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2612 113),Z5958,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3294,(R Z6858 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R (R Z7128 u98 98) u99 99),(R u1 Z37 1)⟩,⟨Z1192,Z4500,Z1192,Z1192⟩,⟨(R u45 Z2095 45),Z5554,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2817,Z6242,Z2817,Z2817⟩⟩,⟨⟨(R u15 Z314 15),Z3703,(R Z7337 u88 88),(R u15 Z314 15)⟩,⟨(R Z1385 u28 28),Z4607,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2304 45),Z5659,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u106 Z2986 106),(R Z6478 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3877,Z7552,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1527 93),Z5328,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z5776,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u92 Z3088 92),(R Z6672 u64 64),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R Z1011 u28 28),Z4364,(R (R Z7735 u98 98) u99 99),(R Z1011 u28 28)⟩,⟨Z1828,Z5461,Z1828,Z1828⟩,⟨Z2664,Z6008,Z2664,Z2664⟩,⟨Z3310,Z6910,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3561,(R Z7176 u88 88),(R Z87 u98 98)⟩,⟨Z1219,Z4529,Z1219,Z1219⟩,⟨(R u106 Z2185 106),Z5583,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2841,(R Z6362 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R Z7375 u104 104),(R u1 Z415 1)⟩,⟨(R u92 Z1443 92),Z4680,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2328 109),Z5693,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3012,(R Z6550 u98 98),Z3012,Z3012⟩⟩,⟨⟨Z896,Z4266,(R (R Z7596 u64 64) u98 98),Z896⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5378,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,Z5806,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6766,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),Z4388,(R Z7761 u98 98),(R u29 Z1057 29)⟩,⟨Z1864,Z5494,Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3333,(R (R Z6973 u88 88) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z7232 u88 88),(R u65 Z126 65)⟩,⟨Z1307,Z4552,Z1307,Z1307⟩,⟨(R Z2236 u99 99),Z5605,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2871,(R Z6398 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3800,(R (R Z7503 u88 88) u99 99),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1472 29),Z4699,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z5712,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R Z6580 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z934,Z4302,(R (R (R Z7643 u88 88) u98 98) u99 99),Z934⟩,⟨(R u92 Z1639 92),Z5411,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2557 113),Z5858,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3211,(R (R Z6839 u98 98) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z1116,Z4432,(R Z7789 u99 99),Z1116⟩,⟨Z1937,Z5510,Z1937,Z1937⟩,⟨Z2757,Z6114,Z2757,Z2757⟩,⟨Z3384,(R Z7011 u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7088,(R u65 Z24 65)⟩,⟨Z1155,Z4467,Z7833,Z1155⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5536,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2785,(R Z6194 u98 98),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z256 14),Z3653,Z7316,(R u14 Z256 14)⟩,⟨Z1353,Z4586,Z1353,Z1353⟩,⟨Z2273,Z5642,Z2273,Z2273⟩,⟨Z2959,(R (R Z6454 u88 88) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3856,(R Z7537 u99 99),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),Z4727,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),Z5749,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3076 u28 28),(R (R Z6628 u64 64) u104 104),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z989,Z4346,(R Z7674 u88 88),Z989⟩,⟨Z1789,Z5442,Z1789,Z1789⟩,⟨Z2645,Z5980,Z2645,Z2645⟩,⟨Z3298,Z6863,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,(R (R Z7136 u64 64) u98 98),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z4508,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5558,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2821 103),(R Z6256 u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3719,(R (R Z7342 u64 64) u88 88),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u92 Z1391 92),Z4611,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2315 109),Z5666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2991 106),(R Z6488 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z830,Z3881,(R Z7560 u64 64),Z830⟩,⟨(R u93 Z1533 93),Z5347,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z5780,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u92 Z3093 92),(R Z6688 u64 64),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z1018,Z4369,(R (R (R Z7740 u64 64) u98 98) u99 99),Z1018⟩,⟨Z1832,Z5467,Z1832,Z1832⟩,⟨Z2669,Z6016,Z2669,Z2669⟩,⟨Z3316,(R Z6947 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3568,(R Z7205 u98 98),(R u1 Z91 1)⟩,⟨(R Z1226 u8 8),Z4535,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2189,Z5587,Z2189,Z2189⟩,⟨Z2847,(R Z6370 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z455,Z3762,(R Z7387 u64 64),Z455⟩,⟨(R u92 Z1450 92),Z4684,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5697,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3018,(R Z6558 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z907,Z4275,(R Z7606 u104 104),Z907⟩,⟨(R u93 Z1590 93),Z5384,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5810,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z6798 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4402,(R (R Z7771 u99 99) u104 104),(R u93 Z1077 93)⟩,⟨(R (R Z1868 u98 98) u99 99),Z5498,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2719 113),(R Z6064 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3339,(R (R Z6981 u64 64) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3617,(R (R Z7248 u98 98) u99 99),(R u12 Z149 12)⟩,⟨Z1327,Z4556,Z1327,Z1327⟩,⟨(R Z2240 u99 99),Z5611,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6410 u98 98),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3817,(R Z7507 u88 88),(R u15 Z524 15)⟩,⟨(R u29 Z1477 29),Z4704,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5716,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3044,(R Z6588 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z946,Z4310,(R (R Z7647 u88 88) u98 98),Z946⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R u49 Z2577 49),Z5862,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3235 u64 64),(R Z6843 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1120,Z4436,(R Z7797 u104 104),Z1120⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨Z2769,(R Z6132 u98 98),Z2769,Z2769⟩,⟨Z3432,Z7017,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7092,(R u65 Z28 65)⟩,⟨Z1164,Z4477,Z7846,Z1164⟩,⟨Z2047,Z5541,Z2047,Z2047⟩,⟨Z2794,(R Z6204 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z270 u8 8),Z3677,(R Z7322 u98 98),(R Z270 u8 8)⟩,⟨Z1375,Z4598,Z1375,Z1375⟩,⟨(R u106 Z2280 106),Z5646,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2973,(R (R Z6462 u88 88) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3861,(R Z7541 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4732,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),Z5755,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z6646,Z3080,Z3080⟩⟩,⟨⟨Z995,Z4351,(R Z7680 u88 88),Z995⟩,⟨Z1820,Z5450,Z1820,Z1820⟩,⟨Z2649,(R Z5992 u98 98),Z2649,Z2649⟩,⟨Z3302,Z6876,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7146 u104 104),(R u1 Z45 1)⟩,⟨Z1203,Z4513,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5575,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z6270,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R Z7357 u98 98),(R u103 Z345 103)⟩,⟨(R u92 Z1395 92),Z4616,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3000,(R (R Z6536 u98 98) u99 99),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3885,(R Z7572 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5368,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z5784,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u92 Z3097 92),(R Z6706 u64 64),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z1025,Z4376,(R (R Z7744 u98 98) u104 104),Z1025⟩,⟨Z1836,Z5471,Z1836,Z1836⟩,⟨Z2673,(R Z6026 u64 64),Z2673,Z2673⟩,⟨Z3320,Z6952,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7212,(R u1 Z101 1)⟩,⟨(R u29 Z1267 29),Z4541,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,Z5595,Z2209,Z2209⟩,⟨Z2856,Z6380,Z2856,Z2856⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3767,(R Z7491 u98 98),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z4690,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5701,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3029,(R (R Z6566 u64 64) u98 98),Z3029,Z3029⟩⟩,⟨⟨Z922,Z4280,(R Z7610 u104 104),Z922⟩,⟨Z1606,Z5389,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z5814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3197,(R Z6810 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z1095,Z4414,(R (R (R Z7775 u64 64) u99 99) u104 104),Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5502,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2737,(R Z6072 u104 104),Z2737,Z2737⟩,⟨Z3353,(R Z6995 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3632,(R Z7259 u99 99),(R u72 Z174 72)⟩,⟨(R Z1333 u28 28),Z4568,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2249 12),Z5615,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2893,(R Z6418 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3824,(R (R Z7511 u64 64) u88 88),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),Z4710,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5722,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3048,(R (R Z6598 u64 64) u99 99),Z3048,Z3048⟩⟩,⟨⟨Z962,Z4318,(R (R Z7655 u88 88) u99 99),Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z5866,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3258,(R Z6849 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z1138,Z4448,(R Z7803 u104 104),Z1138⟩,⟨(R (R Z1971 u98 98) u104 104),Z5520,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2773,Z6148,Z2773,Z2773⟩,⟨Z3451,Z7054,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z7064,(R u1 Z4 1)⟩,⟨(R Z1143 u88 88),Z4455,(R (R Z7811 u64 64) u104 104),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),Z5527,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6178,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7307,(R u1 Z195 1)⟩,⟨(R u92 Z1344 92),Z4576,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u12 Z2260 12),Z5622,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3842,(R Z7526 u98 98),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z4716,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z5741,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3054,(R Z6608 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z979,Z4330,(R (R Z7663 u88 88) u104 104),Z979⟩,⟨(R Z1734 u42 42),Z5431,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),Z5871,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3291,(R (R Z6855 u64 64) u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z7108 u88 88) u98 98),(R u65 Z34 65)⟩,⟨Z1186,Z4494,Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z5548,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),Z6226,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z289 72),Z3697,(R (R Z7333 u88 88) u98 98),(R u72 Z289 72)⟩,⟨(R Z1382 u28 28),Z4603,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R Z6472 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3874,Z7546,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5322,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2497 49),Z5760,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u92 Z3085 92),Z6658,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z1005,Z4359,(R (R Z7687 u64 64) u88 88),Z1005⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨Z2660,Z6002,Z2660,Z2660⟩,⟨Z3307,Z6903,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7165,(R u65 Z66 65)⟩,⟨Z1212,Z4518,Z1212,Z1212⟩,⟨(R u106 Z2178 106),Z5580,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2833 103),Z6352,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3739,(R Z7370 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1412,Z4676,Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5677,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3006,(R Z6544 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z883,Z4258,(R Z7591 u98 98),Z883⟩,⟨(R u29 Z1566 29),Z5373,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z5803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6723 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1038 u88 88),Z4384,(R Z7749 u98 98),(R Z1038 u88 88)⟩,⟨Z1841,Z5478,Z1841,Z1841⟩,⟨Z2678,Z6046,Z2678,Z2678⟩,⟨Z3327,(R Z6961 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R Z7226 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z4548,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z5602,Z2219,Z2219⟩,⟨(R Z2866 u64 64),Z6392,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3794,Z7499,(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z4696,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z5707,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,(R Z6574 u99 99),Z3034,Z3034⟩⟩,⟨⟨Z931,Z4296,(R Z7626 u64 64),Z931⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5408,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z5855,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3207,(R Z6822 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1108,Z4426,(R Z7783 u99 99),Z1108⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨Z2750,Z6086,Z2750,Z2750⟩,⟨Z3375,(R Z7004 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7085 u98 98),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z4463,Z7818,(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5531,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2782,(R Z6186 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z244,Z3647,(R Z7312 u104 104),Z244⟩,⟨(R u92 Z1348 92),Z4582,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u106 Z2269 106),Z5639,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2947,Z6444,Z2947,Z2947⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3852,(R Z7532 u99 99),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),Z4723,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5745,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3073 u64 64),(R Z6620 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z985,Z4335,(R Z7668 u88 88),Z985⟩,⟨(R Z1786 u39 39),Z5438,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z5974,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3295,(R Z6860 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R (R Z7129 u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z1193,Z4502,Z1193,Z1193⟩,⟨(R u45 Z2096 45),Z5555,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2818,(R Z6246 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z317 15),Z3706,(R Z7338 u88 88),(R u15 Z317 15)⟩,⟨(R u92 Z1388 92),Z4608,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5661,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2988 106),(R Z6480 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3878,Z7555,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1528 93),Z5330,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z5777,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3089,Z6678,Z3089,Z3089⟩⟩,⟨⟨(R Z1013 u28 28),Z4366,(R (R Z7736 u98 98) u99 99),(R Z1013 u28 28)⟩,⟨Z1829,Z5462,Z1829,Z1829⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3311,Z6918,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z7181,Z88⟩,⟨Z1223,Z4530,Z1223,Z1223⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5584,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2843,(R Z6364 u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R (R Z7376 u64 64) u104 104),(R u65 Z434 65)⟩,⟨(R u92 Z1444 92),Z4681,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2329,Z5694,Z2329,Z2329⟩,⟨Z3015,(R Z6552 u98 98),Z3015,Z3015⟩⟩,⟨⟨Z904,Z4270,(R (R Z7597 u99 99) u104 104),Z904⟩,⟨(R u93 Z1580 93),Z5379,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z5807,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6778 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1065,Z4398,(R (R Z7762 u64 64) u98 98),Z1065⟩,⟨(R (R (R Z1865 u98 98) u99 99) u104 104),Z5495,(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R (R Z1865 u98 98) u99 99) u104 104)⟩,⟨(R u113 Z2708 113),(R Z6054 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3334,(R (R Z6974 u88 88) u104 104),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7233 u88 88),(R u65 Z128 65)⟩,⟨Z1315,Z4553,Z1315,Z1315⟩,⟨(R Z2237 u99 99),Z5606,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2877,(R Z6400 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3811,(R (R Z7504 u88 88) u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1473 29),Z4700,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5713,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3041,(R Z6582 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z936,Z4304,(R (R (R Z7644 u88 88) u98 98) u104 104),Z936⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5412,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R Z2574 u98 98),Z5859,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨(R Z3232 u64 64),(R (R Z6840 u98 98) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1117,Z4433,(R (R Z7790 u64 64) u99 99),Z1117⟩,⟨Z1939,Z5511,Z1939,Z1939⟩,⟨Z2762,Z6116,Z2762,Z2762⟩,⟨Z3385,(R Z7013 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7089,(R u65 Z25 65)⟩,⟨Z1158,Z4468,Z7835,Z1158⟩,⟨Z2041,Z5538,Z2041,Z2041⟩,⟨Z2786,(R Z6196 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z264 14),Z3654,Z7318,(R u14 Z264 14)⟩,⟨Z1358,Z4587,Z1358,Z1358⟩,⟨Z2274,Z5643,Z2274,Z2274⟩,⟨Z2964,(R (R Z6456 u88 88) u98 98),Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3858,(R (R Z7538 u64 64) u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z4728,Z1500,Z1500⟩,⟨(R u80 Z2477 80),Z5750,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6632,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z990,Z4347,(R Z7675 u88 88),Z990⟩,⟨(R Z1791 u39 39),Z5445,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2646,(R Z5982 u88 88),Z2646,Z2646⟩,⟨Z3299,Z6864,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R Z7137 u99 99) u104 104),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),Z4510,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5572,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2822,(R Z6258 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z332 72),Z3722,(R (R Z7353 u98 98) u99 99),(R u72 Z332 72)⟩,⟨(R u92 Z1392 92),Z4612,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2316 109),Z5667,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2992 106),(R (R Z6490 u64 64) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3882,Z7562,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5358,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z5781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3094 92),Z6692,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z1019,Z4370,(R (R Z7741 u98 98) u104 104),Z1019⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨Z2670,Z6018,Z2670,Z2670⟩,⟨Z3317,(R Z6949 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R Z7206 u99 99),(R u1 Z92 1)⟩,⟨Z1254,Z4536,Z1254,Z1254⟩,⟨Z2197,Z5589,Z2197,Z2197⟩,⟨Z2850,(R Z6372 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z459,Z3763,Z7390,Z459⟩,⟨(R u92 Z1452 92),Z4686,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2337 45),Z5698,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3023,(R Z6560 u98 98),Z3023,Z3023⟩⟩,⟨⟨Z908,Z4276,(R Z7607 u104 104),Z908⟩,⟨(R u93 Z1592 93),Z5385,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z5811,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R Z6805 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4403,(R (R Z7772 u99 99) u104 104),(R u93 Z1082 93)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5499,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6066 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3341,(R (R Z6992 u98 98) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3618,(R (R Z7249 u98 98) u104 104),(R u12 Z150 12)⟩,⟨(R Z1328 u28 28),Z4565,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2241 u99 99),Z5612,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6412 u98 98),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3818,(R Z7508 u88 88),(R u15 Z531 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4706,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),Z5719,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3045,(R Z6592 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z957,Z4312,(R (R (R Z7651 u64 64) u88 88) u98 98),Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z5863,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3237,(R Z6845 u98 98),Z3237,Z3237⟩⟩,⟨⟨Z1121,Z4445,(R Z7798 u104 104),Z1121⟩,⟨Z1945,Z5517,Z1945,Z1945⟩,⟨Z2770,(R Z6134 u99 99),Z2770,Z2770⟩,⟨Z3433,(R Z7021 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,Z7093,(R u65 Z29 65)⟩,⟨Z1167,Z4479,(R Z7848 u64 64),Z1167⟩,⟨(R Z2051 u39 39),Z5542,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,Z6210,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z276 72),Z3689,Z7325,(R u72 Z276 72)⟩,⟨Z1376,Z4599,Z1376,Z1376⟩,⟨(R u106 Z2282 106),Z5648,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2975 106),(R (R Z6464 u88 88) u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3864,(R Z7542 u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5313,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z5756,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3081,Z6648,Z3081,Z3081⟩⟩,⟨⟨Z996,Z4352,(R (R Z7681 u64 64) u88 88),Z996⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨Z2651,(R Z5994 u99 99),Z2651,Z2651⟩,⟨Z3303,(R Z6877 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z61,Z3540,(R Z7147 u104 104),Z61⟩,⟨Z1205,Z4514,Z1205,Z1205⟩,⟨(R u106 Z2165 106),Z5576,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2829 103),Z6274,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z380 72),Z3733,(R (R Z7361 u64 64) u98 98),(R u72 Z380 72)⟩,⟨(R u92 Z1396 92),Z4618,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3002,(R (R Z6538 u98 98) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R Z7573 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5369,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2514 113),Z5785,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u92 Z3098 92),(R Z6708 u64 64),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z1029 92),Z4378,(R (R Z7745 u98 98) u104 104),(R u92 Z1029 92)⟩,⟨Z1837,Z5472,Z1837,Z1837⟩,⟨Z2674,(R Z6028 u64 64),Z2674,Z2674⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R Z7215 u88 88),(R u1 Z102 1)⟩,⟨Z1278,Z4542,Z1278,Z1278⟩,⟨Z2210,Z5596,Z2210,Z2210⟩,⟨Z2859,Z6382,Z2859,Z2859⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3771,(R Z7492 u99 99),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z4691,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2357 109),Z5702,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3030,(R (R Z6567 u64 64) u98 98),Z3030,Z3030⟩⟩,⟨⟨Z923,Z4290,(R (R Z7611 u64 64) u104 104),Z923⟩,⟨(R (R Z1627 u16 16) u28 28),Z5403,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2531 49),Z5815,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3199,(R Z6817 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z1096,Z4416,(R Z7776 u99 99),Z1096⟩,⟨(R u109 Z1906 109),Z5503,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6078,Z2742,Z2742⟩,⟨Z3357,(R Z6996 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3633,(R Z7266 u104 104),(R u72 Z179 72)⟩,⟨(R u92 Z1335 92),Z4569,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2250,Z5616,Z2250,Z2250⟩,⟨(R u49 Z2895 49),(R Z6420 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3825,(R (R Z7522 u98 98) u99 99),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1487 93),Z4711,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z5723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,(R (R Z6600 u64 64) u99 99),Z3049,Z3049⟩⟩,⟨⟨Z967,Z4322,(R (R (R Z7659 u64 64) u88 88) u99 99),Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z5867,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3259,(R Z6850 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z1139,Z4450,(R Z7804 u104 104),Z1139⟩,⟨(R (R Z1972 u98 98) u104 104),Z5521,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2774,Z6150,Z2774,Z2774⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3460,(R Z7067 u64 64),(R u1 Z10 1)⟩,⟨(R Z1144 u88 88),Z4458,(R (R Z7814 u64 64) u104 104),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),Z5528,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2779,Z6179,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7308 u88 88),(R u65 Z221 65)⟩,⟨(R u92 Z1345 92),Z4578,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u12 Z2261 12),Z5623,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2939 113),Z6432,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3843,(R Z7527 u98 98),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z4719,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5742,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3055,(R Z6610 u104 104),Z3055,Z3055⟩⟩,⟨⟨Z980,Z4331,(R (R Z7664 u88 88) u104 104),Z980⟩,⟨Z1735,Z5433,Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z5872,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3292,(R Z6856 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R Z7110 u88 88) u104 104),Z35⟩,⟨Z1187,Z4495,Z1187,Z1187⟩,⟨(R Z2056 u8 8),Z5549,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2815,(R Z6232 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z298 u78 78),Z3699,(R (R Z7335 u88 88) u104 104),(R Z298 u78 78)⟩,⟨(R Z1383 u28 28),Z4604,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),Z5654,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2984 106),(R Z6474 u88 88),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3875,Z7547,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1509 29),Z5323,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),Z5774,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩,⟨⟨Z1008,Z4360,(R (R (R Z7733 u98 98) u99 99) u104 104),Z1008⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨Z2661,Z6004,Z2661,Z2661⟩,⟨Z3308,(R Z6905 u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R Z7169 u64 64),(R u65 Z67 65)⟩,⟨Z1214,Z4519,Z1214,Z1214⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5581,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2835,(R Z6354 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z406,Z3741,(R Z7371 u104 104),Z406⟩,⟨(R u92 Z1440 92),Z4678,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2325 109),Z5678,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3009,(R Z6546 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z894,Z4260,(R Z7592 u98 98),Z894⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5376,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),Z5804,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6751,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,Z4386,(R (R Z7753 u64 64) u98 98),Z1042⟩,⟨Z1842,Z5479,Z1842,Z1842⟩,⟨Z2679,Z6048,Z2679,Z2679⟩,⟨Z3328,(R Z6963 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R (R Z7228 u88 88) u98 98),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z4550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,Z5603,Z2222,Z2222⟩,⟨Z2867,Z6394,Z2867,Z2867⟩⟩,⟨⟨Z512,Z3795,(R Z7500 u64 64),Z512⟩,⟨(R u29 Z1469 29),Z4697,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z5708,Z2382,Z2382⟩,⟨Z3035,(R Z6576 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z932,Z4298,(R Z7629 u64 64),Z932⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5409,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z5856,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3208,(R Z6823 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1111,Z4427,(R Z7785 u99 99),Z1111⟩,⟨Z1934,Z5508,Z1934,Z1934⟩,⟨Z2751,Z6088,Z2751,Z2751⟩,⟨Z3378,(R Z7009 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7086 u99 99),(R u65 Z22 65)⟩,⟨Z1148,Z4465,(R Z7822 u64 64),Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),Z5532,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2783,(R Z6187 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z247,Z3649,Z7314,Z247⟩,⟨(R u92 Z1349 92),Z4583,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u106 Z2270 106),Z5640,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2953,(R Z6446 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3854,(R Z7533 u99 99),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z4724,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z5747,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6624 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z986,Z4336,(R (R Z7672 u64 64) u88 88),Z986⟩,⟨(R Z1787 u39 39),Z5439,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),Z5976,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3296,(R Z6861 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R Z7131 u98 98),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),Z4506,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2107 u42 42),Z5556,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2819 103),(R Z6248 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3716,(R Z7339 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R u92 Z1389 92),Z4609,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2313 109),Z5662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2989 106),(R Z6484 u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3879,(R Z7556 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1530 93),Z5335,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z5778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3091 92),Z6682,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R Z1015 u28 28),Z4367,(R (R Z7737 u98 98) u99 99),(R Z1015 u28 28)⟩,⟨Z1830,Z5463,Z1830,Z1830⟩,⟨Z2666,Z6012,Z2666,Z2666⟩,⟨Z3312,(R Z6924 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7202,(R u1 Z89 1)⟩,⟨(R Z1224 u8 8),Z4531,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5585,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2844,(R Z6366 u99 99),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7377,(R u65 Z446 65)⟩,⟨(R u92 Z1446 92),Z4682,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2331 45),Z5695,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R Z6554 u98 98),Z3016,Z3016⟩⟩,⟨⟨Z905,Z4271,(R Z7599 u99 99),Z905⟩,⟨(R u93 Z1581 93),Z5380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z5808,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R Z6794 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1070 93),Z4399,(R (R Z7769 u99 99) u104 104),(R u93 Z1070 93)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),Z5496,(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6056 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3335,(R Z6975 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3615,(R Z7235 u88 88),(R Z139 u99 99)⟩,⟨Z1316,Z4554,Z1316,Z1316⟩,⟨Z2238,Z5607,Z2238,Z2238⟩,⟨(R Z2887 u104 104),(R Z6402 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3813,(R Z7505 u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1474 29),Z4702,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z5714,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R Z6584 u99 99),Z3042,Z3042⟩⟩,⟨⟨Z941,Z4306,(R (R Z7645 u88 88) u98 98),Z941⟩,⟨(R u92 Z1645 92),Z5413,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2575,Z5860,Z2575,Z2575⟩,⟨(R Z3233 u64 64),(R Z6841 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1118,Z4434,(R (R Z7793 u64 64) u99 99),Z1118⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨Z2763,Z6118,Z2763,Z2763⟩,⟨Z3386,(R Z7014 u104 104),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7090,(R u65 Z26 65)⟩,⟨Z1160,Z4470,(R Z7836 u64 64),Z1160⟩,⟨Z2042,Z5539,Z2042,Z2042⟩,⟨Z2787,(R Z6198 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z265 14),Z3656,(R Z7319 u64 64),(R u14 Z265 14)⟩,⟨Z1360,Z4588,Z1360,Z1360⟩,⟨Z2276,Z5644,Z2276,Z2276⟩,⟨(R Z2970 u42 42),(R (R Z6458 u88 88) u99 99),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3859,(R Z7539 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z4730,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2480 80),Z5751,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6634,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4349,(R (R Z7677 u64 64) u88 88),Z992⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨Z2647,(R Z5984 u88 88),Z2647,Z2647⟩,⟨Z3300,(R Z6868 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R Z7139 u99 99),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z4511,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z5573,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),(R Z6264 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3724,(R (R Z7354 u98 98) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u92 Z1393 92),Z4614,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2317 109),Z5668,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z6492 u64 64) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3883,(R Z7565 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5364,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z5782,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3095,Z6694,Z3095,Z3095⟩⟩,⟨⟨(R u92 Z1023 92),Z4373,(R (R Z7742 u98 98) u104 104),(R u92 Z1023 92)⟩,⟨Z1834,Z5469,Z1834,Z1834⟩,⟨Z2671,Z6020,Z2671,Z2671⟩,⟨Z3318,(R Z6950 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z7207 u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z4538,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z5592,Z2198,Z2198⟩,⟨Z2852,Z6376,Z2852,Z2852⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3764,(R Z7391 u64 64),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u92 Z1454 92),Z4687,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5699,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3026,(R Z6562 u98 98),Z3026,Z3026⟩⟩,⟨⟨Z920,Z4278,(R Z7608 u104 104),Z920⟩,⟨(R u93 Z1594 93),Z5387,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z5812,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,(R Z6806 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1083 93),Z4404,(R (R Z7773 u99 99) u104 104),(R u93 Z1083 93)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5500,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2731,(R Z6068 u99 99),Z2731,Z2731⟩,⟨Z3351,(R (R Z6993 u98 98) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3619,(R Z7251 u98 98),(R u12 Z161 12)⟩,⟨(R Z1329 u28 28),Z4566,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6414 u99 99),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z554,Z3821,(R Z7509 u88 88),Z554⟩,⟨(R u93 Z1484 93),Z4707,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5720,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3046,(R Z6594 u99 99),Z3046,Z3046⟩⟩,⟨⟨Z959,Z4314,(R (R (R Z7652 u88 88) u99 99) u104 104),Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z5864,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3242,(R (R Z6847 u64 64) u98 98),Z3242,Z3242⟩⟩,⟨⟨Z1127,Z4446,(R Z7801 u104 104),Z1127⟩,⟨Z1946,Z5518,Z1946,Z1946⟩,⟨Z2771,(R Z6136 u99 99),Z2771,Z2771⟩,⟨Z3434,Z7029,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7094 u64 64),(R u65 Z30 65)⟩,⟨Z1169,Z4490,Z1169,Z1169⟩,⟨(R (R Z2052 u8 8) u39 39),Z5545,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2802,Z6212,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z277 72),Z3690,Z7327,(R u72 Z277 72)⟩,⟨Z1378,Z4600,Z1378,Z1378⟩,⟨Z2285,Z5649,Z2285,Z2285⟩,⟨Z2976,(R Z6466 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3866,(R Z7543 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5315,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z5757,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u92 Z3082 92),(R Z6652 u64 64),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z999,Z4354,(R Z7682 u88 88),Z999⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨Z2652,(R Z5996 u99 99),Z2652,Z2652⟩,⟨Z3304,Z6887,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z7148 u104 104),(R u65 Z62 65)⟩,⟨Z1206,Z4515,Z1206,Z1206⟩,⟨(R u106 Z2166 106),Z5577,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2830 103),Z6278,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3735,(R (R Z7362 u99 99) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1400,Z4619,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z5674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3003,(R (R Z6539 u98 98) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3934,(R (R Z7577 u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5370,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z5786,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3099,(R Z6710 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u92 Z1030 92),Z4379,(R (R Z7746 u98 98) u104 104),(R u92 Z1030 92)⟩,⟨Z1838,Z5475,Z1838,Z1838⟩,⟨Z2675,Z6032,Z2675,Z2675⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R Z7217 u98 98),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z4543,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,Z5597,Z2211,Z2211⟩,⟨(R Z2861 u64 64),Z6384,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z3773,(R Z7493 u104 104),(R u14 Z476 14)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z4692,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 Z2358 109),Z5703,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3031,(R (R Z6568 u64 64) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z926,Z4293,Z7618,Z926⟩,⟨(R (R Z1628 u28 28) u64 64),Z5404,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z5816,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3202,(R (R Z6819 u88 88) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z1101,Z4418,(R Z7777 u99 99),Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5504,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,Z6080,Z2743,Z2743⟩,⟨Z3359,(R (R Z7000 u64 64) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3635,(R Z7267 u104 104),(R u72 Z180 72)⟩,⟨(R u92 Z1336 92),Z4571,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u12 Z2251 12),Z5619,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2901 49),Z6422,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3827,(R (R Z7523 u98 98) u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),Z4712,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5724,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3050,(R Z6602 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z968,Z4326,(R (R Z7660 u88 88) u104 104),Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z5868,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3260,(R Z6851 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z1140,Z4451,(R (R Z7807 u64 64) u104 104),Z1140⟩,⟨(R Z1974 u104 104),Z5522,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z6154,Z2775,Z2775⟩,⟨Z3454,(R Z7056 u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7082,(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4459,(R (R Z7816 u64 64) u104 104),(R Z1145 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5529,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2780,Z6180,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R Z7310 u98 98),(R u65 Z227 65)⟩,⟨(R u92 Z1346 92),Z4579,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u12 Z2262 12),Z5624,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2942,Z6434,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),Z3847,(R Z7528 u98 98),(R u12 Z574 12)⟩,⟨(R u93 Z1494 93),Z4720,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5743,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3060,(R Z6612 u104 104),Z3060,Z3060⟩⟩,⟨⟨Z983,Z4332,(R (R (R Z7666 u64 64) u88 88) u104 104),Z983⟩,⟨(R Z1736 u42 42),Z5434,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2605 113),Z5954,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3293,(R Z6857 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R (R Z7117 u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z1190,Z4496,Z1190,Z1190⟩,⟨Z2083,Z5550,Z2083,Z2083⟩,⟨(R u103 Z2816 103),Z6238,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z300,Z3701,(R Z7336 u88 88),Z300⟩,⟨(R Z1384 u28 28),Z4606,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2303 45),Z5657,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,(R Z6476 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3876,Z7548,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5325,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2501 49),Z5775,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u92 Z3087 92),Z6668,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z1010 u28 28),Z4362,(R (R Z7734 u98 98) u99 99),(R Z1010 u28 28)⟩,⟨Z1827,Z5460,Z1827,Z1827⟩,⟨Z2662,Z6006,Z2662,Z2662⟩,⟨Z3309,(R Z6909 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7174,(R u65 Z69 65)⟩,⟨Z1216,Z4520,Z1216,Z1216⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5582,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2840,(R Z6356 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7372 u104 104),(R u1 Z408 1)⟩,⟨(R u92 Z1441 92),Z4679,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2326 109),Z5679,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,(R Z6548 u98 98),Z3011,Z3011⟩⟩,⟨⟨Z895,Z4262,(R Z7595 u98 98),Z895⟩,⟨(R u29 Z1568 29),Z5377,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z5805,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6756 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4387,(R (R Z7758 u64 64) u98 98),(R u29 Z1044 29)⟩,⟨Z1844,Z5480,Z1844,Z1844⟩,⟨Z2680,Z6050,Z2680,Z2680⟩,⟨Z3331,(R (R Z6972 u88 88) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R (R Z7229 u88 88) u99 99),(R u65 Z125 65)⟩,⟨Z1304,Z4551,Z1304,Z1304⟩,⟨Z2225,Z5604,Z2225,Z2225⟩,⟨Z2868,Z6396,Z2868,Z2868⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3799,(R (R Z7502 u88 88) u98 98),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1470 29),Z4698,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z5711,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,(R Z6578 u99 99),Z3037,Z3037⟩⟩,⟨⟨Z933,Z4300,(R Z7631 u64 64),Z933⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5410,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2555 113),Z5857,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3209,(R (R Z6828 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1114,Z4431,(R (R Z7786 u64 64) u99 99),Z1114⟩,⟨Z1936,Z5509,Z1936,Z1936⟩,⟨Z2754,(R Z6100 u64 64),Z2754,Z2754⟩,⟨Z3382,(R Z7010 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7087 u104 104),(R u65 Z23 65)⟩,⟨Z1154,Z4466,Z7825,Z1154⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5533,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2784,(R Z6188 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u14 Z255 14),Z3651,Z7315,(R u14 Z255 14)⟩,⟨Z1350,Z4584,Z1350,Z1350⟩,⟨(R u106 Z2271 106),Z5641,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2957,(R Z6448 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3855,(R Z7534 u99 99),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1498 93),Z4726,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),Z5748,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6626 u64 64) u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z988,Z4345,(R Z7673 u88 88),Z988⟩,⟨(R Z1788 u39 39),Z5441,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,Z5978,Z2628,Z2628⟩,⟨Z3297,(R (R Z6862 u64 64) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R Z7132 u98 98),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z4507,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5557,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2820,(R Z6254 u98 98),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z329 72),Z3718,(R Z7341 u88 88),(R u72 Z329 72)⟩,⟨(R u92 Z1390 92),Z4610,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z6486 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z3880,Z7559,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u93 Z1531 93),Z5343,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z5779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3092,Z6684,Z3092,Z3092⟩⟩,⟨⟨(R u92 Z1017 92),Z4368,(R (R Z7738 u98 98) u99 99),(R u92 Z1017 92)⟩,⟨Z1831,Z5464,Z1831,Z1831⟩,⟨Z2667,Z6014,Z2667,Z2667⟩,⟨Z3313,Z6946,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R Z7203 u88 88),(R u1 Z90 1)⟩,⟨(R Z1225 u8 8),Z4534,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5586,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2846,(R Z6368 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z3761,(R Z7382 u64 64),(R u65 Z447 65)⟩,⟨(R u92 Z1448 92),Z4683,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,(R Z6556 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z906,Z4274,(R Z7605 u104 104),Z906⟩,⟨(R u93 Z1583 93),Z5381,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5809,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z6797 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4400,(R (R Z7770 u99 99) u104 104),(R u93 Z1076 93)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),Z5497,(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨(R u113 Z2714 113),(R Z6062 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3337,(R Z6977 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7237 u64 64) u88 88),Z141⟩,⟨Z1325,Z4555,Z1325,Z1325⟩,⟨(R Z2239 u99 99),Z5608,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2888 u88 88),(R Z6404 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z522 12),Z3816,(R Z7506 u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),Z4703,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5715,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3043,(R Z6586 u99 99),Z3043,Z3043⟩⟩,⟨⟨Z943,Z4308,(R (R Z7646 u88 88) u98 98),Z943⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5414,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2576 49),Z5861,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3234 u64 64),(R Z6842 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1119,Z4435,(R (R Z7796 u64 64) u99 99),Z1119⟩,⟨Z1941,Z5515,Z1941,Z1941⟩,⟨Z2764,(R Z6124 u88 88),Z2764,Z2764⟩,⟨Z3390,(R (R Z7015 u64 64) u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7091,(R u65 Z27 65)⟩,⟨Z1161,Z4476,Z7844,Z1161⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨Z2791,(R Z6202 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u14 Z267 14),Z3675,(R Z7320 u88 88),(R u14 Z267 14)⟩,⟨Z1374,Z4597,Z1374,Z1374⟩,⟨(R u106 Z2279 106),Z5645,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z2971 u42 42),(R (R Z6460 u88 88) u99 99),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u14 Z688 14),Z3860,(R Z7540 u104 104),(R u14 Z688 14)⟩,⟨(R u29 Z1502 29),Z4731,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u104 104),Z5752,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3079,Z6638,Z3079,Z3079⟩⟩,⟨⟨Z993,Z4350,(R Z7678 u88 88),Z993⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨Z2648,(R Z5990 u98 98),Z2648,Z2648⟩,⟨Z3301,(R Z6873 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R Z7145 u104 104),(R u1 Z44 1)⟩,⟨Z1202,Z4512,Z1202,Z1202⟩,⟨(R u109 Z2122 109),Z5574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),Z6266,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3726,(R Z7356 u98 98),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u92 Z1394 92),Z4615,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2318 109),Z5669,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R (R Z6534 u98 98) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3884,(R (R Z7570 u88 88) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5367,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z5783,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u92 Z3096 92),(R Z6700 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u92 Z1024 92),Z4374,(R (R Z7743 u98 98) u104 104),(R u92 Z1024 92)⟩,⟨Z1835,Z5470,Z1835,Z1835⟩,⟨Z2672,Z6024,Z2672,Z2672⟩,⟨Z3319,(R Z6951 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7209,(R u1 Z100 1)⟩,⟨(R u29 Z1266 29),Z4539,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2199,Z5593,Z2199,Z2199⟩,⟨Z2853,Z6378,Z2853,Z2853⟩⟩,⟨⟨(R u14 Z465 14),Z3765,(R Z7489 u88 88),(R u14 Z465 14)⟩,⟨(R u92 Z1457 92),Z4688,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5700,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3028,(R Z6564 u98 98),Z3028,Z3028⟩⟩,⟨⟨Z921,Z4279,(R Z7609 u104 104),Z921⟩,⟨(R Z1604 u79 79),Z5388,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2529 49),Z5813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,(R Z6808 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z1091,Z4410,(R (R Z7774 u99 99) u104 104),Z1091⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨Z2734,(R Z6070 u104 104),Z2734,Z2734⟩,⟨Z3352,(R Z6994 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3620,(R (R Z7257 u99 99) u104 104),(R Z164 u8 8)⟩,⟨(R Z1330 u28 28),Z4567,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2248,Z5614,Z2248,Z2248⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6416 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z558,Z3823,(R Z7510 u88 88),Z558⟩,⟨(R u93 Z1485 93),Z4708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z5721,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R Z6596 u99 99),Z3047,Z3047⟩⟩,⟨⟨Z960,Z4317,(R (R Z7654 u88 88) u99 99),Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z5865,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3243,(R (R Z6848 u99 99) u104 104),Z3243,Z3243⟩⟩,⟨⟨Z1128,Z4447,(R (R Z7802 u64 64) u104 104),Z1128⟩,⟨Z1949,Z5519,Z1949,Z1949⟩,⟨Z2772,(R Z6140 u104 104),Z2772,Z2772⟩,⟨Z3439,Z7039,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R Z7099 u104 104),(R u65 Z31 65)⟩,⟨Z1170,Z4492,Z1170,Z1170⟩,⟨(R (R Z2053 u8 8) u39 39),Z5546,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2805,Z6214,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z285 72),Z3691,Z7328,(R u72 Z285 72)⟩,⟨Z1380,Z4601,Z1380,Z1380⟩,⟨(R Z2293 u76 76),Z5651,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2978 106),(R Z6468 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3868,(R Z7544 u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5317,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2494 49),Z5758,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3083,Z6654,Z3083,Z3083⟩⟩,⟨⟨Z1001,Z4356,(R (R Z7684 u64 64) u88 88),Z1001⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨Z2653,(R Z5998 u104 104),Z2653,Z2653⟩,⟨Z3305,(R Z6891 u98 98),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7149 u104 104),(R u65 Z63 65)⟩,⟨Z1208,Z4516,Z1208,Z1208⟩,⟨(R u106 Z2174 106),Z5578,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2831,(R Z6292 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3737,(R Z7364 u99 99),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1402,Z4620,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z5675,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3004,(R (R Z6540 u98 98) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3963,(R (R Z7588 u98 98) u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5371,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z5787,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3105,(R Z6712 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1031,Z4380,(R (R (R Z7747 u64 64) u98 98) u104 104),Z1031⟩,⟨Z1839,Z5476,Z1839,Z1839⟩,⟨Z2676,Z6034,Z2676,Z2676⟩,⟨Z3325,Z6956,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7221,(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z4546,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z5598,Z2212,Z2212⟩,⟨(R Z2862 u64 64),Z6386,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z3774,Z7494,(R u106 Z495 106)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z4694,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5704,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3032,(R (R Z6570 u99 99) u104 104),Z3032,Z3032⟩⟩,⟨⟨Z927,Z4294,(R Z7622 u64 64),Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5405,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z5853,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3205,(R (R Z6820 u88 88) u99 99),Z3205,Z3205⟩⟩,⟨⟨Z1105,Z4420,(R (R Z7781 u64 64) u99 99),Z1105⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5505,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,Z6082,Z2748,Z2748⟩,⟨Z3372,(R (R Z7001 u99 99) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3637,Z7273,(R u72 Z186 72)⟩,⟨(R u92 Z1337 92),Z4572,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u12 Z2252 12),Z5620,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u49 Z2907 49),Z6426,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3829,(R Z7524 u98 98),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z4714,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z5739,Z2435,Z2435⟩,⟨Z3051,(R Z6604 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z969,Z4327,(R (R Z7661 u88 88) u104 104),Z969⟩,⟨Z1725,Z5429,Z1725,Z1725⟩,⟨(R u49 Z2590 49),Z5869,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3261,(R Z6852 u99 99),Z3261,Z3261⟩⟩,⟨⟨Z1141,Z4452,(R Z7808 u104 104),Z1141⟩,⟨(R Z1975 u98 98),Z5523,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2776,Z6156,Z2776,Z2776⟩,⟨Z3455,(R Z7058 u98 98),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41114 ok41114)
