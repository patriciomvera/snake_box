import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 9076626829067826954262) (lf 57349)) (node (lf 125905692565637) (lf 13087703092) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 127555161251944) (lf 827459) (lf 827459))) (node (node (lf 13355835527) (lf 3539273) (lf 9076870031144286797860) (lf 13355835527)) (node (lf 130303739125925) (lf 1597524) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 963870384271835190) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960349040712) (lf 1108015258960576620) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 3219847) (lf 9002983993249698086980) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1008906378532012048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1032276) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261056277933637652) (lf 85770363232284) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516123) (lf 98966650126366) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 7969885230639977381902) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204359) (lf 3326245) (lf 9002758795676143108132) (lf 1204359)) (node (lf 8486322024707295297670) (lf 112161125400640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 11677974574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3424599) (lf 891820490170613828) (lf 9597722763)) (node (lf 61027123585063) (lf 1135030262339436640) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 8456405056) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 7969660047360073564168) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220629) (lf 85766403489808) (lf 1099005860212703312) (lf 1220629)) (node (lf 9002857885867424759956) (lf 109959619084304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 7969741114352389636108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663780156267462668) (lf 13087522846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130512368188047382) (lf 2056395) (lf 2056395)) (node (lf 16980484285) (lf 7305649324896429572116) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 15637717129) (lf 10939777088) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 900818889976905780) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 1108004267401068632) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 138551552360572) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 13422461000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 972874285662797832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 98966516703364) (lf 123151745310736) (lf 98966516703364) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 7379409283991684235292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 1130522262853320712) (lf 135804116164759) (lf 135804116164759)) (node (lf 9224480056519836713138) (lf 8560262104693537964044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819095695) (lf 1008900885470511148) (lf 12819095695) (lf 12819095695)) (node (lf 12685058205) (lf 11543248940) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 90170356006948) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 9076680871163843870740) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 9002902910864219226148) (lf 1006706695)) (node (lf 11611234443) (lf 112155823800387) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 12214337590) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 138004547862608) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961376916589078724614) (lf 3342703) (lf 9076770962947600744504) (lf 9961376916589078724614)) (node (lf 7717969971) (lf 1080958476085461008) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 112158642438220) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 972852292208951304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386419851410) (lf 810737553593761820) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 918820091528314908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 85221547048972) (lf 6510288981) (lf 6510288981)) (node (lf 138554908639412) (lf 6789140487533087719438) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1368227) (lf 11678277678) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 1130531060959739942) (lf 1826975) (lf 1826975)) (node (lf 3326221) (lf 8707601875600417259542) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 8560262110191096102934) (lf 90119)) (node (lf 56628540203047) (lf 100066497396790) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 7896125293534955274286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 130853696135278) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 3457357) (lf 972874287676063782) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 8456405059) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296242312) (lf 1080963974583681078) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1621357445551800392) (lf 1130538762775740532) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1225023080250851336) (lf 3441021) (lf 1044943972181082182) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 109955995140112) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672078421) (lf 131955757547606) (lf 64327672078421) (lf 64327672078421)) (node (lf 1080995317913796782) (lf 6125057699778824273932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 878297595452440606) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 900806791725056030) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130533258775068692) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 8560262105793049591822) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3260711) (lf 96768029753380) (lf 1335435)) (node (lf 15637733541) (lf 5637693504) (lf 15637733541) (lf 15637733541)) (node (lf 12027736542807803314182) (lf 8264961099116549947444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3391835) (lf 108863462965318) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 16107724912) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 15033172032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 7305586267904576503816) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704491029) (lf 107213926793232) (lf 9003056061838852423768) (lf 5704491029)) (node (lf 1499191) (lf 112158642372624) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130493675550572552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145137) (lf 972874285931233292) (lf 16175145137) (lf 16175145137))) (node (node (lf 12684861581) (lf 107212987940894) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1130533258909286422) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 8781388850795878055956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 15637880969) (lf 109956800512067) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852103) (lf 12080283700) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 972886377069330459) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3342691) (lf 1108015262517346412) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 900805692213133328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 963880279876485192) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639725) (lf 8560117987306438590472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838921751) (lf 548880) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 6641611578635998052380) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1130537656016338952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 9076870017950147264524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15100797085) (lf 13087637548) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 900814491930394668) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1130531060825522212) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 1062930883168305172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1062939679261327396) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 13691543628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 8265042165009354391606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1130533263338471512) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3457393) (lf 9076861034940148318264) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 810743593928343568) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 123158993305676) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 8560262102494514708488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675913) (lf 900827138327379996) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 10469670940) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 96767426281486) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162455) (lf 7969732108252646506510) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10773132750418740527108) (lf 1135014320159031342) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047702584) (lf 7527082325669036064814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1130538757541249062) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 7305658333195195957270) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548883) (lf 3473695) (lf 792724804888477732) (lf 548883)) (node (lf 12282355879) (lf 1080963973643788342) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943859833552900) (lf 963865983540953134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 135251742646390) (lf 1876131) (lf 1876131))) (node (node (lf 4899086345) (lf 3211601) (lf 972868784883367974) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 14362632278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1008916274136809536) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 792711608869699592) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 8707836089169320017990) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 8456241168) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 7305649320498383061004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 918823944785068062) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 7896107270340352737310) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 6789077440436839301140) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 1071953479344177188) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 131948912074816) (lf 12416508041) (lf 12416508041)) (node (lf 15503794375) (lf 1008905279020466228) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 138001863278660) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582155) (lf 3375457) (lf 118759067680848) (lf 24740152582155)) (node (lf 131403519221927) (lf 16912769148) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 1032256) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 738665111048454152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371454885892) (lf 4496818192) (lf 9076897092324469669996) (lf 83418980840616371454885892)) (node (lf 65424767508503) (lf 8456405008) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1130504670667014152) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896947) (lf 8707691942095406694412) (lf 7986896947) (lf 7986896947))) (node (node (lf 8117414155484147122316) (lf 94568939257900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (node (lf 16913400032) (lf 891809493175287828) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 8707745998485074772004) (lf 10000375941)) (node (lf 1044936279761125512) (lf 13422362659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166964745) (lf 963869284760207412) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907278172292) (lf 3260777) (lf 8707746009480191049784) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 900806791724777488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 9298239987019668127816) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 138551552344080) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 98966515908636) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 96767426265100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101521842143284) (lf 6789068429939049660430) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15033680028) (lf 107213927465004) (lf 15033680028) (lf 15033680028)) (node (lf 4362592287) (lf 963864884029325356) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 8560262117887677497380) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 112163273293900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906183) (lf 918834385179476022) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3309941) (lf 9002902928456405270596) (lf 96217938911367)) (node (lf 1482805) (lf 1135002771930857488) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 1135019264740130892) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 8707908112678497615880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972877321) (lf 85767544659996) (lf 5972877321) (lf 5972877321)) (node (lf 12416630964) (lf 131951865233436) (lf 12416630964) (lf 12416630964)) (node (lf 14564376776) (lf 1130531059349127182) (lf 14564376776) (lf 14564376776)) (node (lf 135805995245751) (lf 9076536752677232869390) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148121765) (lf 918841538447507508) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028280) (lf 819750793988456494) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 107763951951940) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 891809493309505558) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 747687703466000420) (lf 1204357)) (node (lf 15503646887) (lf 1135007172595253302) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878649893058) (lf 963865986225324078) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892515) (lf 138001057972280) (lf 1892515) (lf 1892515))) (node (node (lf 109960357789828) (lf 3424597) (lf 101166881570872) (lf 109960357789828)) (node (lf 1433647) (lf 117660831432790) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 13690830912) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 5534689829625983565832) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 3473791) (lf 1071975465952673872) (lf 12013723795)) (node (lf 103915996881045) (lf 1008916274136809488) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 16107159664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527921232) (lf 8781388846397831544844) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10478020865789331144716) (lf 1080950779504255006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 918821193858514974) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 138000521674774) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 6125057704176870785044) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 7305739405685070168100) (lf 2483101701)) (node (lf 11879620745) (lf 1597504) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 900818887158333492) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1130522266879852612) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3490145) (lf 1044953872617767000) (lf 42333143965709)) (node (lf 96218744414351) (lf 1032259) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 8855355999663247949896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 828759097586679816) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 85771907383428) (lf 112163272884240) (lf 85771907383428) (lf 85771907383428)) (node (lf 65424633159703) (lf 16107044880) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1130512367248523272) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 7969885229540465754124) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 7896026213243641315372) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130504672546062372) (lf 6241755165) (lf 6241755165)) (node (lf 1966304) (lf 7231952420594004721684) (lf 1966304) (lf 1966304)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 891802891542118436) (lf 13221666949)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 12080627764) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 118753162035227) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3244397) (lf 1044936275599687736) (lf 918828892453707908)) (node (lf 16174686381) (lf 819749693805658128) (lf 16174686381) (lf 16174686381)) (node (lf 130856783528078) (lf 1135017065716875336) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590605) (lf 7969885227341442498568) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 774708756574732316) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 10469507100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 1130504670935449612) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 6789077437138304417806) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 900827139535339566) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 8855401020266358947884) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 123158389325908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502109321) (lf 12214501430) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 3309943) (lf 1098986069003206724) (lf 783713206178758790)) (node (lf 64325255864357) (lf 918833285130780688) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 15033172052) (lf 1728595) (lf 1728595)) (node (lf 13503521126143666995246) (lf 792711609138135052) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155861) (lf 10469531676) (lf 5973155861) (lf 5973155861)) (node (lf 499739) (lf 94568603549726) (lf 499739) (lf 499739)) (node (lf 761939) (lf 96767426330644) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 96766553358350) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 15369412773) (lf 1008913530995081268) (lf 15369412773) (lf 15369412773)) (node (lf 614467) (lf 95663149285422) (lf 614467) (lf 614467)) (node (lf 1843417) (lf 11812429904) (lf 1843417) (lf 1843417)) (node (lf 3277077) (lf 1107982275423682582) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 7969876227838769135638) (lf 90117)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 138004279984232) (lf 843843) (lf 843843))) (node (node (lf 11208417415) (lf 3293515) (lf 828759099599945766) (lf 11208417415)) (node (lf 97318390243469) (lf 138549404860500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 123157516910646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621357445551800420) (lf 1130538762238869612) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1224988445433233416) (lf 3375485) (lf 9003056050843736145988) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 1080963973643681808) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 138546921832532) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 6051207673089068548108) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637640) (lf 107212853723164) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1007679) (lf 810734802801426462) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 1130512368053829652) (lf 1007711) (lf 1007711)) (node (lf 1024123) (lf 8560181040999756775438) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335431) (lf 3162407) (lf 828759099465728036) (lf 1335431)) (node (lf 11879637157) (lf 112155286855744) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 819754092523339828) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3490135) (lf 107763951337540) (lf 11476770955)) (node (lf 61026049777679) (lf 123156242088032) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1008923970718318656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329107) (lf 89620801110032) (lf 1108013059601662032) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 112155823800336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194289) (lf 828759097855115276) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537312397) (lf 1134996726899245086) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 963857190132301854) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 137998776270870) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 738671708118220820) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 8781478931584518651940) (lf 2483200005)) (node (lf 12416589961) (lf 8456265792) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964805) (lf 918833285667848244) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3228003) (lf 1062977067220303976) (lf 95118293049483)) (node (lf 131403384938639) (lf 783712100156669968) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 109959619182664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 123158389325840) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 86871887822876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 1130531058946473992) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8707836057283482812428) (lf 2007157) (lf 2007157))) (node (node (lf 14966579343) (lf 11543085091) (lf 14966579343) (lf 14966579343)) (node (lf 16980091061) (lf 94566456229932) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 137999715794980) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 7969885233938512265236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 9076689887159191650340) (lf 1543577607)) (node (lf 15772000427) (lf 112163272949836) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 100064014368822) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 138004682096720) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 8707908139066776682552) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 11543085072) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 8855401037858544992332) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 1044909887320621064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870385950048390) (lf 810733699330375708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 137998105182220) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 11677491246) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 1080958477025542188) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 8781388851895389683734) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 9076770944255903072278) (lf 548871)) (node (lf 10847144912193109418018) (lf 900827140072210486) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926090784102505085681668) (lf 112161863598126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 138004682637422) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3490125) (lf 1062946280223637542) (lf 1122313)) (node (lf 130303739076749) (lf 13087260756) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 138550679928886) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1621357445551784008) (lf 792710509358055432) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1225023080250834952) (lf 3473789) (lf 1062958370958999622) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 112155286831120) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1080981566769725526) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 792723703766220812) (lf 1974385) (lf 1974385))) (node (node (lf 221203) (lf 878301993499017246) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 86867056263198) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130534358286712852) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3309863) (lf 972874287541846052) (lf 1597579)) (node (lf 12416589991) (lf 117653516083264) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 100067638165556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3490139) (lf 972886382975057990) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 123153758814272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 675614716265152520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425477) (lf 95668450738192) (lf 9076861052532334362712) (lf 5704425477)) (node (lf 31339772796967) (lf 117653516222480) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 1130494775062216712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587504) (lf 7231952416195958210572) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832345229) (lf 783720904101576748) (lf 14832345229) (lf 14832345229)) (node (lf 4362575925) (lf 10604232734) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 792724803814735892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 882795692287361060) (lf 10000343173)) (node (lf 828759099600830600) (lf 109964249694280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 98964502904884) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 972886381565771846) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3178857) (lf 882806687403638840) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 85767544340496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845511) (lf 123158724870216) (lf 16040845511) (lf 16040845511)) (node (lf 130307900154029) (lf 7305793433487435923464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 1597456) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1130538755527983112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 64328208916533) (lf 5534689832924518449166) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1294492) (lf 1135001675037114412) (lf 1294492) (lf 1294492)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130533259848810532) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 1071946878650286116) (lf 2617368583)) (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 109963377180726) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 1130534362850115672) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3482023) (lf 891820483728162884) (lf 96217938911371)) (node (lf 16308953267) (lf 95661806960656) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 131955086458956) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 8707836055084459556872) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825393685) (lf 918823944650850332) (lf 3825393685) (lf 3825393685)) (node (lf 4362543159) (lf 8855401011470265925660) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 138000521609230) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 8560027918612425900046) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773348923200854310916) (lf 107214061682734) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 98967723868206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 101166881374235) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408145) (lf 7969741119849947774998) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 12215148598) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 11677630510) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 138005219508342) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9076861025044543668262) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 14362001475) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 13422362688) (lf 1925323) (lf 1925323)) (node (lf 132506789388489) (lf 639585919246123016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3383707) (lf 9076861042636729712710) (lf 10134659219)) (node (lf 101716973625493) (lf 918844280247222288) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 138553498501216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 738667310071709708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 109961766567966) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130493676490096662) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 7231799298206673846292) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3457325) (lf 1098975077108449316) (lf 1089541)) (node (lf 15637880999) (lf 524323) (lf 15637880999) (lf 15637880999)) (node (lf 13490512007) (lf 12080119860) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 972885277557686299) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 3408225) (lf 127555160834128) (lf 42332338626571)) (node (lf 105015240155279) (lf 16912449603) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629957) (lf 138546921832512) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 7969732104954111623176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 109955995164688) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 14362001424) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 882780298318929928) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395719213236274) (lf 882782498147827724) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302559) (lf 107213926957100) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 98967589650476) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 96768030367780) (lf 8389369941) (lf 8389369941)) (node (lf 2064624) (lf 96766956011540) (lf 2064624) (lf 2064624)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781532974780047196196) (lf 11074117765)) (node (lf 1044936280432230536) (lf 13423108168) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3309929) (lf 7969885253729721565240) (lf 918820095354028164)) (node (lf 11879702701) (lf 10603446288) (lf 11879702701) (lf 11879702701)) (node (lf 130856783528134) (lf 1080973870188331080) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145171) (lf 10939777040) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 7379517370382741323804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 138000521592844) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 7969660050658608447502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1835166) (lf 810743593928343587) (lf 1835166) (lf 1835166)) (node (lf 8523358271) (lf 11543412780) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 96768164585510) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 792723704437309462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 8707836070477622345764) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 117653516222531) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125705) (lf 7896125297933001785398) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480967) (lf 3162487) (lf 972885277557784644) (lf 10671480967)) (node (lf 29140480991253) (lf 95665967710224) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 1008923970718318676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324271) (lf 9003056017858387312648) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5973155863) (lf 1080949679992627228) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 138548935098396) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 1130485979774369812) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 828759097989333006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11611185285) (lf 98966985932852) (lf 11611185285) (lf 11611185285)) (node (lf 175926223011896) (lf 100067235512366) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305049) (lf 138001864065092) (lf 15101305049) (lf 15101305049)) (node (lf 3522833) (lf 96767090229270) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 7969741127546529169444) (lf 1335429)) (node (lf 15503515783) (lf 100066497904694) (lf 15503515783) (lf 15503515783)) (node (lf 918844288368394372) (lf 123156980039726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 1130522266074546232) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3490133) (lf 972878686393663544) (lf 1138699)) (node (lf 25841409253391) (lf 15033720928) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 112158642372672) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 792714907404632072) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 3506559) (lf 1098997064119550032) (lf 14161207443)) (node (lf 134702322458773) (lf 1080973869248479248) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 16912466044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 9076536751577721241612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164980977407000588) (lf 1080971123556745246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 963857187447930910) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715)) (node (lf 16980549869) (lf 792723704303091732) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 828752496758816804) (lf 4630585349)) (node (lf 15637815461) (lf 138549404860480) (lf 15637815461) (lf 15637815461)) (node (lf 14430036103) (lf 7896107282434980642868) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 1130531062973005892) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3514795) (lf 1062968271127281752) (lf 42334217707533)) (node (lf 131403384971431) (lf 1597566) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 112163608428616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429613) (lf 882802293115224072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 98966516703378) (lf 5637693456) (lf 98966516703378) (lf 98966516703378)) (node (lf 93694038668630720082395158) (lf 131949851967504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 85221278613512) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 972854491232206860) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 94568939421740) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 100067101294636) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1130511269615927332) (lf 8389369885) (lf 8389369885)) (node (lf 16913400032) (lf 7969822183543728963604) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7969885242734605287460) (lf 13221798021)) (node (lf 7181017131) (lf 1135017070347386952) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 900819985864589366) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 118757658394704) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3162479) (lf 1062950674377605176) (lf 1171471)) (node (lf 131953275027628) (lf 900814488306286608) (lf 131953275027628) (lf 131953275027628)) (node (lf 130856783495310) (lf 963882476215369804) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590573) (lf 8560181037701221892104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145159) (lf 774704902311346204) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 7527172387765978988572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 882790748511567884) (lf 6510288983) (lf 6510288983)) (node (lf 138554908754100) (lf 7969669057857863204878) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 319523) (lf 918829992434565166) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 738672807629848598) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 9076843009546522525732) (lf 13355786375)) (node (lf 97318390292645) (lf 131948912214083) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 1135007169977679926) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3342711) (lf 1107993268392165444) (lf 9346855575561)) (node (lf 64325255864341) (lf 12080021520) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 16107044948) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 7969633027961332547596) (lf 16175194347) (lf 16175194347))) (node (node (lf 5973155849) (lf 13087506460) (lf 5973155849) (lf 5973155849)) (node (lf 1007677) (lf 9297933719155262193694) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 138000521658388) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 972874286065451022) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15369281669) (lf 12080021539) (lf 15369281669) (lf 15369281669)) (node (lf 680003) (lf 11677466670) (lf 680003) (lf 680003)) (node (lf 843877) (lf 16845766736) (lf 843877) (lf 843877)) (node (lf 3326231) (lf 7231952421693516349462) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 972859988790345750) (lf 155653)) (node (lf 1368103) (lf 1135006070465912884) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 900815591442022446) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 129754184507500) (lf 942147) (lf 942147))) (node (node (lf 13355901063) (lf 3375437) (lf 882802295128490022) (lf 13355901063)) (node (lf 130304007577765) (lf 138546787287107) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 1008906380545622070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 1130537662861443182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 9076861041537218084932) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 12214255632) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771729391762) (lf 123159664394326) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040943791) (lf 792716007184711692) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933621256) (lf 774708756708950046) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 417835) (lf 7379517371482252951582) (lf 417835) (lf 417835)) (node (lf 778267) (lf 1130522263658627092) (lf 778267) (lf 778267)) (node (lf 1040507) (lf 972855590743834638) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597575) (lf 3211559) (lf 882802294994272292) (lf 1597575)) (node (lf 12416508069) (lf 112163272884288) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504451858498) (lf 7379517383576880857140) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3277145) (lf 972885283463430212) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 16107462768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 14362001472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 792716006916276232) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704425491) (lf 107212987154448) (lf 1108015258624950352) (lf 5704425491)) (node (lf 9002857884217955877012) (lf 1080976068271767568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 891809492638416908) (lf 16175177961) (lf 16175177961))) (node (node (lf 12684861589) (lf 1135014319085289502) (lf 12684861589) (lf 12684861589)) (node (lf 2056347) (lf 131951999451166) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130522263792844822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975227967) (lf 7969732111551181389844) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 15637881009) (lf 13087260736) (lf 15637881009) (lf 15637881009)) (node (lf 57729259987013) (lf 112162266251316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 108862053679174) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 3260771) (lf 1071984266475061352) (lf 112710479093899)) (node (lf 131404458745999) (lf 810733698323546128) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040681671) (lf 8265105225299742343240) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 828737103596027912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691241495) (lf 131948912074768) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 8781623033578455236620) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 105014031999119) (lf 11544059948) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1130522264732368932) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 972858889278717972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 972867685371740196) (lf 2617319431)) (node (lf 11745452171) (lf 963882476215304227) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7527172402059630149686) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 138005084799056) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879765196810) (lf 3408241) (lf 8781695115361749106744) (lf 9961448981879765196810)) (node (lf 12148170899) (lf 1135001672419213328) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 117661435084876) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1062924286098538504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386419851398) (lf 89620667170844) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515577) (lf 112160655638556) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260759) (lf 7305649321597894688782) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 138550008840236) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1130534359494672422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 9076536757075279380502) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 8707908120375079010326) (lf 155659)) (node (lf 10847144907794593103878) (lf 963877534855512118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 134152231018612) (lf 1990885) (lf 1990885))) (node (node (lf 1140924423) (lf 3539277) (lf 1107982276497424422) (lf 1140924423)) (node (lf 6936768500368374268044) (lf 1080981565829988387) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 12214845494) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 630578719991365640) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3506557) (lf 1098987168514834502) (lf 1204243)) (node (lf 134702322573461) (lf 5637668880) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 138552827412566) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 6789140486433576091660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 221195) (lf 89620801388574) (lf 221195) (lf 221195)) (node (lf 1548459) (lf 1008893184392560670) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130537656821645332) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 6051207677487115059220) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1044931881579905060) (lf 1335443)) (node (lf 11879637129) (lf 123156241842240) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504384708614) (lf 9297978767246163886132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 107757508788251) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 1062958375522631750) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 131954482593904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 16107044928) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 7969669054559328321544) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 107214061027344) (lf 9076861061328427384936) (lf 5704687637)) (node (lf 31339772698647) (lf 688144) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 96767426232328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 828739302619283468) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832607389) (lf 878297596391964716) (lf 14832607389) (lf 14832607389)) (node (lf 4362575917) (lf 783720897457799212) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1130537656955863062) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 828759098391986196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 7969876235535350530084) (lf 11074084997)) (node (lf 1044936280432230564) (lf 963880284506996808) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130522267014070342) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3211625) (lf 7969876246530466807864) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 10469212176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 1008916276150272072) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091621) (lf 882780299124572168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84023517546408279781031942) (lf 138549404860432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1130493675819008012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781667380) (lf 6051198666989325418510) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15033680028) (lf 1135014320024813612) (lf 15033680028) (lf 15033680028)) (node (lf 4362592311) (lf 112161729380396) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1130534359360454692) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 8707908119275567382548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 1098968476817162276) (lf 4764852231)) (node (lf 33538124849165) (lf 13691805772) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 9298059833138968330294) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1130537661385048152) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480971) (lf 3539315) (lf 7969885260326791331908) (lf 10671480971)) (node (lf 16308920467) (lf 95663149137936) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 138552156323916) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 8781623031379431981064) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 918841536836894748) (lf 5972877333) (lf 5972877333)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 1130504671069667342) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975031351) (lf 8781388847497343172622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10773348927598900822020) (lf 98966985769012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 9297969756748374245422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 101166882185272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440913) (lf 828759098526203926) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 7231871364596804927524) (lf 1106053)) (node (lf 15503581351) (lf 12214362166) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 95665968021550) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3375445) (lf 882806693846089784) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 14362894422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 109959619084352) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 7969633025762309292040) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3408255) (lf 1044953867785797712) (lf 12013707411)) (node (lf 134702591025317) (lf 109956800512016) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 15033417824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171728) (lf 7969732107153134878732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 7896125284738862252062) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130494776001740822) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 675621313334919188) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3522861) (lf 1107982276363206692) (lf 872488965)) (node (lf 15637733513) (lf 1335360) (lf 15637733513) (lf 15637733513)) (node (lf 127008023060679) (lf 98964502741044) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 972885282054144068) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3440993) (lf 129754184122448) (lf 42333143932939)) (node (lf 131404458762415) (lf 16913031292) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 918844280784126024) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 7305658325498614562824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 109964249595920) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 15033171984) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 1130511267736879112) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 7969876222341210996748) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551816850382935736334) (lf 900827139401121836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 9297969755648862617644) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 138000521789476) (lf 6241820701) (lf 6241820701)) (node (lf 2064608) (lf 972874286468104212) (lf 2064608) (lf 2064608)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 9002893903664964468772) (lf 13221601413)) (node (lf 1044936280432214152) (lf 13422362691) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933703852101) (lf 131953475846196) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3342697) (lf 9076689898154307928120) (lf 918828891447050372)) (node (lf 132503030849709) (lf 783720896249823248) (lf 132503030849709) (lf 132503030849709)) (node (lf 122059348295822) (lf 138551887888456) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091565) (lf 9002893888271801679880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488007) (lf 13087260688) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 819740899725983772) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 828739301008433164) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461493) (lf 6051207674188580175886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835164) (lf 95668450885678) (lf 1835164) (lf 1835164)) (node (lf 4228309039) (lf 1135001672419541036) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 138000521805862) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 6789140491931134230550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 8781623046772594769956) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 123156241842260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 112162400469046) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3252619) (lf 1044942872669454404) (lf 11745222791)) (node (lf 64324987412517) (lf 819754091852234768) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 14362001492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438291503) (lf 9076861008551869251592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825377289) (lf 1080971123422527516) (lf 3825377289) (lf 3825377289)) (node (lf 499763) (lf 10470015004) (lf 499763) (lf 499763)) (node (lf 15034163400) (lf 1130493676355878932) (lf 15034163400) (lf 15034163400)) (node (lf 135805928259798) (lf 882802293517877262) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 15369347237) (lf 1008905283517022260) (lf 15369347237) (lf 15369347237)) (node (lf 565315) (lf 819750798149206062) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 108863463579718) (lf 15101305049) (lf 15101305049)) (node (lf 3424531) (lf 972874286602321942) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 8560036937906308562980) (lf 1597573)) (node (lf 100617059360903) (lf 109955995164736) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 131953073193006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3359063) (lf 1062950678941237304) (lf 1006739467)) (node (lf 61026049810471) (lf 15033172035) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 117653516222528) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 6789068426640514777096) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3539327) (lf 1108004263508508752) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 13422362640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 137997836312584) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 792724803277864972) (lf 16175194349) (lf 16175194349))) (node (node (lf 10478164998020038606868) (lf 10940039198) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 10603888670) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 882787994900324374) (lf 2056403) (lf 2056403)) (node (lf 16980549853) (lf 6789140490831622602772) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 7969822192339821985828) (lf 1409392645)) (node (lf 12416491657) (lf 138546787147840) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 1130533261996294212) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3539297) (lf 1071975470382039128) (lf 42334217805837)) (node (lf 131403384971407) (lf 138549404876924) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 9298077857433082495048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 891809492369981448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 98966046916740) (lf 13086916624) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 16912449552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 137997836746760) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1044912086343876620) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 94563637682220) (lf 12819095703) (lf 12819095703)) (node (lf 8389107741) (lf 819749698637578284) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 891802896575283236) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 8560181053094384680996) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 109964250038344) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 100061195796534) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 138003205521488) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 3244399) (lf 1071957873766563896) (lf 25839664226315)) (node (lf 1466419) (lf 918828887084204048) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 13690896460) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 8707754990291166740488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003734659206) (lf 878296495806578716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1130511268005314572) (lf 5973401673) (lf 5973401673)) (node (lf 134706416615604) (lf 6125057700878335901710) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 417827) (lf 918841538044854318) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 963864886713696300) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 137999850012710) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 8781713118765142343716) (lf 10134610055)) (node (lf 97318390292621) (lf 1335380) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 8855401025763917086774) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1108015258624950299) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 3449251) (lf 8560262135479863541828) (lf 44531361898509)) (node (lf 64324987297813) (lf 900819985864507408) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718215763) (lf 131949851967572) (lf 7718215763) (lf 7718215763)) (node (lf 132507192090799) (lf 6051198665889813790732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1261038683465875464) (lf 1134992876326379548) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516147) (lf 95668115193886) (lf 516147) (lf 516147)) (node (lf 761883) (lf 1130504671472320532) (lf 761883) (lf 761883)) (node (lf 135805122822326) (lf 7969822180245194080270) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 95665967857710) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 118759068229720) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 7305739397988488773654) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 1062931982679932950) (lf 548869)) (node (lf 30239724199943) (lf 98966986276916) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 918829987132964910) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 138004548419692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 3391821) (lf 96768163971110) (lf 13356032135)) (node (lf 103915728511117) (lf 138551552344148) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296258696) (lf 131953610063926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621353597059760200) (lf 1130538762373087342) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1225023080250851340) (lf 3416479) (lf 972886377069412422) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 100064014286864) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 9298167937122211463254) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040911023) (lf 6789077436038792790028) (lf 16040911023) (lf 16040911023))) (node (node (lf 237595) (lf 878296495940796446) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 100066161770526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1130531059751780372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 1044913185855504398) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1204363) (lf 3227943) (lf 891809494249029668) (lf 1204363)) (node (lf 11208532105) (lf 10939433024) (lf 11208532105) (lf 11208532105)) (node (lf 12027664485213765386246) (lf 7527091336166825705524) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 891820483057057819) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3359067) (lf 1044942877501489220) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 16107044931) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 117656200593472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 6789077433839769534472) (lf 16040943819) (lf 16040943819))) (node (node (lf 3557007381) (lf 94568939094032) (lf 8707908156658962727000) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 13690830864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1130485978969063432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177905) (lf 96766419140620) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832345237) (lf 89620801896478) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 1080950780444147742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 8560027921910960783380) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 9076626836764408348708) (lf 4630814725)) (node (lf 15637815433) (lf 918844288233209928) (lf 15637815433) (lf 15637815433)) (node (lf 40136939708425) (lf 9298077846437966217268) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 138001997496390) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3309923) (lf 1071986465498316908) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 819740897712504848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 117661166649416) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639757) (lf 7969822176946659196936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838725143) (lf 1335312) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091735) (lf 94568469331996) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1130534357481406472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 64329148440629) (lf 9076861010750892507148) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140077751713934) (lf 11543273516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 109962706092076) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 1044925283906158628) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 1044916484390387732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1044925280483409956) (lf 4764803079)) (node (lf 15772016811) (lf 1008918473160097859) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 900819986669961270) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1130531064315183192) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196806) (lf 3441009) (lf 8781713129760258621496) (lf 9961448981879765196806)) (node (lf 16308936883) (lf 94566456066064) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 963882478899740748) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 1098953083654373384) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7896026205551422750854) (lf 900805692213452828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 918820094346887196) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 1130537656284774412) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975260727) (lf 738668409583337486) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 1135002774548742190) (lf 1351717) (lf 1351717)) (node (lf 105015575691422) (lf 11543756844) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944728738600517712) (lf 1130537658029604902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 792724803948953622) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3440927) (lf 9076861016248450646038) (lf 548875)) (node (lf 10847144912192639614982) (lf 1008906383028650038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 918829989951537198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 138005085290612) (lf 1876163) (lf 1876163))) (node (node (lf 1140924421) (lf 3178833) (lf 7969822193439333613606) (lf 1140924421)) (node (lf 8707709976289488486564) (lf 1080981571400237142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 918844280247222336) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 7969624018563054534664) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675923) (lf 3539325) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 103916265447573) (lf 524304) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 14362329174) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 7231862344203410636812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286299) (lf 900827138461597726) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 10603724830) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 792716007721582612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3375405) (lf 1062946280089419812) (lf 1597587)) (node (lf 15637815463) (lf 131952334995520) (lf 15637815463) (lf 15637815463)) (node (lf 14430052551) (lf 819754096684089396) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 107762542051396) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3318163) (lf 1107994371796418630) (lf 1155085)) (node (lf 97318524477583) (lf 16912449571) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 16912449600) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 792723703497785352) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801187861) (lf 10939269136) (lf 9076870070726705397868) (lf 46732801187861)) (node (lf 65424767508519) (lf 138546787287056) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 138000521560072) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679219) (lf 7969822179145682452492) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572181645) (lf 819749701120606252) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130538756467507222) (lf 6510321693) (lf 6510321693)) (node (lf 16980517089) (lf 882802293920530452) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 1044931881714614408) (lf 1080973869248479299) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745223) (lf 117659824472116) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3228009) (lf 8560172056890246201400) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 819741997224149008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 131954818023496) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823949) (lf 7969876220142187741192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488019) (lf 138546787147792) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 792714907807285262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15033680028) (lf 94568939765804) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 9298077842039919706156) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 9076861015148939018260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 1107975676206120996) (lf 2617434119)) (node (lf 59926403915789) (lf 112161125810252) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 900819989488533558) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1130538760896692312) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 3277173) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 11677319184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 13691240524) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929839) (lf 9002983960264349253640) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825393673) (lf 89620667334684) (lf 3825393673) (lf 3825393673)) (node (lf 12416639157) (lf 963856090620674076) (lf 12416639157) (lf 12416639157)) (node (lf 15034163414) (lf 137998239399950) (lf 15034163414) (lf 15034163414)) (node (lf 13798700558169410289718) (lf 9002749776382260445198) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044026257412) (lf 900827139937992756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 810743598894448686) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 138001058758712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457297) (lf 882802294054748182) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 7305658340891777351716) (lf 1138821)) (node (lf 12282290311) (lf 13087719478) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 117659421818926) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 1130512370469748792) (lf 1892547) (lf 1892547))) (node (node (lf 13490004101) (lf 3391829) (lf 891813893100847160) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1135024762163740739) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 112155823800384) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 8559928836122088685576) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 3441023) (lf 1062968266563715152) (lf 14161191059)) (node (lf 134702591025301) (lf 963880277192015888) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 138554572243056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138960) (lf 8560027917512914272268) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 96767426347030) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 7969669061156398088212) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 7231952429390097743908) (lf 1409359877)) (node (lf 12416589989) (lf 548928) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497927) (lf 7527172400960118521908) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 972885279906660420) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3473761) (lf 130853695766608) (lf 24740957921293)) (node (lf 131403519221903) (lf 1335422) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 7969741112153366380552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 112161125400592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161703) (lf 123153758814224) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415303) (lf 891787497707888648) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 8560172032700990390284) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960982613777399830) (lf 918828892922937388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 7379517379178834346028) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 828752501791981604) (lf 8389369933) (lf 8389369933)) (node (lf 16913400032) (lf 1098975076034707476) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 9076680879959936892964) (lf 11074183301)) (node (lf 1400875) (lf 13423370312) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 138550545711156) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 3178861) (lf 972878680488017976) (lf 918828892453707914)) (node (lf 16174686383) (lf 810742494416699408) (lf 16174686383) (lf 16174686383)) (node (lf 130855441318030) (lf 13422805064) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057627309) (lf 891787498379329544) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532423) (lf 878288799225069596) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 828739305504964620) (lf 48934106603593) (lf 48934106603593)) (node (lf 138554908754148) (lf 792716007318929422) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1335331) (lf 107214061174830) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 94566456393772) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 1130504672680280102) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 7231862349700968775702) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 123151745450051) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 1080963973643927606) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745353871) (lf 3277175) (lf 1062957271447371844) (lf 11745353871)) (node (lf 31339638464533) (lf 900818886352863248) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078722576) (lf 117656200593492) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 110621361578709332567834670) (lf 6051171644292049518604) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5972860937) (lf 10940022812) (lf 5972860937) (lf 5972860937)) (node (lf 499755) (lf 7895981169550786134046) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 891809492772634638) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12148056197) (lf 1008905279020490804) (lf 12148056197) (lf 12148056197)) (node (lf 581699) (lf 918829986595995694) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 138001998282822) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 1044931880640380950) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 8707610890496253411364) (lf 1138823)) (node (lf 127005875364007) (lf 109964249595968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 138550143057966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3408215) (lf 1098979475960266808) (lf 5033517067)) (node (lf 34637770711055) (lf 15033983072) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 688192) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 666607517010395144) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 1335363) (lf 1062977062656868432) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1135017065582231568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 138004682096667) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 6789149493632830849036) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478164998020038606860) (lf 10603749406) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855401012569777553438) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130511268676403222) (lf 1728667) (lf 1728667)) (node (lf 16980484317) (lf 7231862348601457147924) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 15637880997) (lf 138551552344128) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 1098997068146311256) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 138546921832515) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464460) (lf 918844283602698312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 96766150705160) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733704834072708) (lf 123156241842192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 1032208) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 972852292208517128) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 1098955282677628940) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579351) (lf 963864884028997667) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 900814488306450476) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1130512369127571492) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3522881) (lf 8707755005684329529380) (lf 1105927)) (node (lf 11745468587) (lf 112161125466188) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1008906378532094006) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 138004279394384) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3285391) (lf 8707836081472738623544) (lf 25840603766799)) (node (lf 3691421747) (lf 94563637493776) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1135019264605585484) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 9002902895471056437256) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963857191810515078) (lf 878297595318222876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 900805695837372444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1130512367516958732) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 792723703900438542) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 123156845821996) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1130522264866586662) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 8560027923010472411158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 95119232770189) (lf 688195) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258756) (lf 117659958689846) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3187075) (lf 8707836088069808390212) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 100061195714576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 16912449620) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 792714907673067532) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056275651919880) (lf 1135014318951071772) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516139) (lf 783713205037154334) (lf 516139) (lf 516139)) (node (lf 778323) (lf 882786895388696596) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 891790796914212878) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 12080144436) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 138003206242392) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 7969822184643240591382) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e295ac5f90add4ace143827d074d4ac62fc85748ae717e42b952af82ee3e8a956c14908554aae04292a6a553120c2ba52a782de3f6a952c01500420c5c09e52a3915e20aa950d24310c54a7e30d8708a53b0a2425b80d4a5234a4404945358c521a1a298c5350a62169294dd2950d0d4a66343929788524a568f788caa52706f41d35291806e3e8c089927900664a3e0d18138a51b186c3ab528b87ea18dc285840ea513214c43b8428a3f305ec832442787ee109a2a7c3ff08de47e22a6c54d0b26153a943c7350c961892942c50d081d4a0e2ba842f0add4a0632591faa2af0ff48ab527f80a2068c912527d86720c9a93dc85311aa1a0a93cc039006a3c4a93bc6630a4a10aa93ac1bf249549ce45787d886c319dc03d843c86bf0d7c1c98360a4e3012491d51e383b2478a937c75705ce1baa193c1db064d49b60b18019013149ae0ed832f041e481c3445269904e499e47a87e6a4cb14e421e5263803200540ae5261802a057a193c65b00de083a191c32707160c8a5dac5dd085e151a0b2c3b107560eb45da416182ca00840b0525f87a2173c2534761891a13523adc74916d11bae3b0860d0eb51b9e375860b0dcd49763c185b7017615ec35e8277121620ce4758832a4b7136c26980a901f120d64308834a4b31964343525784b20aaa92ac64f0405494e05080d0a4a31cd43ac524f829e0464192837084430f8c1f28220a49b0f841ac524b8226057a924c6090c161c22923c647096e1baa86ed0d921ba1c3486d515385561e148a9524590a62352921c8ff10da10a20f5c1d9007e09bc0f552418e6a244291fc113027948f605080f8a477028406a477d8f121ed23bcc7790c2a1df291cd0b5216e1c34859523783c248d633c8220a4670ff42de842090a30e1c4308850a4630cf4917c917108b23f4422522d87fa1834210522b87fa193c2105229851e0a5c13080d2a44f1ddc3ba83570a91489605080d2a44706540c780d2a4430c1409b521f83c60984018520380ce480a90ec32f041d486e0118624a433199c214c3f708510ad615a8708a42f0fdc039842aa42b2074477c8df11dd484e17183a6a423016409c520f83c219d4312520d917e1f52905c5d909a9482648087d6a40f22fc4655205a3de223a901c3f70852024c43688ff0fa94806232844b1a7147fe71182f71b1947f62898909113323f444c514d8f0645328fdc3fd08f247e6027841ea3ef18943c5873b0b4907be0ec918903dd47d61d783ec8f270ec43c9440d87ea10328f9c03f008e3c028f8c3f7084947be47f886ca3db16442d184baa3d707640f547938f061e4a8f4c07701311e463c18790a3cb1e2c8f251e787ea18b422b840ca3cb1cdc2d251e385ee18bc02181eca3c318b422d868681b3044c09c40d781ae005c06c44a7894e17a28efc18907ae05140db51c7879e471a2bdc3bb0d7a1e5a255c5eb094f0fbc0a0c8b91176217209dc4a70af612aa006c13b00320502002c00d000a127405f47c380b2106a3e0c0130f861f028eec5eb0f56476e8a188b08ffb23f43fe51d98c8210628ebc62f03d5475629b843ca3a7029c15c80f8a3a31dbc2ff8686a39f074c2e081caa39b0bac1d351cb85c60d6a8e4c5c503a1470e0dd91c301f1471e1d883eea38b016409e51c3804e057a8e0c8ff1195469e0c791a6a37f0fcc5b291bd81762d1a8ddc11302c546e61fe81df00b600c2478c6470966108246dc8ff11b51f1e3e388f0a36f206446651b58c9e016c20e51b38376057401380f89033240440c51b18e6a1dea8d7c2f106e146b608a83a6a357044c8d4c05710430c6c09e47cb8f962082056c1950159229646f88a4a34f16941c881b0a34b16f48cbc48d0975202e8cb880aa3471bb416651a183c208828cfc11902b94676089815ca337097c16982cca33303dc1665197922622c28cac0f704be0b32451c8a30bd5464e0f0867b04411f7e47a87de8ff3237c3fc48d991ea23628c8c7350ead463e2de84baa31b2404432489d922622728c5c801116520c648388309147241445948a19176228a3e6c7cd1141462643488af103d461e343913f90ca240446648d78c0e44fc46b48e991d21c5241fc83f11fa24228c2c25f0591460e335869aa303097c36e81f5051d45fe3048776a2fb201c48649118ce21dda474c9111226238a3e7c7cf11d1459e1dc9166a2f70d8c1cd82d0a2f3078c0f283a6a2ef097c1495175892216928b9c789078e1b7c3d151598f0645628adc3cd22b545c642b8801920e20023f8d15f07d51f463e887f0a2df07c41df828ca2db0c0442b883d920e20f28b5c401080616928b4c4fb0a51459e2dd86b50f2d4596171916384be0efc1d35161830e16ec0ce515f920a215a8aec5050b49456e16f833ca2b316ec3ca51578c96107a8aac817117f23fc411485f923a0fac3e9c7d310bd1efe3df88bf0c0d454e3d58919107323ac41c4837922620da8a8c1130061453e0fb8250a29b1c543cb88e5120b241c482514b83120f441f781b9229321548a3c9131015451648d88139176204a8a1c913122145061df828ea27f23fc45f513d87de44ee488891310a944e61e79137875e061c1f780b710ba067c403c7d1100d17be40089070fd50fce1f98bcd01722b8a1f9c0b7017a2c9a1f8c3f306e60fc22f6c5ef0aee17b289ac36b079a0fc2899c49309a5) (ReplayFast.packedGroup 6 0x4d0c7ed5345a2e20fa29a1c31120ca05c4758531987ee4c6295ec31120ca4af47585341a3ca169408d8504a48f0a2492352b583460752188d0291d62136c18892b50a3a14dc29c906f1fb6018c0b7903b267e4ccc99b533f86724cda8e8c65723a14c4e0ed82a30419103e1fa840ea61f076c10748f983b6196c98743119d62416403388f909b619641fb92b50a3a10ac43688ff0faa21d445788d3105640a46e18dc126264bcc836822b2032076c107820d06520a641b88311060e17e40e981bb037a3d9c1d382a324f209f4835872305b54cde1159018a6273f6c758905900ce23e426d865907ee4ad428e842b10ea22bc469882b258e40640ed820f065205a47d18371062e41b431586850e1617e43dc52c7845640a295fc3c3074d4a460ed92f905464b1a47cd03b1d62019c26d865907ee19fc12893130a3a10ac43a886d115e23fc46988f90faa4a447ed853b010641bc0ba92591f4617fc3b792bb065249e495f531389b619fc128903b1d62019c9898083266e214c3ed81751f46492c99ec1bb1ece4aec93ccf1324f24cee07d8092a46b020c0f0835724694ce63ed8853266f21dc26d93358cb210a2999c65b03b6083c416885323a3235447d91d08bfb17f43425331834604da996d1e10d0e412c315906d062e4712992c0ef00614c6e25b86e0a6331484215530b810a10f28aec5bd087a008424685d922b94bce3159258a5b3196494b52658e6a192c97952458fb649143425067810a499226dd06725b2136a955c4cd0b4947e61ff80850a8a10f226dd03b09b64aac03d91f920ca05e4996804b1f4547e683384db255601ec9328fdb23f210fc98c903aa5af016420f52aba0763ac426d92ab2616406481d8eb120ce136c33683ff23f210fc21e851d25ae4cc4836931b20de4754832845d20964c94975531b80ca199498d533189b647e421f90670cda4c2c31f869b264b1ca412551dd8b9a4772985d067046a3ac483384db010e4c2c81d44db89b640a296dc1970395136e26d8eb1048e419a26dd325002a009482c91f9087e419c22392db2095135e26b859509b54cbe31b85110e9d1f8e47f87e291bb23d446e53279f4605a47ed5325a0b24c94993532da3f24cae21f8098a64f47e421f90650886412c22893271d61238637c882d10a62382990d32120754ca60dd815ea64f013c04c5325a3f24c8e21f92b0a64305d47d14849922621241c353139fb64a9e81d929182de3ac28fcd067252247e496c807b1d62021495352eb8cda4baa8fdd1fb209547e683391f925214c461df8324a3f34b648fc52cd8e6a1dd28fcd3132076416475892cd23f14b9629093108ff7214c3fd52cda076017c00a92a7010601f480c8f6702ea3e8c96680fb25763c4a966c66703b64b3404992e50fb241bc457853b10564b4c06c856f065207240b0531187ee199c988931f865a4b4a95fd2bf23394c2603981132612058a98cd31901314c760258098a637487439688c18ede23044165319809605ac7d153178bfe1dba95cc07325714b0e03992c324394a469488eb12626419a98ac3fd083d4c4e1239028a6234a8c21552f18b3616542a3486590ca240403992f0a5a3012404c5291a0ce4b44948530f865a083a983c1bb09aa166c2a3430f87fa01549834305861e0c141d352b9a5724a8c90e530d891a136290ec1db24394b5e197832d25ae41ba985c16f02f63f6c9329064a6071a7435f52d1a5a24164814930b24ca41940bd9302a6173f6c0b79302a5fb068c0e552658cda0ffc93252fb8bea15d2932c47124c94b4697e906f00ce4b4480c92771fb6076c33192fb1e2603ec7b3921910ea22bc41592d3041a0ca414c91b2a4ef0fdc19c927725a64a8e9518874a5f740a497d9302a6130ca496192d2a60f12dc20e5305896a12bc2d25303848a40ea975c64125d54c060dd8160a5ff17742d252fda052091481d91f92052091481d816f02ea3f6c7d1853b25f6492c78981bb01f63d9a97dc16f02ea3f6c95d8fa2a5874b0c41651d587fe19ac23891d4a54f4a9c81d52f98cbe10a297bc1a300a2034a944d28910594b96032832f041e208c47f87d525ca024a97ac4ad0b490d563cd87b286a30d441aa83a69183214c47d48699202230430347c78f8e21a2479c8ff11e54bce18b875ca5e321bc90c52ef80a2068c051827d01a14b2e32092caa5db076c032921d8cca4872975c46d0d354ba61fa803b081d4b9e31e92dea5cb4b348fc52e38a3a4b861948162a5bf1c9434d52cb87fa4b2a96ed28d0dc14b1639a879b0ead4a468339291258a4b6481d52db8c82107a96cc24520514b5e2a28fdaa58b4b148fc5209a4122192967c03b25154b1633683ff08e210f429c85371fb641bc03192cf0fb222bc41592c520324b560ed86650672083a962c66d07fe11c421e85391fb605bc119903aa523419c82c9291258a419a965c05925954b4e0ed8667041d4b16962901925a308bc81452c580ce4b349628092a59f024c966c0330076412c1fe8641259711dc20f52c1806e480a95fc1bb1ecd4a4683292c120b24afc80c8067258a4a42964c66703b60fdc48887790c361474384842b05324b1e43a92a304194b163ed92c390a621dc90c52bf84664afa960c1711fb54afe83292bd82f640ea95dc1a300a2036295cc3f70cc6147c215527ba4f620b295bc0150042)) (q (ReplayFast.packedGroup 6 0x244e32d926a920f014499c49018cb6488247fc65f252123f603992e491ef0eec92e48f5803248b2476c05b245523ae03e91b291bf01f48e148c9889e4bca463c3fd250d23160399276918701cc98f42b58e460ad245dc1d923ad15ee3c1857a833b061c0ce41b5831206d20dcc18903711e663c1879883d307640f441ed83b207b20cfc187033d06860c381a08333061c0cc419b830e066a204c3f50811102e1fa840a88230fd420848b986ce456a0dbc189036d10ae1fb842a841b076c106420b83b6082a3d3c7850f4d1eb63c287ac8f531e143d448af85a64602456c78322cd1e563c18794885b0fdc21647978f061e5a3d5c7850f55218622d9284902b218440a480990c220223f9c8610fe5213645d884c913722ec45c488b9176226a429c8bb11151f2642987c88fc3214c3f047db90a61f6a245c8af09151f1645787c490eb22bc43a488991d6222243fc8eb10fd1fbe47587ee822323f4088487d91fa21f2425c90710951ef648387bc910f241c443484f9226213a420c913108122ae46f88f6912723d444947dd92021f72009c8ff00251cce47687328c0f232430348a9918e181a453c8c50c0d220e46186068b0f22b42c3484f914e161a426c8ab0b0d212e45485868917220c2454387909e0e1a3fac84d070d1ef6425838682231fd408840138f7a004a3e2c7c500251f263e48012a09701b497c503b80e64b4a1b0c3ff06c108860f08220a053077c92a41eb8c6a07aa80cc07324313f6e02191f28f870ff43e14fa387fa47627b3c07f23a5047e0c9811e8e831e2c3a0426983c609a20d8c18f0361080e0ef820288370ff420d442187fa1082355c78d0d5510f61ff843c85df07941774505880614120e3c191038d1e8e3c487a29e270ef48ac441d87fa107220cc3fd083121b633b91f89047021c8c944db87fa46d2212c5c322e50c4603680731eb903a6074905910da01cc96242978cb20fdc94d842481d30c4499380e8841f069c06c40e989b60c44074846f209611cc832843f2032196c14b929523c23e8c465811311fe208c26d865b03b60c4414b8077085e3f6c0af820f037601ac7b340e981d240a481d40e9a0320ffc188829700ee3c4c1b0843d20de19cc83580e91ece026400c93289e270a5c29c906509b6406432d831100ee0264027804b20963e8c3f3c45b252903a6188829700ee01ac151921d104e23d43f38099003201240af8f13036603a28aec65b03b645741074fdb862211bc825847320ca10fc21784db0cb60ca4188829700ee058c08992951f450a5e1888fdb253201e499e903b02d63e8c14b931ca5c70bc40cb800c852f4cf481d8fdb02e64194188847325c601c482c429185220e3414b53478b1a13629a1c7030e554cf6188823125330c4494c933ca67f1c343405029a052090c188533d9fb6406403792e320ca3f6c0b9903aa50b01149425339834604dc01380d0a5c70c44436847325614ab632b915d24f947ee23983ff0a6e0d82836c6a30dc141a60d981d290db0c448fd9065205221b47d18179048640ea436c31110da3f6c03b84db20b247ec832844f258a19640258113255a18ac836813d062e40ec95c92e320de23fc4659068a64706f40ae52ad90da3f6c089831100ee136c82c91fb20ca113c96291c18cb24b8c8e0925881d30274074486d89b641648fd9065089e4b140b6817310da49dc7d1903b0c5618b4837906d24ca412a187c647061d4a66121902890db076c32c83f724b2232c47f882310da4ab4107516587c245928fdd32309b647ec82c865925314cde178813ca58b40649938310905b214c416506989b6113c32c925925e614d4313906d258a41a2971c1db07ee208c436820f25c610aa999c04b23d14cb624884be868b0d141d35327845a40a28fdc31109b6189c31691faa643123425f530b809e4bd603a8098a5af19c43ba52c7a40e1a1295ec6a322654a9e32c9288a52b01148f0913f2509488690e915da40e1a1a758d2970d09370e94a86849b83166c2a848298bc2107e24684d286233ac426d831108be412c1fe846720ca114c82c843f2052370c6e09221254e01643e1841f0c1a1824325906d22ba147429b853920de3f6c32b933f0e5a1dbc47b88df10520c9c99b515da2ba15b2953ceb109b60c44233906508a6416421f92a7255f14e42b952a7a64e3ac2910ceb109b60c4422f904b07fa119c832845320b210fc9108059083e18249538fdb0a724c2a910d3211d6123c6289889791661f66483889686233ac495e901900ca136c95e90190cb64abc1ff92210a3a0c448328eb126923e8c9a18fdb0a7e15142a1808520de4ccc194919d258e412c3ec88f0a58f136c8f087d991a622bc3ec933ca57b4b1c95e528587ea18b494252afa442147418890651d62136c33f9059090e0fdc32c8067085621d445788d302ee3e8c92c91e10c4e412c93cc3fd25ad23c602c84db1b86370434385350c4e41a421088f125e94886188906520523ac426d92bd268e4884837865724f2044c9578085045646ec80c832903b60194107882d10a6235499652af89b64884837831120ca19fc82c84870a3e331a93cceb106224abc8325221a68e4af48148eb11b8637041a693491f46044c8dd8161003e005402f808500fa06f482c8f67267249e40d1922126974acc0685349862241940bb8eb0a68f) (q (ReplayFast.packedGroup 6 0x140918867104e36f4070901725324052070c1db01c21a2c1fa90489b7b3c447848f0f00da196480c88ff0c5a48b48f78f1912020ca44658f1b24d62b4638591588d170274035933901c24124020868a904f10fc0918095012e11e4413817915a23c4478493091df92b4607e809d15a2405c7cc806d0cb210a4925887103664b22568c06b01c236f46df91d9022649d40b1832922ba189c315862920c2417c1078421095a41aa433d039202603847864827a0b6406c0708f148247417480e8f1701c301ac04e80fd203248b4438832924ce05840d980e0800b090c2b98095087e03a4239846f15a20014089924b02c606cc194924f024603f496992c48247048c80e8f1700d6027402080e10fca499c8c68827081a17ec987412382464b847844123813a01047f088670fbe224c05f819703aa178c27a4005800a470c809903f1f3a196c3f3400587ea406c7d28f1520e2076c035803d01fa02747f0886310ce004c3ef81230009470e0bc8f991dfa3e9c32d91c295a340dc82681791f3e044c925816303660ca456852e180d62bda927d24f093a4b4e0358f1715ef18b48ae4ad1a09e4054787806b0cb64c3c07e809d25a51a2e7f08863117e004c987810d25c115ce2b992210ae608d40748af70d1615cc568806900f245cc118822d204e408c0b9902d2056196496884291e1621bc8f7918d11963f8481292812066489e31586869fc301049134b178e6a4b5a568c22d1fa515ce568868b15ee2c5c2b94fa18c6e103a2b9c2491f423f4c7f0901302e615ca7f0d35120453e8698f9026962f091c568cad1162e3d7a600d30f254610aa5c8c14908552c5e5688f6b15ee1a2c0748f551eba2c5c7b2824326a23d8258bc06f00f60d8492e8f711eda1c4448982431ec12b4658b868b15ee2b447e98069205a409c80888ff245a40644629031065247bc81a88cb0ce246c481988c90ae715cc8154ad1962e1a2c57b8fe104861a2c57b80e915a24d8c0248099003e2b4403484d718022e442f081c70ec213541f280d301aa1a9c0d182d90e123e843298671085221dc416935d118623148234b91972205240e581a31f4248b49aed35d20253e867d09038980306cc0a380df26c230029b1c0fd258a3c449a88f0ca6c30b4c0e9919301a946ce194922c9fc3090c0748fd91fbe3f447ea90190cb248b48f788cb236603f478192590a6a18b47f0830f1fad46ce1b58b08962f01ec21e865324ba1a2c57b80e90bfa4d8403d925d087a194c2fe806906c20d7c9688099009e2c5c07e92c51e2e3c3c78d91b31e192c5e58b814915f94d86121807b013201249038ad1962e05240a38afd15a23f8e2f083e3038d17f67ef8fd11fc601ac1518711041a209c45f88dd119617f437c4fa182d63e829afc38906c54d760b58f98a6b7013c320841ca6b31c0c26b468b8ae61a2a99cc65b0cce41728c0c2e3063d1a2e074868b2302091c99c535782e6416a345c68b26ab013c9a9c07b01314d46196922ca69f1364246934d814a034a9a4d0371f3a40fc3f3903ca6830b9408f533d8e3e1a6a99cd02b0892409a950c2e9023d4a6632c806d00824a849134fe59fbe3f547eb8fe51fa218b40358900a36718b4480468ba36601ec8b39299209a115c83846898d1617ec34453278c8e4c8298fc07b22cd4be624880aca5e736f46df85a4a2f70f848bd52e5865a0cbc7f25255893a103257bcaf7046a091c8f480770032058c194815f24aa459c024804f01d2409c9168f5d258a493c58985e10ec1495603b8af722ce47a402780e90ae646ca903c0fd1e152bde8f48049009e00cc00c807701d2058c1948af7240e3dac7b28ef71ec6489c43188bf20763d74910c22d1ebd481e57b80e900ee47a402780490032057c0d98163065248840259207245a4b142f0876124a94b1607e8f0b045a3c2292ac07706524884916806d1626493c116902d0cb210a4438926701c20274785524f9e12127480a52078066417478890491f4203f404e849d244e219c3ef80bf02522c5257bc0e900ee47a402780490032057c0d98163065248841f18033087a21b48b9925d0bc2194c26c848d15ee3dac77b8f6d1ec61c4491391b5a27e49aa57bc0770652488457b80fd1e2e3c2478c8f0f00d64c3c388920724d52bde03b832924422c4c57b924f048646d2927d037093a3c3257bc36506b60b8c57b836d1611488692a92c501fa0274927922120ba115c824524f887a45cc329924f00d64c3c969c8272593499c07052c59e2e115c787529988c211548275295a4d618b402288cd231a103a943d011250e48b47cd9291865246ea943c31107ee3d7c8088f0b03b64064916809d007a21dc19487c9021a058a942d147036d46d67af901120623c2c03591b4a4ef044c93a803124db125426c526b8c5a1a1292ec673087949567b584571ec5493e80e8457202948b680c922ba54640ea913c49d23cd48862258441209d4866323841ca3f305e47d351f382f23e6a8ecd05b02f23e828ebc5930b3613528e9c6412629470e24e80410c5a461c8f351b5813a0a8c0719269041946068c0905b089641c28d9d1b320b6110482651b388aa1124824515b8b12456a8c9c5d90ec14606230844920b945ce33d843ca2cf19b421e515b8b1a13528acc671259141be089924ea0d745ac9a050658cf2489a82cc07d24d9) (ReplayFast.packedGroup 6 0x1362073c573012e001403c846f1ec640ac0738f16823308847a640e787fe078407480e7240e40b48128123023240d432b87e725763e6a091d27720623e6c32a87e681cf19ec1ff80e901ce13142658119024637246e3903f209e47e410790790a162cb2107c20f20d5048e0919025206a195c8f088cd231a3f840d6d2bb1e15046633d84cb098a0d5c91a816305820aec0c9811902361dfc3c583a70b4a06b42fb81d482473c6c7b286572069039e0f092771ec203a47b591a102c6058414c83e5059a009c0d981bf04be136424680d5204a048c43187e301cb039c00480e49ed70d5c78d8f650caa195c8404f658fce3e6a78dcf1b206d3d8e11680049ec347e481f4f5d869205827aac5990b4613527a6c5e1038d3c6e0bc8f9e9e33028c1344681a27e1a0278bcfd302e6408a78ac5e303a53c3e24d91e69e1b406490284f49e13123425c4f03896a108277ec85907e12cae2ad856116553bde1f78dc3a2761eaa6dbc19703a923e603788f8824721847f08efc81c318b495640058ae610fc04a800508fa11d412382492022409c815902326a248b47e9832902c6044c8f94005800a40b42b9800501c210fc6db9011204e2314091922c9b6f10fc2378f5f202201a4812862d255a4574091c123206903862b9800501c10c463889031206a2c5c81940e1849a025421f80e11ebe3f4c808806b0cb6409c80c88ff250e47bc81888cb0d121a1c29a870b0c4e18ac316902f20664094351879b2635038604a8097087e11cc23780e11eaa3d747b48f630cb61f9c7a6811323760dbc09e40e1a02240ac812865b00d618b43f3915d06523f4c8dd8f9a800b15cc21f8243000a038480e903f26a24174121903f08e605cc838428783460032070c005048615cc21f80e11eba3d84037865b11f20cb4415887522ba10fc315862d1ede3d8c940846f1ed24c647b240e1800a090c2b980e901c2404c1888659050e405a2fec4290e22370a188c24320260c4480a862d00d210fc34388cb23de17f421490168bfb090c809828788e60a1a188c479050f05cc80d40e1850e0c44070412386521de2070c243206e18b46dc8db70cb601a404b843f0d0e457495688cd11960ca4823918d117e47bc7f0820d20323c341519039208611cc0918677098a132c070431180d210fc47c832d105621d480c8173062211cc57b904886232bdc826428780d2090c21f846f08f20a1c81c903d118a406447f922d208e47bc82183290ce2232c46491b120890a1e03488f9105621d480c9356800b090c2b9843f01d200147aa8f5d1ed63d8432d82871eca0c447818ef70bfa3d8c3168901245a0ca49449297041a1a2414c8f149e070a1c7b2843f0bfa3d8c4328fe08bfb090c7b082871eca10fc23c8f69236617f46c8c8cb15a347bc80c45fda5723dc4344870b0e2245647b642878cb611cc2378f691ec61f9c8f08f4d119a46347f092bb1ded00161218573087e03a40028fdf1fa23f5432d82870bfa10fc7ec901923de232c91692e5065201ac7ef8ad10d110a1e7ef8fd10cb601ac1218d911b26025c21f847308de3f747f28fd70cee2bdc3f391e106523e34466918d0bfa3f8426284cb1e0603860708867050e1692433c73b0a090a1e0d7813881c3009c08b81150b4a06bc0688287001a46c418f4005848615cc04a8097087e001407088671e1e37246e3905d203a40fc036901911fe4ce4916887720ee0ca4197882d02c6058483d820d004e046c3388f089e1f3c3c80b901500da3c4632c84290c5a4a6a787c0e926723c3c81c9037203218b4916886f23de0ca48c688cb02c649ac01381130e263e74820804505123c5a787c06b1e1e4c3c106921d06520a647884f17881a125c06a4f119e2240648f788cb1e2a49ac3bc90569e2b03a438587130ef241fc14482da9e231de48314f0f905622fc43a88cb20324124316868690cf038400282430ae6025404b843f08f2219c6e48dc720ba407481f907100da4ae480c88ff267248b483d887720ee0ca4338882d02c60584106802702363c2614c915b0bc21d842d280d50d4e0b6438448678486025404b843f01d2219c81c90130cb2406491691ef0652232c0b18027253a36f4820486788f210fc4339017203601b432c842923de232c46486890a6a40843858f09203d219e99c88669b7b18a4389868490cf025421f8867065236f40b1486780d6457498788670c5620ac45f88751196406434490610e163c263cd92469b7b01ac04b843f004e064c08c811b253a219c194832f02c236f480c88ff23de232c34485350e1641fc8ac907c9b7b36fc0de81bf2566034406a81ab095e4bca433c06b22ba4c3c314882b20be21d480c40e1800a090c2b98095012e10fc239846f01c2404c81f903700d618b4091811302c61a2e194915c824740fc32d934881c303a4070907102f24aec7d340e181c2406c0bc92bb1f310386035865b01c241343168af70652058c3438027022623343458fa5231a01148f340e18cb601ac0bc80e115ee048c8f040e181c24a447cf48278b7a12e2345c49709360354144907282470ca4465816302c222fc01381930232044c08d820d1aea0a8c7d485e1098a16940de81ab269503868ae80e10c564152070c65b22ba4c3c3138629117e414446582890d121c2c38890530d461e6c3714005848615cc04a843f01d2)))) (q (q (ReplayFast.packedGroup 6 0x41dc02f806500c2019c8498f8b222644943888f6b220a41ec89581bb20f141ee29c846b22e541e657b8ef502ee05ec7e790e90692467283bcfa515ee3bd40018f47006a024c0809124a0972bdc77a904b20fe05bc8748237219141c6327805b2629412e57b8ef500c63e940018f47225e09b4896862f224a40de01a865502021c4492280929f4b09b48968f0395ee0abc77a45338a6614bc2d2400384da44b457b8ef500060abe2329124800709b48968f0320fe18bc8978655055e000c93988d30d0d0abe57b8ef500be018c0328061201e424c7c581bb247a0abc864400380062bdc77a8093219209b48968f0320fe18bc0018fa5222644bc32a8af71dea449438880ff0d0a3e2c46688cb0102206445f88bb03da09ac17889071f9e05d481e90e9209648f2781c00315ee3bd481b8f8b00c23c0c82ec093209303fc8924f03a06e3e2c78190c8a07b2bdc77a8169209140de0298fa522260ffc0ef8081014200c481b8fcf15ee3bd47418e7f21920a0c91d92530b8a2c7c08d903ca06f43247418e7f0506068c977890706320c2481b83a7201e06f40e54f0395ee3bd4030826d225a44bc3ea88bf0446424c071c2a30985000e7d2911304da44b48978af71dea3a0c73f80010066000c01c803b006e41fc8828fcf224a41747818f8b2192088c84982a301c649a4261506182f643a2781c64f014202048dc81171e062c7a82ecaf71dea03fc82e8f8aa0ab068c0898313026d412e11582990986424a7d2caf71dea019c897826d225a195482a8f8b11fe412c849887511a643241118fa4a0bb068c9298283219141568928af71dea019c897826d225a17f4317907f219208dc82990e88bfb19542fe504f8e224492136c26d2191413602c9156a04311b498a4fd595ee3bd423184591faa44aa58fc4c7255521460d192528b4f2bdc77a8039047e41fa195c2f920e109b612290e904da2bdc77a832b2226449422c8463220a44ac965906720410cae57b8ef508a2111c826426d84da4492150c63b081909b6897822f2126198412290e9047641fc57b8ef5209e3d1c01a90551cfa3a0c73f8e8102024184821905d012605bc7c591130fae1f548078081231a206445f916720c6083498785430a7e131c882829d05420cac2d286410b4e49e47e782f703d207b4136863910a2243c3cc8fa30b862c7a838c63903d9418621f8af71dea413c7a3803520aa44bc08080930fae463483190612209418e31d9254a0c311b4889905f8cbe417601a81012405416e24786aaa0af0b8c1ae505595ee3bd4032822f2125413e57b8ef5224a0914874904f225e08bc8498af71dea08ec83f8039048a43a489290431f16414e57b8ef502de05d48078fcf20a306ec97e504f88b2118c826c175220a44ac9658fcea09306ec8075047853203e2822c05523a5410e330806501fe0a8c049920d041941060bb912aa07f05ec895503d82d2403a81cc459224940de57b8ef502de05a487483131f9d4086807816b1f9d407e340840ca03b011417b81eca02f011c22281ed236e496280ac3bf22ed404e023863b20260bdc43587cb03d92bde57b90c8a02714342074fe580ea4b427efc521089210aa7e8c66926793ea602680989f4f01341484af79fa23ea457b8fcf048e090c11c912d21d241fc32d91e3236e3e9a7eec1ed20fd3ea67d491249fb317749864fa9887e091c896844b08ae444c9aa910495ef3ea4889807b15ee44ac239931c9fab4b2c8824fa99f523e2c036822d21263f5498e824300ee091c11c90e9201e44b483f862f1fae112c8924fd7865a45727eacaf7225611e4882847d225a3ea47c5806d087e3c4257bc04b1f523e2c7ea900f00ee044c57b911300da026421f8247045a08e4896909320fe18bc8e04af78aa601dc7d4822d0132424c123843f08de2bdc8964fd5848605cc8744fa9848e44b47ea91051f52115c8924fa99faa3ea48824fd5848e44b47ea822d21264c2c21f846f222636447d34fd58cb63f4611690929f53091c116912d21263ea432d8f471f4e23348c68fe122493ea602491251f5208b411c909320fe196c7ea910508ae3f427eac075265618bc32d80750d0a232c568911308de02627e8c0470c5e1a14466918d103210348f5849704d649c27d4d0c90e2244bc1169093099e444c225901910ea234c32d8fa784723e9683f862f0d0d2bde04b910522563e2c864806b0c5a196c12190e915ee1f9c343832d1f9e23348078819022608e483f8f9f808e4cdc0f64f6f86923dbc41144c38cb60832179c7d70faa206445f81ed23d6083498783b305e609641ea87bd10860cf225ec4bd0b1a130a7cec6d70e553e668cb848d0b12134a7c6c2c30cea46827b8c031029e03e27b7c21101ee05827b5d1b51fc13d8e1f1835c8ae7140c39e811e86230bc400640e780e24c62002c0e724420012073c005046a3d8c2b9843f01ce0c4423c8f6b20593db62f4884b11653dae0368f1120490c467b180e700da03a42118573087e11fc0278311240e40b432c842923de232c6de902f0c8e3d9625b842086233d8c188902c9ec3044c8e243119ec640ac07480e700da15cc21f8659085247bc4658f630d122324188851f16653c6e21184d69b8f1c4481847e383460c8a073c57301ce11cc002822d204d039e00282311ec6039c813420f84ce1892091c5930b36) (ReplayFast.packedGroup 6 0x47ce36984b8a3b347942825039a0721e5a89dc3eb22761ea28e1c837054946de12c88f6a36b140408f50e988761d82484d0e9121146ce1ef85d50f5546c635b8cbca34742743cd909e8f33125405641a1877206843a48809121e1e628cbc615253d45662db8796a2a30d24041919ca263036c8d1483b902620ea897c64d0c921e8a896c42309b944ae12c82768f331af42db8798a24b022c128457b8b6e15ea889c6ed0f5544162bf8516a1d3226428b50c9843a4932849c7c5115141fe36886c50c4941f61e987a8a0f313a438a5061876e1d243ca4529914214a2786c8e90e2a160478688e4a0ab07c4172831ca0a707c418e50498de21eaa820c595097d40f63239314a073213448650218ec6050c1af4217842e0d62807d15f0f2d3fa62cd84be9fbb48bc3d44301876e0c043ca4fd5908a203a7e7d1430f553e860f8831e9f1b10e43124f8b82420c8a7a3c6f111d323a43d54f0d910e12a2781c3df0f523bd68a281b89d6b47943ae483f824e0672180c83f06013aa61928ea387360a3a740c76d0f5139fe73f84a483430ecc2d880bd025e068273fc88910092286450891a90a7214c4864af784220b1a410c7ef10210d161f0834505a1169e2d3882100e601c475148218b4e3ad40378ea88b4f018c03280671fd10a7e23a931e813b011c19591892515017e03e91508007169c04e8af71dea000c0198039007641fc88286432629000e001805f099e444c57b8ef5224a113414f45a7887e0a7c04e882108ee44ac57b8ef50b4e418273ec667041930063ae875705c64afa410c43f15ee3bd4882803b053f432404e824521d2017c117909300062bdc77a84cf224a444c33392030202414c7a3409d80be000c04e829e8faf2084101409d95ee3bd489684530fae027483f47f580fe3e3209fc3c5027d0276864805f15ee3bd411b822321d2424c0b78175201e3f3c03e809c8faf017c57b81e70fae01fc128824f0006017c15b807d201e2bdc77a816902e23f3c89592a50e4617e416d81d50f760f140d387a28faf2bdc77a912d0fae444c229865900ce18bc01c805f0006480c214912510de040440c8f47219222ec0f680a1056e09ac17880f9120e40f47e747d780be133c00143118cb60194261930f05be0f5415588390fe90abe274907c853f133c889426d8a223e8204ec1130cce2bdc77a806500be06ec994919d0a3a0ca4600405f813a0a7c57b8ef51f160184136910500760abc04987d5117e39fc8498311261e0ca473e912d0c5a0dc404e829f15ee3bd47c5806104da441401d82af01261f5c40c805f05e20c4c7ee4e7da192091404e47dd85e207b2188c09d1cfe424c32d907922590bce32d91e0813b43a4179829f15ee3bd47c5806104da441401d82af01261f5c3ee805f032e068c7a3809d017e127489242f3853e2bdc77a8f8b00c209b4882803b055e024c3eb881900be0bcc02b907f0c760c440f642f395ee3bd402f816f01b2403a157cf0d1f150a7e136910515ee40e477a426d80be39fc8498af71dea3e2c0308e7d1d0209b4179912b259644b4781907f00720a7c1578f0d95ee412477a429f8c5e00e432d80610fae1f5440c88bf117607b4261930f05be0ecc14d829f105f212441782769e0739fc849805f00b20bcc895826d1e8e2bdc77a8f8b0c9e23b48279315092e444c21f912501fe3c342f192b485e7017c7c58af71dea3c0c896912501fe3f541794f0395ee3bd47c5846720920bce179826d1e8e017c02c8af71dea3e2c030809302e205ec01c900f21d2415483f4821819e0032179ce7f21262bdc77a8f8b00c21f5493988bf11a64084896865b08ce0bcc98790c91e06208487450218faa47bc02f80591cfe424c32091251faa4064810911285e749cc4698e7f21262bdc77a865b08ce1a1a136c2f3225a017c02c826d22ae44c43158af71dea3e2c07d809d006a018498a841b0c9e125c83f90410fae0abe1578092a0832bdc77a80350fba206405f92e303d909b673f909315ee3bd4179912d0cb63e2c21f826d0faa22fc030930f24e6234c410904121d1208673f90930cb6017c02c832d201e1a1c089862f0c5641fc4109130a08339fc8498af71dea3e2c179912d0cb609b4864927311a63c0c34342f39f162bdc77a80fb006a017c73f9093259644ac17991130cce114490142f380be190402c902080bf2bdc77a8fcf00be3f3c57b8ef505e64102840d1af03d90bce57b8ef51f164124179507d90ca1032179caf71dea05a41794f038c5e41f2179cf8b20f244b48648af71dea00dc0308e7f21263c0c04983650cb64b0488980031cfa3a0480780850a72497423591050c5a0bcc83ec23720fd41e612290c89f3f18ec7cf5077874e1ce639c82eea0bb015420d504f88d64c5273fce7f219140fe32584209ed74a0c2444e8384d20e9a354c6a904d139fe73f822f225939fe7c58af71dea39fc1578af71dea0184111907f0072417273fce7f044641fa73fc00315ee3bd47c580610c5e00e43eb881903da0bc411590e9065644c48f18fcf1ed6444c7418e7f0996131481f86eb0f3a169429991e52097045c2824f6b8faa47bc57b8f6b1de93e9630d860b0eb93dae229933484db00d4030933a80bf05d48744003800649cc4698fa504da44b4897904f0d11000e825900f1f4a000c7a3912f04da44b432a8af71dea)) (q (ReplayFast.packedGroup 6 0xcfe1a0837d067d130e03284c2a40718b434092ce9f3f20647cf51ed80b210828e8c629267d4626320854ea2a3051c0a48b869c13064c0ca8e08a0cf14dc3bc505f8c8a4b72725c0730bf9391611b83209c6b4b1c106416780fa059a714ce351c96391422a8e289c6b417c71a84491c5d417e22184411cb5407631d8047203923fe03988fea08f011c31d91eaa06f009490d501d881a46248f54f6590ee0ca4416903a9e07133c1634e118c764072706c12d02522b12704c1df00a600c2702c64700aa3d92700d297244d37f609681ec9beb18b42064df18d461c7438448a391461e5a3e3c7c7265d23f603a88fc9bdb45548f54dd3832606540f080870061365e02a84b89af317540dc4d698c521a126a8c5bb077a1e5a696d14907d92be6232862f206d2b6e419885a87e70fcc566496d831e06440e548fd80f61352431c44d20bd218622888fc903f0ffc26947d596262b2405e8ada839f063c0c881ce8b33175478142cf80ae0b3a23bc61b0dd10e5e033842a80c71a8c907400980c60e5c6f6847700120e5c2cc859f83be078412645998012380403183971bda2be42cc85530326065401883fd07fe11fc0048e0100c60e5c6f68af901321666027804d009637c46d990131af10e5e03180091c02064c0c8839702be05741948349069a374c708859912da1f548ae863300ca2334696918d103d16662cf85530b32151c1ff8e110cb614740c9819503222be401881df1b6618bc8ae91d100d620b46b4904704150e5e0318d9710c20e5c4314af988c237e2430c86100c525b6233845b1a5a013c6f848619b2e2184025886382da35e2430cd9702e234b240fc04f009637c44308d788fab18b43178df100b636ca319c6570d0d018e0318dfc872f064c0c7813880c7063c0c885f9039d00266a880090b46064c2c8819500c60e5c01883fd07fe37c46fa8df9097612742208a470c6637f423e8d2d020224e2319c3fd1be2187431e87250dc21e6c706850b14c511de0bd8d2c872f0e5c6fe838f0742077c146861f00c6002431e85a30b2211dc25d87250dc911de23b9314872f35440ef8db3007e0e3c1d0828d0c3e078403180090c7a18cc21f86990dca37e48f692d308f637d46968067072e04043ea80928c67077c1c783a1051a187c31e87250dca4c548f6439783c2374c03986670326064445f91ef01ce10ac6cb851d02ce0306194903a80c70304004863d0b460e841c78591072e1c6c35180631a5a0134146896c80c70e5c004863d0d461c6c03180c1011637f46f88d511bf247b440f8af8872f018c6fe80c11be235441cb8d2d1bf218cc40fc10108ba00cc0c880571b66418c43587db012605ec0b880651bda365c8a88dd28c6705dc6bc4397818237c4025804d103e3542031c0c11be200cc6a883a1072e018c32986690cde19b41648df50c6634b4026804b103f37e48f6849d10c518ce319920280c703046f88033001235441d0838f103e012c02b8d2d051a36cc7028e091bf2040422c905f20c637d443590670fb6365c03180929c0b18f42d185910e361a8c4b6c4bb0dc9207e06080090c7a25b438d86a3103e11f48f68af980ba07cc372496d9af203046f88d511c1225b40268d2d1bf2116482f931b1be925b606080090c7a017423e869b0e4a0022431cdb31af20e841c78397073a06540c8823504920b246f6831d01f20bdc6b480fd15f10306004863d009e0164431847701824b7a40fc63d0e361a6a060cd791a5a0644329866f0cda374c6fa806502d2365c060851d24c60ca481d87df905621d42164633832a064407d92e08183064c0c8815e801325b47028d510c6637c4431805b1b6609bc0278d2d006607ac40d881f0fbe49cc98f8e011bf2127c08084650182002404953298e1a1a0a98fc4770b46164425f8fa2a637419c0b48d9690c701646bc804f263e34b2319cd511c0a25b431984a1263609bc6d9804d00ae34b46bc8863263f05dc6fe4863809a34b4019931f081a218c45f80571af201346968193032205a40ba8d971bda498c0af8225065214e46e9903b1be94c7e22c8df8a63716442d184050982354470284a1071e0e841498bcca633128422f840ca49f173c927530b87fe1372984c195032203e2970c0f91ad125b61c783a10526168c2c88e051aa225b425f8db304de4b8424f8df892db3544702838f07420a4c2d18193031e16440ca81df237200c42608df1094226e44b680b71271490e21f9242a5df1a6424152e387a20fb2970c193032a26dc4dc8030a5a711bc236824ea407111c90152cb817a067a964c55f16394b1636186cf0c494b0620183ff0a914afe21780f726b14ad61e6833b25670fb442288588d4f1e3435385a4a55b078c0f082c6a55705440ab8030a54b15d42a642cf86360b3a94fc26505994a761fe840109714a6e36686c10c494a663a987550c49329e2e585cd194d4a4630a86090eb94a2624692670971462e2d79247231617a2943d18b0bd549de2f6810724eb1fcc45e52698362413425e52678c96413498a9255819606c22cac59b0b2a152a927c1b904f3202c2f4427584f20ddc13a522f85ae48ba6e0c5dd1b821372923c3b9016e067a922d0f51dc6111c884522f84220b2a81cc7832071488629984d4a41b13ec293451789f6156428b51f9875a44aa167c64d04050b2e16783950595) (q (ReplayFast.packedGroup 6 0x19d4384540b8ec6050ca0554978172066aa4ac0c30159524e1de92dea9231bb48d953c7a78e203a8b0c3bd22c1523e21884d6a91b41fc3558624a9171234a3e540987be1754a0491b2a9130b9c3bb5487888a3b5aa2fc3df28bd52161718358a65f0ef42dd932e9df34f647a64e919d223be40808f78a9071c7c26b4e8b9d223a2c07e8ebea90301dc0ae547f8d1e1892a3ec42f28f7177426953c38bba4f0aa3cc3a70b4202b2a3bc66b0eed51d600b80f8a8e74ce42f78102a8e3204c48d936e8297174c1ef8e8102965022a37c3db28a50c2618483a6a8db4f6417283a6a8d72434403936ca8d30efc0fe81350639519e099813527b1516e064945aa8cb01dc0b15463908a0cfaa30c0490519517e12f82c7230a036c3769145a28a35e2a2ec01902c5516e1df81a301864f3c18e5459887e1a1aa2bc255049a01e491b545582420c92a29c6f126ba45168a291b2842f055410b42af8c76011c15754518c760abaa27c7630dda1e9aa26d3a1121d512e2e89048a893158c0c2544785aa097c8cc53818da24e028ccc3e523315116064828ca2d315648b4433d828a0cf2a21c0cf284951062b18cf8a87f17548ef543d8b6e127c3cb543b819e17149905439a3ae1522a1bc3e104be0efc0f8836f04220a3c8c2871b04994df61e6937ca86b48543a7543385ca044c18e543187360c92a17c3b10f2950b642a83f0a3331c0c8cc540f8dda503aa15d34503314ff636a93fca853170c99054278bba45ca9fad3f504e150960f882d90521508e1d783cf0b6a4f840ce54218dae0a42a0fd1f9075a20c4a03541d8f464a64133c2670d554f0e9e18548a83710bc2405419a7c24b7aa0bc05501a11e763ce916b253150560fb831ca827079c18f5411875e4b7aa07c0db2619503621784d6a8174dbca04d145036d50162f087032809501e42b83eea80b03dc986540383ca4f3a898d1b3226235e29dbc4a1219541062c49040a6bb17549db42a7a6ba0a9a3e8c7d102114f2606793c8a8034f848b053d981e64f629ffc5bb0f2d4ff616c933aa7f70f6c0dc532581ea4c929fcc19305ca458a9f9c5bb077a4fcc0ce53d381e24f4a9fbc1f104a1495609a9254a7eb079c18e53a781be0f6c9d353f3a2fa3c4a9f8d1f927df20cc4025389877e09fc9c441ff877e1b440ff8294a3870f3c8e38259238621529f6c55919f14fae16c872aa7d31d5c19053e7826604d401853e586d6320a9f1d14903694f868b883eea7bf45241f753dda29206e294ac51125294f6e28285a4a7b303b401853d787360e341d0820ea7ab0e6c1c6831ea7a703ac018530b88024c2a9e8c2e70e811f1e3e3826c8d57124c35553cf85ca00c29e6c3bf22c645e49e5c2e70c494c7e1dd85bb263e4e429e4c5c503614f1e3fe8182a78b084c07882ca8fa31f4442e477b8e761dea9e1c59b09a54f0613282d0a77f0154244420fa2f2083c1d353bda2e20fc29ddcfd5067d4ee617383a6a76f037c0dc53b585ce0c9240dc8d91035207e200881e86070efc18153b39a5a477a9d8d16b243d4ebe0138162a2ab45540f653ad814e09a2181c28f06060e9a9d5c74f11de229a46ac26320b51f8634387e111a94ea634c82d70e554e9e2e981b8a74b1bb438a53a3878a033c14948f7876215ec47b890f06fe4e863e983eea73f0f8c1d3539d85b207c499d831ca737098c355539986ca0fc29cbc14b0ba606da9cac3bf03e20b6475451598d6645629c9c1f904a94e462dd9246a71f097c8a0538d915a16ec8be9246a7170c2414a538983460c729c3c6fb0dfe18927b1c2e31ec54e160f88254a707177426c5381877e0b540ff825f051d4dfe217854c8dfb1bf43808624a6fb0dac1f452698b8a49a27a3c3dd1e8d0abe27782ae8faf01443eb51dd8f0a47721a0c4450681480e23392029c97112c72543558e4e0d526b4c65b1ad117f622585fca02f18ec80b4f11888a3c42933c64b24cd41261ee9048a64f123499351d18caa4742831c62b0c6520fe1da883e9f430efc7d04fdf80e23f7a071c06501c51e1e01f90628223062c08847338f0e1cca245c3f909154dee1dc92caa6df17549b74e8187b23a029bcc5d926194ce61de9338a6ef16f499042a1808e0a826f8c6711be139f60398e7ca0c316cc83052cf88ba4b3a136c04504d9492e03b924aa09f0164827507b810a41ea9b3c5e126cd4a5e3249296a3db192c8f64dd387fe374a9adc47b26b545ce0439172a053016c814537587be451c8a185d526de06dc3b181430a954dce2d584e50bd54b2e2dc92caa6e3243c3e991c6a6df0f7c3d4536d8b6604a41de819ca49b08449264e818ba23a029b5c3ad07d1499e20c85c524cd4da62da9246a5bf16e496f536787ca03dc0e353658cee14f421e53638b9a17a2993d32709754d869b086250f160b9c8b15361842a1c048c24fe382b23f8a9aed1430f561e9c2c2833510914d660dc882102114d5e2e98147036d4d462ad85eca69712342e186df097d4d262f4933fa3b61ea257bc3e115ed4cf60a085eaa6770e6c1c581f1051d3a8e1df8ea3063d4ce62dd819ea66f4b7425f532f833e4c7e404890f0f2d4c6e03f9236a5bb4b7426c52e180b240f296fc0b9033d4b7691e808109a54b1e0f882d904a94a5e029828b0405486e25684b30b490d0632c862d24b200ec46688cb231a47bc2078559072d) (ReplayFast.packedGroup 6 0x1d0295ac2df06ce4ad2a7ec78b05da0e9a898d147228644c2180c7490b6604b418054fb85a6097c07b8af68f5b17443d654f9885e121aa0cc3af283104be097917d20c153de1b69345107d1d163a28868a9eb07cc0668290a9e7012406954f18c121c22918c14924610ab6174835c82fb0ab442a40fb81f605f2168d147228635e48d980db05a1529604581e729490b4637682d0a9df1cd43bb54ed8cda1892a5dc5c30da64c829f7c5c30da61234a5d52cb89f61452895d12b27de4b2aa6fc73525221dda8bdc21122f552d657b839b24995176a6f880286170f349b542bd857a0c2a959c8411092095c9b380f702860b1c102833aa4630f643b692311d010ab68a38d7885530ab41bf82a891734acc45c43b58b7620fa097c3b50b6a04bc0ce53f5879a0fb2898c3df22614f96a49917d22b14e5e1eb9396a78b18fc3ac4e8b87623916a5a83e89a2b014c028831c8ea3320c68a876d1a091d363a885ff0e9909ce1d682728b23391419241c383861ee2153d4e928ba03520e1c1d5031e1ed41e18789054e074c1f291790b8e164416b94ed29921e8c36686c10e3a4f140e18e8b036204d409993e50c424fd2745c18f034653ba0e1c3e5031e0e6c17282cd1d1600740e154ef874e0c9413281f701a953b63da82a703aa063c3c481d30b8e1d4c3aa93f4a9d71a6412a53f58bc245ac16b83e523324fd410a93d68387070c8b593d2a9d3007c00a80d4a9cf00ac00e80d0a9cb17541ef81b69af30f7c6bc468d8d1a10c42415441a882332a429c13b10a615eaa59c3ed229250faa55c70326194f0630b8671278200c2a3cc265018a4be2a33c0d503613e2e3a18f8aa87310bca0ac5dd28714fd607b93f4a8271bb406d82caa7eb1c0c16553e580624f4c1329478a1930554864485f90be1eaa9dcc2650f3149560f181e105913f563248e069deb3f5419d4e91a3660f7c2ea8ef48983192c2604e8b8782063c35482c9042a1892674c6490dc5321610a82ca8f5b1db43d64bdf8e0a1c1c31247bfa95e0b2a399c155029e00c2354c78b277113f6028805306450c2e05386a8854f0c2c1b782a685c33a2c74880fb01fe3c9a153c7b918362f7c64287b503aa171c1e18ca919d22f7c60d8c8506160d943da81d524aa32a49b5885710620eb412c85c707860bc43a18317036202bca0f827103b218d401c81ed102e34549b588550fa60eb412c8c830f0a0a9c37986f5153a33e43df84fd0ece0b84399525597be306c64287b503aa171c1e187b919524954674c7a329921ab4674941ea4ab2f7c60d8c8506160d943da859103aa074c654936b10b61fbc42a83ad04b2171c0c783c3062e06c405781031a2a1e242f0916b19061e1406d87550ea6450c74082a70dda4c3426c849501aa006c7c68d04a34717141e09254a24b1cd48bf87568617074c0ea87b50b8e1e241e0818f18362f7c18591250f461ab465483cf075a538c56d9412a24b07540c783c10f6a1e240e9830b05c6306c2e3859117be096465483cf075a538c42b883127ea06c409a8133042e0f8c8bc83a70bc245ac01891251df202ac83551258bc20f8c8bc94b329564f646f5c5010b491f8e1e0813528290c2e60d81d507821ed45ef82590f72321465483ad29c64f9442b830b29921f8c674c0bb19d10c2e68a8c830f7216440ea87b50b8e074c60d8bdf04b2321465483ad27ca538c42b87851bd61c8c39487550ea6216c3f7883110aa20dc8a18e8104b20f0454f8a9b1a0a17847c680db054a0814185946703610c2e05793f502060c2c8924deb8e8620c42e383c11bd6468c3de82dd27ea06c479182cf04de408aa09c2e32825538e1d683eea9c3203ca6fc7fd030153768f287568fc720c413881e70fc60c8c0d18d56a9b71d0c09085169f1b136426b84931f1953662e8876d1d02156427d81490a51535e18e864d064106fe0df906aa9ab0f8c1ad54d18bc2135c26981c12955504e1f194d08fc720c41e0941304e235540f387e2a9a702140b153f5878202bc0d193f4a953123426c86fb2951085e1f18216a73f0b8c9cf54139062504c3de4387870e4d72a68c31f074e079c12b8272a7fb12349fe438790260e1aa67c80f0ffa05f2410c8210205533608b8138a993170ca6454cb90ae424aa64c6d30f45531e0138138a98b246c4099356a9874fbc13b54c18d321222153c3dd106e0a9a849c3d307dd08261048207212552fe03e815c97bf16445ef54bd84b209c2a09c2dd282609c2a5dd321097252e602a9252a96f0fbc8b8949ea96b457c78942a189360a82882c7ff1006450c44c91050f5552ce2ef8159038d52c633b8776990b0f541ee8c84a95f19e43bb54ad900e246aa39c0b728e552ae2d080a909263a0aa54c4d90dfe189496293fd8c9612e22c8c7b5077e07542e385910f464e2636a87b88b231ee43da81d50b8e063c0f88789077e1b549fe82d9284a0a3c06480c3072a078c654938906ca0dbc18b81d307e221548a18c830b2234547408d05255646d477c538983e21ed436a83bf05b20a3ca1293fd27120752a53c25f05a60a3a786c4e907ba1bc478654a58cfe09422f7c5ef0215527e2da949ea947036c08353b1837e05540a793b0a94316d41d7949f825206722c8c5e122d50c0e3c483bf06060a3c2c883150f4552760a19366a9370efc0fe9444a8c30efc0fe9460a933))))) (q (q (q (ReplayFast.packedGroup 6 0x55563958fa329a113f627e923aaa7b18fc321831ea9a342c485295571d823ca424e810116251dee2f184cd06de1ed43be8b2b0e4e1ca416b822b046e0f0c1b285e30aea036c17881cf03aa074c0dd85c70bc203b407981c122d61e8c8bc93e725120c1c0d894d1015e48ec3bd803322aa5554a9e8d14a2ab54ec84880e9223a401488a927d0c5e4552a9dd5832a7613b465d533d87e2173499e4b2b8bc61ed41e1877d099a15d40e781d503a606ec2e385e101da03cc0e0916b22f24f9c59584d30b361524abe95469657178c0ea87b50786171c0e980f30efa073c0e0917901da17848b593e7036206ec2668575098e5644a8f91a32a8e2cacaccd59909ce13b465ac5611969560eac18b1cab333ecc0bb8ebeab1f1c948e984b8a3b31ed41e185c723b20064099958eab23171c0c7808122ce2c7c3958615022e0064ac844cd8bc61a6426682d92af555a61d883ad16f53f760fb805906453dae3b68ca486873f741a1468da292538a266c5e31ed61ed41e18727099a16243d187550d32121c241856f28fa12343468420aacf17341e984a6993b0f4ca264c5d8ac23282266c5e325061332445cbe718422cfc89c8b74899b3dac34c8489080a10bc04084cd098e0ffc16b87270bc61ed41e181d503a64764ac385c701da070400c82e5026613e43d1874311160c74ab48c9d0b52340463c83d918ba24743e98c9f29c62f4a847cfff21c20ce48474c9daa8632742e685e9116222cc8a187d90a26317463c4c9daa86340428987d9116617a42e58d0e9117550c1b2836f111616a46808c7918ba24743e983f1193d31767408cf49117222c2e685e9116222cc45e91430fb21f4c28983f1193a3a0462e488baace17a42e58ca719ee0fc4289888b10b9559e45988bd0fb21f4c28983f119413dae34c8f6b09061cac2f187b50d1a1b327b5c5e30d321cac26384cd085e559c3da86cd1ed5565e2d785ab0b522d82ab3c96d03ee095412795670f6a01641e1879f0f364f6c19255958b5616a4531559394fa1554548557b8e561b543da468d8d1a0752a9fce8d1dca1284766541d803600749e5c3c30d274a643d1468d803600742c4818f078204d40d880c900aa1a3424187250d264f2ca0e87b4a797006c00e957b0bc2534489993ca8b131624a9f53498b9a4d22754c5c309710c0e00d81fd0606098c94c8ea8a7b70b949ed44778c1a11da366c6cd0da610829edc39f05ce4f6aac8c5c70daa1b4cac7d23b03610c861e0940306420c7c0ef93e6ab1b171425c558b8bc61ed28ecc18f0f6a561c2e391d90f4556267708fc502ea435aac3c18f0f6a1df42e385a4ab0b077c0f08250aaeb077caba558389be2c9aac0c1f700b955fe1e883eeaafb156c2b28cc6aaf7005c00a80f8aaf3191c39553b7a76e436aabbcc9917824dec5ac455f94a6157c53e557583c2092aab9d107222a114c7704ea9877e3aa23bdcb1f0cee14f43bd55718c8e1062ab7d1e5064155b61c98389064909e62e78279036d51b61e893dc823f06ec08f427b83220efc8bc827b03fa51b2ab5c64b0ead55a60ef82231ee25212ab3c2310ade1222a16d1472859185621e86150a0950c69148291051e0144a18453d8a7a2c7aab2c5610aca3302ab1c5e303a955861d683b11395557e2d6942ea79f451c8ef52c98782063c8bc93cf074d49be44d85ea96572cac2178d15a5922cb227ecd1509fa49bc322863f0e5542f615190bcaabb18543048756aab71b5ca1d544d87625134a1755598ac22e72aabd0b11d82116485250bba1763ca4137902aaaab327c2af8c92aaa7158464f555187b6493a5ffc4ed09ce2ffaaa7c0bb24ed337e2d685ab0b52337aaa6c1b10062162c08f44dd8b361372aa5d5411d8205d47da554986421cd49f455479fea3b040b48fb4aa8b226c2f655438ab6158467a5541a1363ae40bb8fac95cb0eb41d88ae4aa7f163426947d18fa20fc2a9ec3f110b61fbc08394d789da139c65d53e9a9ae4fa2a9dc4e724ed4ebe00f93ae85370f6c0c4829aaa0f4dec9ffd17129c54ace1f292b2a25702f435b912a87af0ef4400890526724ffc05795068537451c4208849036a0a6c19d433d87ae0cf2a9cc6ad28751d663268758aa6b5424a9a8624a8eb01d4a3a80989eef14847bb4167aa6e059aa22c1f3288922e61e688b8a44b01249125537804e008407c5535a06e00ac07c5533899e11fa9e4c3c5279154c605c85ef25bd467e041919e8f5b0f643d6552f81be4d629aec3dd26b954560259514a99f0f642ea8145299e06daa96c85529c554ae2bb9112aa5305649b3552782ae10ec044552587560fbaa91c3b10f2d548627f85a4a1d317740c785c5091a4c8406580c52556547c1cc85a50a024f648748030a9d353a4968551f8bbe063c77c81a30a02047c1cf85a4a3ef19dc8fb551d89c6042aa8dc12d0a2d0cf640788450679546612c83b30f79545e36b93a2867b0b7c1b4833caa2b008409e5513802e009c09e5511819206c2a05c3e104220f7c2ea924d28160d6a2bec57d0f2d20fe1b693bd107d543e1e383a691730d9c45c550d8c961d72a3fc69528fd542e14686a30c921b82a84c029004603e2a83c6ad05214f961de93e4a5674fd49598854aa0b1cfc28082eea9670f7ca59550385a608441f0945ea68f16249a3550185a608441f0918490bf0f4c42f54ff8a06) (ReplayFast.packedGroup 6 0x2c962e6926f20f92c6e65c8b1b09be2c9265cc4ed09ce32e2589c5cd267d07be0f7841089d713ac2788b128e9b48543a6557d8b8206c2918c2df246105f60be83f0aaab0ec435a900f29c5554638a87cf116d5516aa2885ca3b746cc8ed85ec921341843a4890884f709ec26b54ff87ba4d22a4bc5b9292d50de16a9436a77303bc9dc470585da53fa133c70504cd470603991c0a0730ec481c52218bba48827b8c07d1ee1228e2d688a2a8070f049f3940306494aa694192a897e30f645f8530b875e4c2aa7ec19329f9523ea4789eb2aa226a2a47d48d07be0f744c4548d8b9a55f42f454678a721e725fac3d3079e0f345fa541d8c2e18649f353fb9d9e115c77453d1863e413418e50bd9ef642f484453b58cee1dfa985d345033d04662f1811903a54ab62cb84d4a46b45f42bd522987a24d5a8fac3d123e9455606f93fa9d6f168426c4bff8bba152226ec59309b91e76042843c8d27007c00a80d08ad719ec312430380aa107213dd383087904662b581190bc609ec1818723077e1c74a1886fb0dfe17840c8877d0f6a3adc201d28322b50c0e181856b0e4604641df871d28621bec37f85e10322178c3be87b522aa3adc3ce85c703e248a2181c56b0e3e1c8c2f181190e3a1bfc37d8489090e131418185e103220efca18877d0f6a3adc3ce85c30d250c0e1df94310bc21ed420183028d9b1894131948c8b1b55342c6456b84f615ac26b458d9d9e5554774456b823206442f085e30efa1ed413d84d909261b542c6914f05b21b541df872b286219b43ce42a78c1210f208cc5e304f60a9c2b5871d0bc213642cd930b09ae1ed43cd86cd03c219ec0438119253621b49e846cd8d9a0a9c393872504a51b3613d85e1054e1c742f1856b09b212542c684d70e4e1c943da879b2ac60f0c2f0930d26161b348cc82cb07ca4ab41cd8225010e4f9c19246cda7fa093c18981f728cd15ae38e85e109b2124c986930b0e4a523c2b584890e3a4a0c26b456b8c8e1ba43cd83c30d9a23b400d8059276a4a6a153c27b0bc248d439184d9092616842c6930b0e522ffc0c885e30f6a453c3aa8753054e56143ce8f8d291e15aa153c27b0bc248d4391930d17fe1ca42f182a703a9453e1e187a2854f178426c8495092616842c684d7261606441e087b50f461d543a9941d229e4d9c1f2886d010a45e49f38f8d036245cc8e582a6a29f0f049fe8251229e0c6ca33541d8912523ca0e8420a4df49bc48d533fa67e17aaabecfcf1161555e2e6907caa3f125426a545b87260e2418f53fd90463f8c8b953938b9a0f4c1d684aaa46b2ffc13d85e32aea4ff438f87030dfe1bec12993930bc206443da877d0f3a3adc2c5915b07fe021c9078119246a4f429fecbff2aea17840c8827b0bc6136426b872b0b1a1684249866d0f6a3ade1e18eb6a2ab0f0c37d86ff091a170ca648ea927fa507498a4eb78f3a1e8a5ffcbff2ac53a8e2e683d309552ffe1e085e1032209ec17885e30f6a1df42e387a322d61d543a98317062a06c40578ea30e461ca498684d909ae4fbc2498495250608ac06a801b0066507402a8f8d291e19dcaa182d706de534c8aa8bff163a560ca2d911497ff2ffc07f957c97ff3b847768eb705462ffaa84c5ed29bb05041f84ea38782178c2f087b50b8e1e8c18a87530eaa06443be916b1d461c7c37d920f049d3a8e13d85e10782178c3da85c70f460c5c0d88ea30e554fbe013801901a93a8e98684d909ae124c24a866d283a0352349c8ed1d4509ee2f1827b0e3a132437f86fb09a21a4c1df872327de50c60ef9556a4530efca184303877e0ff418194c9062a555c94c430387fa0efc476828f24520e5402c8302a7df0754201c4030f6947662e387a2a1d3192ca6e469384f6134437d86ff09921c0c38e85e30f6a0f0c874950903a2100eac385c708061a4a874c5e30f6a0f0c3be827b057a134437d86ff09921c740c881c103760e9c8bc90e90b864fbc8d19321253a547c9ed50e98bc607543be87b5078606440e09179037603ccac391d90b8e43a4201941d2a3d566e1e991dcab33165c2d084d2ab2302440c1545b9dc24e7e22f90f2965706449cf49359272137c49a44cd8806188430b87770a8d0c1e02a931484fb17342f5427b8bc6074c2668b2b0bc61ed436a877d077e06442f080f30382207c13d917903aa43a413e830728b5563e1d7819eaa9b553487e8447221d5626770957da00a05a47e2555783c60a3aaaac4451db15536229845f21d9325e2d585a9192d301e2d585a9180d54ee1d89092a51334bc0b88d988ef70f049f394032a9913f62d585a916450c1e1e18789031e171c1d383070f45133626685e30ef613f4393872905ae1ed43be83c32512178c0ea83c30bc615d406d818f03a6178407680f3038206ec40f917927ce43a4057923b0fc6453c171882326361534abe953b2b114a262e193ef25125322874c3c30f1207540e985c701da43a40d854d182de3fd2874c1a722d64f9a27ec5e309fa075268ad5710e5513f63bd84cd0bc655d427e95430bba207cac581d301da03cc9f38d150da643a268ad5991a2913f62f184cd09fa468c24685c52b1e1cac36987b489fb0f042f181cf0ef613342ba80db09fa1e242e381d30bc203b407981c1103e45e485893e7036202bca9d44fd878213f4aaa957129a14a36322928d0dd1)) (q (ReplayFast.packedGroup 6 0x282c1298e1d0c5a030469884470cce0194758870b149a387c3898e18941708ec6f742858f1a1e2c0ef83ff050a387432194ec850b375c03880c11a620a0c7128665073e0e641ad83ff0cfe117c12982850ce63884505926b17231c2c3868a4d1c3d282e03288f9919622fc10680e3053223e2142c0c11a6200ec3c6878b03be189432481f91c3e282c466918d1e1e3862141c78b0a8a038633b877480e303043c58399073e0d64038823b01c234c46eb8e1d1b36196c1418e25050a33a470a8c811722385c33b81710efe14dc70d4c818f1649ac3858a4d1222320470f4b918cb6019446588bf23de2e4481d4ce9ab5a19c4710859703be0ff42c7878d0b420e9432791f71c2e08ec70e878b0f12368c7118ce903e21d626d1c62b1c963862674d02907221e241cf82cf2a910a1622f84531c2a385c33b95ac850703040708d311bae366c038823b1c3a49f445f88cb05060a1421f845f20e23852142d0631c460b3c0b48d7c850701c411d80e11c3a375c6cd927d117e232c32d80c11a620a141418e1f08ca36f2505c78b0f12117c83187591c450a0e038823b01c238746eb8d9b24fa20948c680c11a620a141418e1f1ab2169c70a95b50c52375c6cd927d117e232c3b1865b25721a145058c818e1a38822d3c0350c524c62070c0710476169c07095b900e2169c0708ce91902368c526865701c24bb445f88cb10c236a26d1c0e10e16368c344843f08ca117c8388e309b47232c45f92ed190133a62d3807101c236bc67487231bc933a66748065122611940b78da29b5f33a45268daf0c5236a60b78da89b5f195c34188cb117e39ac23292ed1b5e3792735cc8100ca2402674cce9190136be22f84531416376a674c70b149a195c032921d117e232c0b78dab1b5214d4389845f08a6282c6d04a4d8f1a1e246744a0b8ce656b471848c59c9a38e473586732b59038611d80c11a8634ac69380e1141636546a386731a7229344624a0ba4fa22fc465806f0cb603044898683087e18b45054d958f1a1e24385870d1a8a33a61428ce881c30304ad68d3501c219f622b8d3c8b4f01c411d839f07320d64060878b0b4e19f4a588d4a8cfb32046ca86770cf9365603283ff0f1a1e2c0ef95ad0c4a189c6ca95b91b5e1dfc29b95ba9b5f3f5c6d755bb8f16165c2ce87770a9556e60b78da69b2b1e2c6ca8e771c761dfc22e85371ccd36563c5846708be390c71c85370efd169e1cf839906b203042d38d94a653114c22f8e2a9b2b1e2c6ca87771a9536560b7878b0eee36ba2d3c0c10b4e34ac640c16f1b29169e06085a70ce2352c33ec16f1b5d169e06085a700e208ec1cf839906b219f4640832d1a4e369c3bc8da108a61824329878b0f121474215887511a6489c3ab8dac9903194c11d80c1261e20ac43a87790a3a32046d0816f1a713206060842b087e293422990712b51293621f80c11a861114505d0711a692186314932880e30e7c1cc83590182165c2ce825328ee282c329868f0cd219b42a880711a9638946f48daf1cae2184adb8e6e80e3169c1cc839f06b237bc6fb83a307320b240388d951bca0cc42928bf319021bc463e4071a43a20ac43a80711b31282e0ef839f07320d6406082530c8651dc3c6878b2b5a18941298a4d07fe0e7c1cc83592b72282cadd95bd1a96395c2238e42ab7b285c19783391b3556ee6958ddb088e3762adcc6992b6f1e242fc87b0a573375c6cd8e17118a3892526c39f07320d645268d311b3605c470d4a4d8b2e16741ff8551149a36546ed8ddf1bd2147c1988a0c949b0ffcad88a4d1b5e369495c8da0949b0cb450b4a0b8b2e16741ff8551073e0e641ac8a0b149a29743b68e251bd20cb46d755b1ab62350472684471c7156c6ad88d3508a238aaad8c44308ba34e2a3bc78b28ed56aeadc8e3908ae3972060d5b1018210fcad590712b6d56e622d84611c61413e327904eab6f56dc22584571c5556de72384451c6156d621f9070ab63090411c8e02ab5701ec060843f1f51030611c82411c0656dc11e8239044e03026b6c6770a8a1dfa47cc8eb1ad9030645f8399073e37546f7865b11f2366406088cd231a56ac1ad8e13065e487481d806b1bee35acad8905988e614e482c55b19bfe56c46f9864f0a9d56c6000804d0fce4a2c6bd8e0f063648faad5c8bf1bde0304466918d23de1e342d083a50b2e163c0ef95b11bfe40646fb83ff0cee47dcad686490c9a37cc6fd8e072b56383aad8d1ef23f640646fb40c191f236640ef95b11c2656d46ff91fb0a7637dc0608778ab6f08f411c822704821e244658e031baa37bc32d92271c1e1934ad891911c2556d632d92271c1e1e341798df30d12231c33895b39c161c446fd55b18cb6489c70786890d0e18b46f995ad250237fc6fd92b92b5f1c446fb86731c1556b63c6878b03be0ff43278624ab5718c4285849b081156a67278e3b088e350aad3c62d0c563902451c4e50d66228aad2c51f0cc61dba216c65b0d0d01c6038852508591f1e17d87c6ab471c3c34e826f0d7d38d632d8e3485370f441d582df07d20a6c42a545d82525174a4f55a18b524d8aacfc3cf2b3b0fbc1bb82aaab0b1bc48ee540187a2173c255533f828a477c1b494e083df18ec0f741678376059a90bc667242d1d36023850b05f21d34195526fa13e142c84a52158762500265cc80122c1) (q (ReplayFast.packedGroup 6 0x8dc05984651bf502ce001823700e208ec32d80650986076c6f9862d02ce383c343803b07ea2334469918d24e637d41368093092e35ec02b8313027a04343e080dd016635ac93f8d5282cf1e2c3c48166847701c400182370f1a16843c583a50b2e163c3c481df07fa193c11d828523ee384c83181671c1d0a1611d95ad00ca37dc18a82851c1d0c5631590631c2619c470585fd1bf50a16327878b0f120c543af423bab5a019446591ef0476382c33993351bed08ee0718d6b119647bc32783fd0cb60194987832909860a643c685a1074a165c2c781df11d6366493e81491c260e5c8fb8df682cf0c543ac4071800608fc11b8e02800708ec0b38003050a01c43c6878b03be23e4ad68e3b07ea0c6c1ff86250c4e192432681f51ce239d429a85450ee914d66f081db07321e241cf835b1cee199419792ed0e5a20b46458bbb0d62181a18dc23b000623e4ad68de10182393cad485350f161dd43bb851d06520c6a47cc5350cee19c4acc46e982f6399a29ac00304763784060825302ce0a1403885a10b2e0e641cf835b1cee0cbc14182d70e46397c7398bf3160a0a8c0808d711aca06ec96e42f382ea361a11dc23b0d1e0a0e3c487b28477077c32180e10476059c142807101821e343c595ad0c4a37dc17984470a6a384c141869914ad0a0e1418abb0b2e16743b686e915290a0e1cf839905051ba6adb85468b4f0cbc50b453585e6111c3c587750eee147429d832919020c6e915921685e71e2c6ec866705e6390c3ba87770a3a14ec19495b120764a8c1cb42f39bb20e641cf8763065e0a0e1ad8a1682cf000c0608d43047634ba070c78d0f160ffca764003850a01c40608399073e19fc12980030a6a34ac69a865b0c5a169c69c80e100d6348c141835b1a960cbc0b386831b2a133c6a341678182352c32d878b0f12232c45f88f304160a640b3851d0a721dbc6a0872d0fce3524692864d0635038606085a71a72196c3c580e1119622fc90e930f1a960ca46b640e18182169c69c80850c5a196c1798d410a7203846a589010d0610fc6ca925d1a8d03863c580e08b4f18b432d80c100e611144808d4b0b4e0bcc93592271a8236546a4853b162e351a2d3c44500e64b6229ac003018219fc12985a700ce3c4422986590d1614d4344468b88a6019c96c45a78006030433f8253050a01c40ef85a71bb2019434592ed117e232c37488c588ca38c2374c65b122614d629a870b149a38f2345ce2b0f16390c46285450cee21b4313877f087e1a2a2d3c0c10cfe094c316845f0b4e46344668689085a1c2c5268de30e2637722d3c071050a23e4505845f0b4e23fc3748de704da35da374c45f0c5a1e2c032915d065205d41678d830a764ed22d3c62d0076117c206849700e20a1447c8a0b0f1a1e240ef805702262844032817b22ba0ca409e813903f207c43748ad11ca2068c2d38d5e95a31e342d083a50b2e163c1ff94d323ee14e47374a118226015c3c685a1074a165c2c781df1bb637a41ff91f703f204f2505c45f0c5a0e641cf87630cae0d6c34388cd1196463445f92ed1bb6379c04292cf04da377c6bb8539237523e632688f886370c6c3af48ff82ea363a462c78d0b420e942cb858f1c8638ac1ff91f690c7377c0bb8d76859f05ec0ba8d848007000c167845300ce193c3c5878910c623143ab8de6918b56b43298e0090c70b3c00195ad0c9e0a14038878b0f12231433887572b5a194c4318453142205d46c6486388a656b4329864f00b6044c21088631cc6399447f862b1ade01f48e0486388a62b4446592271d0a1c444318d691ace12dc73d48c580060b3c22995ad0ca60a144628a0b1d1228466c892269417193c47cc78b0f121d5a462c45325850b3e001864f01820a143c587891a561d5cad680c11a9218ac8388073087e240469e8d4b1c9619c46a34003ab5a194c32783fd018219fc12982850f1a16841d285970732163c1cf81df000634ac69c81db23ee19cc1ad8d4b1a8e0cbc6ca8da31a8223141678a4d191228446a286290d3a218446688690eca10e463e42cf81820b6416781791a4923166a58d490c561cb46438a15191a1a0c16b88cd17e61bcc4344003818219fc12988f9000633a4728400391f20a14060867f04a6231432783fd0f1a16841d285970b1e077c8fb8da319d2378c0018e6900ca119c48948f9850a030433f8253118a282c6d195ad0b2e193c0ef83fd0b1e1e342d083a523ee18a43298b9111f232060bd8dde972305ec7374a0b8c520a14060867f04a62314ad6865300e2376c03288f91cae282c46588bf261e0ca45c8817b1c992e4629d8778941756d46b448f9a4f64bb2462d5ad0e1629344628ddb1ca20194314870d1ca619c472b95b512012316ad6864f07fa1e342d083a50b2e163c0ef91f70ce62314743870d00052316ad68673080a23e473c8de50c5201944808467118a413c0ba8d8a91f31c340bd8e69209e05d46c4428580e203041cc839f1a62375c1428e152b5a282c70b82830cda19cc1ad82531c3a38845c895ad0ce638843368e1d0ca6019447c8c809b4711ac8384c81ab5a19b470e95b51b45282e6408a0b1c3932061428e152b5a03046988dd700ca19fc229825319024b646d14da9806a04040494da39ad2387c674c72714993206329870b149a387c96c8534850b375c06082851c2e) (ReplayFast.packedGroup 6 0x27ba47fc82511fd26a64d480df13d51f1e3e390aa9417175c2a44825803a10fc01280991049225e44b8514932b05140a4899493e35534228846708ba43ba4a1c443089e3b42412c825128507be02381ee9327116c76d494387fe0ff44a18ecf1db21104770494387fe0ff44a1844d08b243b24a1c3ff07fa43cc223910690cb16f494e481f8bb2207a015c02b007a17e41ff83fd10ca38a45c8486587fe0ff4038403d807a21940158993128613b44a54993904a0ffc1fe90eb08b6442412390a890cb00ac41283fd0892110c22790f5048e428a412c82507fe0ff44c9403d805610fc30b860f07fe219401e84590882115c5058edb0d361ca475e403d90ca00f454f49b988be521a208d46b1aa100f61fe85ed116620044828a4d22c24ce47898d51007a02bc31b86ad097a104443587cb03d603a41da89f103e226e49c8893890cb00ac21f86170c1e0ffc1fe8a6321d62194766845321ea1a6c39490a294c700ac21f83ff07fa298c53c90ef08ca21947654a7987fe0ff4531802b087e185c307869b0e524282531c02b0896113421f83fd14c621947684a638056113421f86170c1e1a6c3948a0b07fa3aea505c43f10c9264e4c98ecb08923b324c9c45508863b5a412c45d104924f6505916092270b8c1df905291f348d49bd4865804a007404c44cd85aa4052015c4cd128617e42fb8993122600ac4328e5d1cb629e2015c01d032e00ac47c80d31226298c49e80b91ac2358c53cc5f122d529b634c847e899b264c48984cd0bda219454044cd899a29b41fe88b31002241499c8d51015e1ab425e44cd932613344598a4d9002241499c84a11aa1133648985bb099927e605c8e7e9327244c4c985bb128627e499c8801116613362f685eb0aa613324fcc3ff12260ff41de85bb015e27e453684bd1f321ab4376871d229a2aa24fcc0b91295264e1fe8e311c5e2e42310c6170c421dd2489ca57122617244c98a9914f1264e4fc85c91326154c1de85bb152a13eca4f81291423200c44c8514932715a44a145c993f2154c2dd85c9132622cc64045c9949a0ff440089050b91244e4fc85bb07fa28444898ce914f22a2c4598801120a4ce46a880af0d5a12f45314a8b8aa617a42e68a8a99d323e453149139422244c526c8b3149a27e42a985bb153e32062f485cd1575293647c8a6c93f329344fc4c7d87a60fb2526c94b003a065c01588f901a629b41fe8a4c953300740cb802b11f2034c1fe893d14c6293605c8a111ab617c454c49f9949a250e4a1812f14f123e62de88f89287250c0e189f895330ff46ae8a98972317c454cc5f722d529361fe84cd149a22cc40089051326172699c8d51015e1ab425e936d14c513362e485cf0b9a2a6496083ff099a05644d44a998b9a172c54c4ad18ab62a52526c5bb0bd2292e2b08a8093270ef44008905287a4ce2492c92509ce264a508c49d09364cba505d17d1aa1244e400890522c2144478949018e8604849f948ffa93e292a47cc40107fa4a7425d86ad118b02bc99748658a1614349f9482587fe0ff4231845121d5104628884108fe301249df47c7a18214947fa46819fc2115c34047c18346013c3acd4c701a11a2e0d1867da98e4bda030c06101fe119404946778c5e1a12326c6450f364942303c04f22ad17f62208865054117ee35194f10dc115ae023840e8a6f039c6cd4535877a1fc46a843a58bf21df21cbc70f26050c6e945913f23c10c4e2d092ac859f01b499a42b18f1619e41a58776850b1d9c43442378f1a0ac4a4c41fba65234e42228d348183480469e84531c8d01c603880c11c9a110472e40c188aa110c72340719c5638c42248e3880070304001822900e20e9433d95ad03f608dc6a184591cbd08de22f867c83f734d44628e3a80e3000c03882231bf507e6adc8e1c80e30a14001823703be01c43268315044a385c0b78da102ea46ac6c14071850a000c11282230452077c189831b074a19ec18a95ad0c4e07ec0fc80711c061c4c34288cd231a0e5c70a816f1b3d01c691f82cf00e214d470e8e151c4635f438992948a6b37cc7098e0f1af61cb43e342cfa47e0b3c70e8e151c46386c3899202874b08dc00182231bed0e5e01d8f0e8637000c1118fd5046e000c11181df1bee0c563c6878b07fe15aa189c0030452088c1128237050a194cad68313046e000c111878d0b420e942cb858f03be0c5432b8df71c26381c1ff864923ed0c5600182230452380a189c3130e26380a189c3131c2a38ec71586571c8605bc6cf854504750c4e2fd803b093610348c688cd0d12380a142c0030446030469742378006088c0608d2f0006088c1148e030006088c3c6878b08a608dc1fe864f241e1a2cad9868884db1c447054237800608941118def00ce3c4411b40718a7601c211bc2371c8205d40b78d812356367a11dc78b0cf20d5c3bf423788a619640338e0080e31e2c33c87748007000c11b80711ba902ce3c580b282cf1e2ca5840718182000c11b80711a5d037669e84611a8102ce33b85370ee901c603880b301ba114c03292a6821b18b422f92e881bb02cc45f88cb00e2196c001823702ce0374ad6810d0c56383a086cdfb08ca56bc34240dd8006059c05988bf119620ac9398825231a01c411b95a701ba119422f8e3081bb37cc32d868500ca00ec6fa809309d237ea059c0710006)))) (q (q (ReplayFast.packedGroup 6 0x1e2449c8935074a1e244968245049237fc6fd8e0b1a5e381c231870f14a6333c4a5c69501c124e63c49599126b1c7c3d9492d8e4a1eca2b5c047231a20642b5874903d924a603d92d0833f0f441d785af27c2067a492c36d141924668e3914926b9242e12f83e112da0e9a1c6c39b071a0c7247fc6e70c8e12ea472ce052a1a1e8a432c01d1c120022412c01924c1207e40f88251e76126c79a4825893e1284879481fa22e3d0c24e90fe8d0315845eb402b87a6538a00ec02b14960072310c5e30f7118762789508803b28e400e8aba8c1f139caa2401d8c1e25ec4a5818f0c2e2ad43c48a810b524d8c45888bd228e1f4c30e83ab075a28044e49135142e45944f2935d003a268230eca810b52559a30bc3d30b9a16b45c8460f8bc636da2f3c62d0d0117261d78c7c86870b7c1a144d189e210061ee958487ff173440f401d803a0ffc20085e109a50ff693a85e687730ee4a4f43e98bba15421c3c3df26ad0dce0c4878507be0e1a15bc0db24ed07361d181cc8553112c2328eca807b16cc27d812d1211007600e802b953e17e4154401d805600742d583731449007600e82b70b9a00f42f54373803a0adc01586ed2b2a566a00ec6ed056e0fa400e802b12721c0c49683dd0b5652341b983ff07fa154c53643e9856e1734015801d0dda0ffc20084e70e0627741ee87ab1232246c48e883910261f4c9ae89250bc2135406d959d14490dce49a84e709da291a162c5c714c50ade00e802b14e21c7c391871d07fe0ff41628a5d08fe120c2a982b701160ff485a90a30bda128445b87ef02162552162c3ff07fa137c85990a3088a42a215bc4e712a900f600e86ed1162450c268402f87b24772015c01d08020ff4015871d2b1900ae00e83e900561bb401785cd12f616bc8ee85eb06e622cc400898f033900ae00e840107fa0fa401e958d005500f601e801d0e361b5c35683e90dda0ffc1fe82b7158225542d684ed14ba11fc38185531352523a15bc01d056e246c40982c5134a25449ae870313d10b1615b891b10262454482801d0b5a1e5c1dd898712524d7438189ac856f173400e86ed23661eac1ee8703131100f61fe8401003a0fa435686d7007a0adc2e284bb015e17241628ac1139a1c0c4f48a3f07a6507a162c5ad058a1e5a2e4c3fd080200741f486ad0dae00f415b85c5097602bc481890b228620cc2e489d1148a47e4a0289ea8b93007437685cd09a31eac1e983dd0e06275a162c3b1077626ca15bc01d0dda260c4bf895d0b9a16b41dd87030f2e257c48183dd1f9d00f600e871b0dae0fa42f1803d158227342e683ff07fa0adc52d847f0aa6462c4a842b789da2542144c3d129c500961e783ee803b1bb430e861707fa1c246ae801d0c420adc0128d5f058a2a7c2ec91a50b7a21941448dfb12da45aa162c97513362ab41ef85af23b9009615b86170c3a1c246ae862113362ab401285530dda0ffc20082c509aa17648ed8a9e856f187430b840107fe0adc16284d50c42177454787091aba266c55683df0dda53148d942c5803a1874307840107fa1344692958d143e1b8a15bc6170c3a1c246ae862113362ab400e85c9058a0b0c15b945e8b93357c4ba83ff08020ff48ad84d50972176436f8a9f0b922aaa310c01d0c2e18743848d5d0c1e0ffc20086210bb216f443284d5058a0b0c15b896d22d61e243718d5f12ae517c01746219296007430b861d0e12357401285530dda10041fe8a9f09e22094310958d0d5a55442f6482589e2173447f91db07fa10042e284bb015e56343568d5f104a261c472883111d20dfc1b9827691ff10041fe8d250bda22c48a191b31ab6255a412c40107fa563435687148c4310041fe8d251ab600ba00ec0250bf200720e6c003051d00763d8801d0bb217742b78024803b185c30e870908020ffc26a8789056e00748b585bf143e35740e641fb83f656a22d3c3b9225500be47f8ac0804b0aa401285e103aa287c3dd402585522a7c30e861707fe00bc01283fd104a120423f8235048e09240e687090f62287c2ee84d10c42057c56894b51316402c7f585a71ffd20964128a569abf10041fe85c5019e12ea6aec3ff0802178407b84d49ab71b7c7544d258c3a183c20083fd29ce12ec25e85c30dc533a60ba8f9699030ec48ac4b918762129a506d22922924b8a4cac3cf0b96156c253498b932a28340a3898a963716bc1d79400893312647b644eb96361394275445388a63b3254cc5e7111222da405c55b101648a213cc55b028e09e20a0c14107d900ae4bd802b1569255e54c8956955304b499f480b9016179a54cc02b13492a561ed952e95171c9c3d143e98b860fa2543c1850ffa21641f64a79a452051ca704a63827a06c2526c3c90361287e3c4818f0b8e45aa4f7d33b1f4127668b8819c936b0ec49be498f805604a4543496987a64d2240fc4e70bd504160a18169038e036c08243e988020ff48f942a987d20aa438f881e91ff00ac4c143e9903e17641ff840109aa187430b85f70e1203dc3d9878922d6063c0e5401d804a0074911800885530ffc1fe847f104a287c41283ff0802176440f84d50dda036c15481c9131e29741e89144855320941ff84010bb213544b483af01b6207c3768025003a02640e581bb26ce276447f83cf0ffe200441b885705560aa41f48259040a0d941b689b527ee) (ReplayFast.packedGroup 6 0x2ce70180010166030400182508183350c0fc8d43018245cc29c86e91c39030670e8d430182000c1c8839f02ce07ec826831f238907ee1798e1c82cf387408982f28183350c72780671c7607ec0ba8d8701824aec6b240c18006372472f8787241236a2059c001016608b40018dc91c3a37848f480190096013c6c38e3b1c22205c45f91ef018251940b38e77243a01cc03581791c9e35c482c8e6682cf1474436853b1c9e399c2219216818337841cc839f06520d6c81d886d1c9d02ce0018dc9000238741c88399073e369c05982f1063e0c748268e3b045a18ec02383591bc201bc0f68817117e48744618e7702ce393a059c0031b92000470e80b305ee361c0259515013102ce000822d1b4e38741cc8789073e0d646f0832d185e30b40b98e670bf2308c30b8c2880c3026402581b08003000c06080010c5e18a44af8db506aa372a000c0010e8a24b42b580b30182081c13683290006018410588cd119620648f7825d041a374212ec00302ce1de428e92171b7e083601c90808417196c3c4803f0d0901860608745125a15ac0598001040e09b403088cd08590186106820b01821d14496856b01660004103826d0cb6076c40c806110d108360598a54841702cc105820680c31d14496856b01660304000820704da0cd419b820d06ca000c3c0878900c233641278c9507620fac42a8857120a0a145e482d305b23014669825d0dde347c424428584b61ac42be884880c3196c00187810d0e232c46988bf24e6130c379825d1cc6373468f803903da22ec03083b3062109b619480030f1236c46ee8de51baa076431780390e220a1432a86770016019c46688cf1bb620644498167117637a4135820b10d21a746f187270dce1edc24b85e309e5082e3b38cd6840f000406080b3125a1d142b580030f12081c6e68de50cb6019498788bf0f66232c3858676840f000406080b300061e2432a820b00ca4c3c10388bf1b6a03a446587111ad21ecc3938dca8417030432a800101661d14001878d0b42163c3c48db11bba375431780390e2219dc466881903da22ec178826b0416353c0f5826d1bc5082e3a2820b00010a160018db1007219543888677119a206445d826b0c5e07b41788af91a9e082e1d2890710c5081e32a930f117e232c3c48677007f1c2c3d94001803a083406080b3125a1d142b5836500061e046978d3d1a56351c6948d1d03b6196c388862f0cee392c46688cb1a72463440c88bf11b621846918081007e02bc05088ff0016000403781ed1176349c1d9826b10da352c103820b053a0a1414c923d05b60564393843d1a8a18641508f7100aa34d2142c78118de316c3d286f307d621a442a87311091081e1d9800b03b6081c19b82df0d3e0a1437b469f8d3e1a7441748ff800634a432d8677119a206401f8081119622fc3178e35261e0a641948167247a352c93e81bb1a4d00fe0018d290f1a16842c787891a4200fc0f588bb1a8a09ac136c72711fe1b8a106c0c1016624b43a2856b041a090c0018dd51bf636d47058d6b04da18bc430c2a300d638d2106c24300ea000c6ea8dfb1b6a196c1368677013223340278049231a37cc7f08d52818324b47018957125a02cc72f87451bc215ac73983a51cce000c6e48039208635c4060807d12e903063c487b3125a380c72f87450ad639cc0018dc91bc202cc01c90431ae216842c787271ce21df416c82d70182359425f8101093e09bc56e40c18b42163c91e81c924a6365c06b40b3925a02cc70183a512b902ce3a2892d12a202cc6ee8465048634aa059c92d0e8a254400187890cb602cc074862f0f661c2c34188cd1196206445f82431a7a019401c930f03da0ca48d740b3925a1d144a88955041a02cc12180c0841b24b43a2895108ca08341218d4a841b24b43a2895108ae11941068861048634d2430c78b0f1255aa106c92d0e8a25443c487b30e4e15ac1b2895f04863524396865b03b6000c3c087891a8e34a468e8d450d3a218446688cb103221a445f800700162ae451b8ab3117607b410687a507620fac17a897baa32215a4a8c56b000637546fd8db512a2196c13684610c5e1a0c6ff88cb016622fc709927d255e36622b5c97b1c0637ec2b5846112fd15ae4bd856b1bf525fe1d28dfe8ad7007470180031b6a18bc6ea865b0f1a0e8c3c585970732163c66b868714a6093c46588bf23de15ac707897f1bee133c33982c70e121894a54871d0c9632ec703849b1be525fe3c58073085640ec28e876d25ae384a2b5c0031b6a18bc32d8687119a1e2466a856b1be6013c46591ef20324d4c6fb497b8f121c8c3d9497582e2369a4afc0030c5e18ac6e7495d92aa397c733846312af090c6a149558486037606e846508ce39723a2c92d0e8a2554391823692ab380c1d2801d0f161e3490786271bfe25543fa823106924a224aacdfb1bfe35ac23080031b6a08c4697803900c249cc46986330562384a3a2c92d0e8a08acad98e028e8b24b41159599000636d40ec8e0b1c0619543178dfb12aa07843c48315046219dc69788cd1032255c01c81ed1be6192c3238e0f1c0e1cac34e8cd1149e1d124abc0031b6a19dc466862f0f12011c80f849b1c0e1914707856b19a9255611589548183030472f8d43089a393a4aace031bf611941188d2e92a3380c6fd844b1bed24e62dd930a925b)) (q (ReplayFast.packedGroup 6 0x82e00e929a840f007496241f9803a4a620e2c01d243d068600e86248063007401840e7808e01243458497203a1034135886b120e1f2c3ee40c1810607141a9919c8167195c3158682813b01444284001a5620002038c5b3121100fe027841a800300fc000820d03c201c418a864b04ba000c1cf8391063e027461f81a100b216748b98597247e152a04ec001007e08340f08071062a192c001839f07220c7c04e825d187e21b40f083150c96021c0d08059016603046d682f91b3503060b98171013234c2059c003040e36e2038c20d013a02cc2ce85a10006165c2c792f30182097403887630a8e331a038c01d041a0274059859d0b42000c2cb858f25e60304038825d03c21e343c58dd10cf2189431382968183000c28e851f0a42374411d8d92816700740008071041a00fc12e81e100061e343c583910b2e0e7c2ce862f0166192c8268625063a194c33c86870a8e233440c80c1188230ec0f68219008630943b68d8e81830074038862f0002083412e878b0f1a078401f80b30c9618948268679013a0304073851f052d039e70b82f71b0503060608e2481670074038862f0002083404e803f04ba078410280030f1a1e2c1c88597073e167418f81f90c8e189432986790d0e151c4658cc719ae30fc8f785d1043202cc0738c6b0a3e0f641a141f980060e7c1c88001063e09740fc8e1f1cf60be461f41f980060e7c1c88001063e01c4317820d013a00fc12e81f90166068432c925900b22334465881923de07ac073820b1ab2366c11bc1132661082e17c817b1b5a08dc6a441f980060e7c1c88001063e097461f409d807e097410680710002000c6e28e1b0c5e02747269259119a20648f18d85209a39b4195803904d902760018dc5000200fc12e820d03c20e441cf83150c960c7c0fc8c3e807f097410681e100e2000401f8e1b1c72082c18a809d119a0a0c4368da502de09b2141c0031b8a18bc3198e6e813b000c6e280470c5e463440c81ed013a07e2105c0031b8a011c317878b0f12393480b925905e207e4466918d0ebe02763228e691e1e397201fc25d041a01c4000803f041618bc04e8e151c56196492c88cd119620648f791e301ce05ec6c08d9f1a6a012c11bc0830131027604e8e170cb218bc1a092590fce34c446688cb1afa08dc8f78536813b18bc3c585970b3a027414282830682395414e80470c5e1e2c3c4918d103207b4178875f0c8a39447878e4685071e2469c8d490506405a14ec8cd0c66419472b428580f2404c98e822d1af508de089804b1f3d082e00185a10b2e163c2ce8dbb25e60d04694822d1b6900fe1068001000600fc6da80031b7208b40bd8d28807f08340f0831504ba01c4000803f045a082c142870b046e0a7471f87111c610a763138047013a0a748238819119a478431986551a8e3a1c0b7886d1b550a7638586270f1209ac14e86450dce3a1424b8655230e37d214ec5a10b1e1e2425c829d1cf21c44730429d8d6a46c2142c1e1062a08b410586270cfe1e2434488cd231a20641428cd1053a011c2069047092e1af413586e702f63512142c22d03c20c5431380030e4e1944142829d82f634d2142c789008e07b4141c2f10dd5082e3138e15008e082c14187270e46387c70c8e210936195480f4283808e082c313878919a208dc7108655063649ac80f8e23119a191440c8e1f0d7a411a105c70b046e388432a870d0636387c3228e22807f00046f78071041a078418a862704ba1e246f98047041607b440c88cd007e1a22105c25d00020a0c178820b1c1d0a0e0018391073e1d0c17c831f187d09b61368d4084bb01c4106825d01ba09b61168dfe84bb118406e822d1bf5083600080710cfe000c1288071000616842cb858f0f1216740458283041a1c9c16c826d04ba036c03a931d1fca469c25f82851a9a03a46e5849f0faa32f45e2947316b50a16141820d0e4e0b6412e800100e209b403a931d1fca1c8c142865b0e1618bc33b88cd1032163c2d08727097e000c1cf8391063a0a7401981ed0416068214ec003073e0e4418e878908363f6c0f686eb03410a160018dd71b62378c6f28ddd23a223348c688190542478c0f58dd91aee1f046a7425d85060974106426dab56013c97a825d8b2e1c8c75b420d8002000c038867f0499082e3c486ea840f05cc6c941f99c360be473640b39caa0be470b4071816601c4394828280e302cc000878d0f1601c40fc95b7003a55d4a3f41f980021e243c5820b278a081c3208dff1c1e37ec0fc8df31a5e142c2318c38840f0074001878d0f16081a105c01d00061e343c58391073e54f4103d5750c4a19bc12541fb86d652ca0fcc0031bde36d417c8e0e8343000c0d08db91b9e0bec6ba41a1a3fe0be417e8d7c82cf000c6da8d5304de381a038c0b3046a1e2449a807100024ac40b3839f07320d6c436959882cf51dc03b85970f1216748f480190036058c2a3894b0f6501c6958800107320e7c0389477046a0d62038c2350b3a165c2a5829f07460e44001800102ce0a340fc80750132012c027859d0b1e165c2d091a700060e7c1c8831d07320d743c484bb00e2068495c81fb25ca36c20fdc1fb065a0cc46f441a1984a2d4c5db8c6518ce068463641fb9b4a35cc8098d9e83f3165c2ce854b053e0c4a0b3c5a10b2e012447e80988183000c6e882f71b1d) (q (ReplayFast.packedGroup 6 0x6f4384877709b216544bb80b9283229042be8a091ed63d22069c1910f12187c30c801b03c6079401480d101a60f1c4aa83a7056a07049bc466f839629a40c887af0f12187c30c81e303ca4ddc3d083a707ca070438493788ad725dc51a89fd01720ebc2b5457d945e27543788a408abf1bc4a0443a582722a820ebc1e503be0efc18e413983ae25dc09c8ab1074a20bc0ef866f0abe15f2337c63303c2077c33b8389290a1f54337482f956220bc4bb43a5956225dc4178ab1027221ac4bb413992b225dc417897712b20e941e981388fab0f341e9890702b2286a09cc36512ee184400d802d0c4604e43ab87d50af90e961b283af07da391442b874310024584090882f0faa4db41d2895092b30d944bb895907a62af24acc30b1505254652f88f9137519be2dd83af07de19bca26491f8b6a44da46dc0b7017226da435c3bf0ced20be4ac882f27e51f560f281df26211f2e1b787ca8cdf1d0c42b866f064519de0f281df0b930c7c480831c8afb15f44e7455f87a60ebc2dd8e451f1619da0ebc977075e18640eb86230eea157c55b83d3123e2ac454885d10faa0c2c32985c90a6a391442a863122861eac83e869d0ed21d949d547d583c20d944a8835e8afb16ec2be89528abf25dc55b86330b9221548a1855e8c670dac509455f95223a04509437d90aa451c8a182ae860321ac1be830086170ebc31942af9af2504c8d9419981ce251a07dc2a3210d039e0738365055e236c51a855f0242271450983ad06160f3442a885710b221748a388010ffa226c0cc81a301f607244b58ab681f7284c011802d02ba26740a28f0501f606d20ccc7d5033225da4b5c1c30b9a29f44abc5610a6d157e51a80e711b60abc1b2855f138a284c53e830b10aa215c42c885d228e20043fe889b294225dc4ab81c90386568455b49579426008c01681d302ba26740a293971fea5644548856914a51b8e3c085048abf28d407388db055e0d94308862303ca077c2af89c50dc60fc442b88010f5e1d5c19283c112ae4da44bb495792de4e4454146e381ce0d9451a83f110ae241446d82af0abe187c308801b0c4607940ef802912ae1d5c3718325078203449bb89c5156215ec534495791b625ac4ab82af0abe17642a9861903c2006c011802d0c4607940ef80290f1216fc1e183250eee1e6c4c181c92afa057406a848d1e12169496989749307255c3c488db078645e41e58a35003600a40689429138a29a4a83897692ff1204124847e92d7186430881e10036008c0ef896a92eb1534282496b81321a6c12748fd878255f22afc5530c32184431181e503be07540e981c30782564c2af83250eee1d5c43181bd26fd236e157837101cd0abe1578a34905f236c47e459f827a55f2157c0e706de0d944e283ad0b3e20bc3b1896b133a0f449b58855055e2ada4b5c1e103c607941f181c910c60d8c54d8ab1037605642d68af7152226544f0482f905e2ada4b0c6ad264120be1e9936b10aa450caab8a9b03920aba2cfc9fd003600b401480d10faa25dc09b81271dfd0abe8a3899d26ba20bc4f040e7946a2584aba859f03c2077c157836b14a61a6423e847b08ea251c552896b245a40448429089210e404c31d84f109d2039c7d5496b83be42ac81390a9214205e427884e90c763ec4073ca9b14d2039c8d242afaaea167c0f0801b0046077c04c869908f611d44a38aa5212a425c8119083055e42624b0d5750036008c995495f8b8e29324aec9b106d626ba162c01b005a0b124acc9fd0e9229f24abc01b004600a40c780d10011255636f83c7286125460f08023005a07940af94d502c5252e3709430926b0d9c1f8492daa76242642b83eb900224141f5490787a20f4c4d342d18baa0f441b683ab03c2078ca9294b30e66215450c89e707c20b4247fc3d310d721ac83048fd92de049c4f948db825204b44b048bb81225122436c959017625aa435c90f0fa65492431c18f0f120f248bc486190aa15dc94248518baa1cca417c3e103c2078c16847dda8da0fc23eac977016e27123e5c2112395018e1668063058d1f0608492750bd51e964a18eca8f0f0b3492a8296803f007c00a80d28f03177421787608ef734b40db47678b7202e4985475f8dbe4e8a3a2c7830b66212a399c3d127be4552386c8552a491bf635e869e8def505426b81430dda5022377d27502111ba62ad85e88d9b172c29b46b58a0205442a5469f8762403c1f7468b8b8e1b7c06793208d0f10bc5ff468387a65492077c25f018603bc3cc4677875e27642e4466f824232e2329c3d30ca30eac2dd94f68c674d14a4f4625807201946f6930e8b2f475c5da458f889613cc90293348afb4ef4923456b824e0db49de81988a771a8c33981a08a6f16a42f444b98baa0d52216c7ff12060faa1d2c5bb26160e9429a4415882a032c25d43eba67235441d2c0af0d5a4dda1aac3df228e450c6bc87ab01b61bb49bc434389f6172c293405f80aa3814210864b0f45007600e805e864300741904341803a500a19bc01d0d990cd600e93ca865b00743bd432b803a4b2218dc01d27cd0c5600e8732862700745ef4311803a3e3217dc01d270d0bce00e8ef885430074992429d803a4f6214bc01d27a50a1600e93cc841f00741074283803a4f5a136c01d26c1018e00e806284bb007483f423b803a1bf2106c01d2555) (ReplayFast.packedGroup 6 0xfe44a98947101a203c8a388130e8a1f3442a891b14520ec41e889b50ef654940bc81310a361fdc479876f20fa2a224a9c16b146e1e0c0c483fb07f20ec4971885510ae213c3a285b712a525661d892e310aa254e544835514c125361d892e292971e0c0c483fb07f216ec1de884f10961ffc42a880d22c2527c4a3816b25c628a24a3d4e5036e0f44521493f8e8a28a2497c5b70d6640e2491c6b31aa123563c183fb07f224dc2c34579885e1bda28dc3fb07ee051c29345198a3215e428d48c783ca071a428c2e306de1f8c10b80308f27097c1c582e9051e2354029803083530f8410882c903520e6c1b2940a8d8f1e5c2db867d8b663382319c3f907f6212a311c3ab024e50aa30fc6c700dd01c62b0906100e224342bf889b12ad0da61b4836b1865020604091668c3316fc3d1461198a633e43a48d128a77013c23d91d287ff014433e434185a62bda19bc5ab07fd0cd6291851f1ff90cb60bc8e9a86371acc42843158bb2107a189cffd2002147c7ff431185fa0beea1a81ec8037006c29d401d80360072070c01b01c10bce00d834085a3006c19b42b380360cd2150c01b06590a7600d831a852f006c18a426d803618ca12ec01b062508ee00d8310841b006c17d420b80360bca103c01b054107e600d829c83cb006c14b41e3803609b20efc01b04b9075e00d823a8343006c10641998036082a09cc01b040d034e00d81f881a3006c463406f80360682018c01b006100b603792d4805305b40bc8fec804705b40bb8ea4803725d44a38a350036008c0688199027225ec1e280d328621ab40168029157900b6016915f124500b6a9185b714d100a64a689a305a2280a00dc02301a206640f181e503be45041df86ad0dae00a41b2801b064a1d0c51a83f110ae24143c98ab0803703440cc81e322de006c016928e8053078c068819922de00a497b81d6804703440cc82b30046034430f8611078a033c4a542b381a206640f181df051a0f1431140238272008a0f0c3dd22a5008e497802312ca0784517892f004628ec4b280d103c6077c30c93e522de450451086ad0565078651d81e113d924de3e9953a9257477c8a49134924f02f49f8937a90a316dc34f40d190a20b5c068492387e254ec1b68a0690a3251c3d94623827228d230cc13912ca26c4517892f271a28ea068c94701a21eca1d2d135028a4f8a068c2d901a1034e06786d712b103460688f1501a2251c069894d124e24bc491892b127e471c42a8857120a15ec49b84b912a5034e16d80d1128e006c014872310a20e9406a861913be070c06946198c46184430f86192a6a4de2428c9b1139625bc4e743a585b61c9c39180d1128e25d41d286230c22187c30c95350b8217c442889d513ce23dc98689da90a3258451d89a3157a55844284961a36e25844bb932114dd25de8db8919264226424b0d30d14410e960e88139131a24bc51d89b113aa25949c887ff228e4d7452040d1803600a41d2898312ee24bc4d889d5145a46dc0e48a2112ca03442de8961263d260e4a38a3a874b25dc4a3897b074a24fc4ef81c3238e27d442b890520c229d24bdc1c902710e961d281c9154125de2f18975928e1ed24b7c9ab123226124a8d143228e17544a881b692d71ff477e495d8d6616dc1e9869e92b3078c0ef83c5052925562d6869e92a340849b749478046251a4a1c3e506f907d60fa94a6924b170c3d1406986a60d3c1d34013821e01a400949078f36417a46dc2e92369214e35e885291ab0b548bb48b98792476240dc019002a058a0f5c49f0c6a07ac40d95a290c30f44a7188612aa915567dd81691d8d0d0e2aa8342882b171420a486d87562492435c4511285218e22b89b8905f0da491846b58bbe1ad211bc051046d0b3e22582ce85070e5414141cd872207323eac6cb11a91e860018db48cef0f34959420983b60822136d38104d918ce33c93c087430e849d843118bba0c4219bc2fb066d0e761ce93da8b5f0eac45c457d87564ad22b5c0f32a4d0a0e1d1828287cf097ca8b4141828217a21bec7892a1d0b1605c932e856702bc067932f12c907860978a26835716dca9141a986fa4b8a09bc3af07a2173c58d83ef01fa4f72073c5cd250d008e0f08023078e1b5416c943081a727d45168aa30afa265a011c1e101ce006c014813701aa03440d488630356008c39180d30566070407c40d38da63c2406986110c46135c2a788e50232070a09bc13703c3034c3dc4137a97604dc06981d2826f04dc07381e103be0f9c43183c912be0f9416d872904a20ccc18b82c486670f242e38a8a84fb16bc89c413781ce034c0f0801b005a022c121863314d209f40e189c113ea04dc05d8863079628b40e9836d07c606f41f28f071e3e355c6aa936b141e277c199897a84fb034c2d584e70ad6042c3f7885b116e075406988630796074c1f1867729c609f45204677936244d44d7456b89ce16ac069856b0176218c0e989b107c6257499e89ce8c67257c1f3c1d501a71ebc51a80d310c60f9c1f283e10c662adc4ce83f110aa451ca1f8a128cdf15a49bf4597885e165a1f3c0d310c60f9c1f183cb13c22adc552945313390f9e069886303920f9a2bec3ab10a115ae46d886c856b1b7c9bb40d3839606442fc85f10f5e1e24069866f056a45e41e1856a856b072c30f86190c460f2c1f283e30382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c43bd9277110a28721fbc9790fda2ae443c93c907a6257c2e387890b9a1e140c783f507f60fe443d85e91eda22cc45e87d90fa60fdc45c87430a261d121fbc3f507ee12dc2588e330a66389a43ccab90fda25e42e6878507ea0fec1fb83f910f21b347b6837b1c66389c6bf853902d636723f9c97915721fb43f985cd0f0a003c1fa83fb07ee0fe443c86cd1eda38cc9418e268fe717343f9487b8b5221ea252c4a5126121ee49d887b2792225e4de83ad07a617341f7885510ba450c44d87ab0bda1bb4276948b149114de1fa83fb0b52225c29b48f18876370202fd30500bd239e70288b891ab2c7c2a8488581b61e02440c50102a204cc9a0487da906120a43dc00f10f229dc2d88a6690f316a42d58a60902b08444a847f387920fd41fd94c90e8629fc2d488f10bd10e0e1fd83f903123db21bdc3fb07f217a41c188b106f60de4427438387f60fe40a0838107063db2252c3f507f216ac27384a488e711cc53f4745a9c626f2239c4730fd91b361e485c700be257c02c91ed0842191c45c456d875604b41b68a8688e71b342e8851d001e0fd41fb85a90e8a1fcc7198e270ada11cc40a8d328fe71b343a285a90ba2147400783f70fe615b472482a7102a34fa3f9c6cd0e8a16a42e883f70fe620562f483f507f60fdc45888b3113a1f6429381690a291fce3f98e4908f234da3f9c46b08de34fa153c07b054e153a3a2c5a90ba21e141fd83f91ed9129654c84a48d9b003c0ea87f3157e16cc3a283f507f6205428a87d911661b3400789f7001e070c4a048158fda172c29b85b30f060fec1fb83f9116222f444e884f0fa6149c1c0837902d60fb451b47f38fda172c28e85a90792171c00783f507f60fe429b856f116222cc3ec85150a2604843a181b11172381471b8e33109d1fb60078a9c8b0f4b4498e895e885b10ec04c400f801e28da1aac96b2b2102fe25c842c801f003c05f8a550392205444240bf933e1fb42c38a6b157217543d78355017e2aca3f6c00f154e25243f98a5509de02443f688158ac629fa3f9c00f14aa25242a98aa709de024446a877b110221f405787f311ce042406d881526ee4de435693a4902b161c53547ed87ea0fdc3f64707891a16f40c885d926ce03dc9bc87610e0e1e7429f87f7800216923f6cee1220e4d5487946338f864174abe45878b0e21e4319474587ea0fec830874923f918ce3a2800f07ea0fec1fc81c912421fdc40a85b10fda18cc27188d510f6221c3ec84a3094a144c28a86ad01761d0c090812d12b64e544b14879801e21e42c38921801e29240e4892f12e1161e2c38a7f001e21e62b18a548b0f2ae41e987850e8a248453d89990baa0fd42d883fb07f2062442788950a2a21e40078a4f07ee161c0b4894509c611a2490c5f91242003c524893b09c624ec0078a4907ea0fdc879910726aa0244770492f8c6624ea490c5b115721e141fd83f9133e06242ea884f10aa1ebca9d8ab28c67138c31948d587ea0fdc0488468910b23544bc47f78fee25ca426c41b083200541534815902a24823fbc7f714f51fb63fb89668ef702441fa83f7021611a443e87ec8e8b1d142d88a7e8e8b0fd455c878507f20fec3a285d50312213c442893309461ab425280af10aa21343bd85bf07a2003c2c383ef07e20ea41d787a312f2257c2fc904d02e6207a426c3fb07f224ba3bdcab90e8a17543c283d103120fec1fc877b12fa16e41d7884c8ef72ae43a2800f14b213843bd89530bf24d544a78091127e3b824a9c00f14b217541e883f70bf2253c88380910aba4d6454b80db0ded1dee0078a5909c20fd41fb90eb07ea003c52c84e1129e1dec0488ecc8ef701ec0078099092e1d1455c83d1001e296427085d50e160fd4024804b11fa55f450283a9078a17e41b6877b0dce207c0b68fbc927f158c5424933801e24ca3a2c93f0e8924ce27084e9126524fe49f8948909b213442e83ee8b5f05242d7400f801e253651b8a7f075e528455c894b9002532a4a3c2450486122249fc4e90c65235653f87f787ea0fec3fb481587ea0fec49d87f78b6a04a450894a08fc3215c8e34417885e2ffc9e1941509fe140438f9533041a105c0fc400f801e1d164cf81c912f118ce1fa83f9282216e44fc400f957225242ea83df001e1e242fc81b30f5e18cc0e5818f0fc235e4409891b0f562a4c3a286f1154d1f8606f8a930e8b0f7c0a59357142a28dc4f1914710da21544ff828922ca271a2c3c18907f60fe42c38815036d18ce2ea83df0af315e4300c0db03721664409876312365244217851ba5e251f2007cab3001e175455c400f9296146c3fb800f130218042d989708c03062446a40bf90aa54ea007c7f707a20ec400793df128d003e0c4878312a618cc2db83f907f61d144ac81890f06254c31985b70762252c2fc817302de452c0d1843f001e001c3018601129a24fc237846d1dc23a3c77480fd0fc202fa49fc3f521e624fc79a495387a20ec4a03494d87ee441c79c893f81fa25223fbca4303120fec1fc893f07be253228dc78303120fec1fc851b14860f7c3fb884b129b2454406936f036e4d5c3b181430cde28aa3fbc5b31451146e28d85f912a60f443c1818907f60fe4427884b10aa20344a687f7036d254e2d98a7e8fef0fd41fb817302de3f0c7df846f1d41146e4a581890c0a004400383fb0c06) (ReplayFast.packedGroup 6 0x21548a1907d2366197439686b08027062c65281b90956004c1cb858529c60c061808854872f2f74a9d839710a9004e0c584ab0372004c6528b330bb6072437c885510ae450c4009391280a2dbc1e98b6b2aaa54ac28a46f9aa76343a302c5b32a45176e5ee81c9125a2d12255cb33194a06e40c580130bb6181414c84ab0e161be447b8ce48df30f4c1d883ef10aa450c5e589bf16ee16dc8d9936f0d3e513434e865d0e5a1ae4358c6f911ba1f12255c3d307622ccc1f78857120a21548a191470d6212ac8ac8bcb172a21846bc91b326de050c06d874f8dda1d8c8bd46b187621ac447b8c7303f62e52358cbb903f62dda302cb330392181435845db99ce23dc5ee42af86da313a0dcc18b194a004c15781b90bb61ccea7d81ca8bb7062c65282af0372072c399818b00260abc2ed81910b7a123438380f726ce1d84a69811b0b4a1e2c12e86dd0827104c7844733994a062c15781b90396062c0098515055d1bd6318874f11de1bd228ac0f726f10bd63c591cc837307242c283b107de215442b914722862414a1d81b90d5a1bb4a9185770b661eac67b41b9839250ec9bc86ad01b6548c2bb85b303722e6a157cca505ea004c28a81cb05aa161412f83b107de21541578ce7172a07ec89883e118e50abe381858507620fbc42a9143228e0f1416a825f0b6e1a7c356828f0e562e846878229055d145667285150b0b0f4c1e88ba28a2b0ec41f78857120a21548a185b722b21a7ca268a8d1a162e7c35786b923664dbc0fd865d0e5a1dbc45586f485eb004c12f82f505aa466217ac18b194a0bd459944cd899a459462742f58392145417a83d32a7650641f3451596c62dac4ae8b6e802732940c585850026305c2ec85150b7a471c42a839704b22ccc8e38855106e12341e7873325ba1bb415580df17411cce1e783b126421ab4399869e8a2b1fb428a46bf8d7e23643e24013982e004c2c28ca51666072c8e38857120a0ec4a1d86ad2a461cce2bb85b30e662e6a009cca50b0a062c00987ed9212471a009c5150315001e00380128f93001c3e447c5800e220a3c3c00711511cbe00388688deb001c45346bb800e1f122c2c18b0b0a3292358cb6311ee2d122c2c585166633940078c168bcb0f4ca0c4585982e14545998d0f12322e8228ac1c916d913361b58c7e8957338c47b8bd887cf215c40094a119b50e5e5bb84b917b90c065d084b91a1d0bee9bb903d23490bd668593e519cd09c61f281910dae0efc12f82d52702133435481cd019a075c9fc878684130244a8e40d58fe2035491d926c8317062c5998d071946070c626836d060233ca0c5cd0d03aa074c5998ca50f760bd427382fb0315077616a83e6831b158466d418b96660e5c2f084ab0b0a215442b885b10ba20c43ec89050fde226c0c58c190b9a255c608418b800e17142d695230d5a3c242029321015e1aec358955f0e86450c24683b10f060f3c12c827103ce076428a85cd0f561ea44ab86ed0dea1cb40ee930d114e062c0c680db1156470c08182090edd14562e285ad19ee158483089570a2a31422c2d1c72a763062255cb330747139c6724209811e08221cbc3972ab62f7430b856117a10e5e00384e70b5a30246738a65079e471c2e68c9d12aa215431891430f561ea437a86f3072e1cb446b42f596660e8c47b82f505f7501467242f58b5a4e4c47b83b10f06306467383cf238e09642e2944d0956255442a885710b621742c286ad0d7620c43f7889b10924c842f6872f015e15840858271011e0bd417d43a38746511c5ed43a3876216b47518c19238e217444d85e50bd90e861f18f4d07420a5c2d083a329291e4e1b5885e8a2b15fc1e0839d28aa14523bdc3cf18311dd6414854f0231047e16a825f078a0f940c893810d52526c0eb82cd0f0e04cc9fc82e50b3a047a3afc0cf28410e8614b83a10e8b1254a4a460597b623e467246038d521dd20eec00722860f7412c88490f561ea413881dd0e621bd417a93aa8bd30dac9d945e58ac233da2e4cba1028a31fa2cac1df0f2514de35e8926867b0cf48ef451b877e07c417185c88a270f4c89e904889bf0f948ca44b190ae26d2252c6d50bc2064421285c32976123475491e50c96033410682d1262a10c441444a385c60dbca05447384be0b4c3af43fb887a00842824007929a001a1fcc3af26f9003e1e79418800f003c0038a9c87ef450c06543f58bbe063c24687810b4a105428081f887070db418043818ba2217a1bdc5df0342071a1bcd4e3102a21520a6c5952705032e21787ab0f521bb43b1851a80170f24005926711ce257a062c0c5019600c2008c63f0c7a22e2003c0070ac229fa003cab90fda001c30b8a36800f11cc00387ed157217343c283fb07f229cc2d48f6d07020de42538a2a800f2ae43f68007147a0f4c2e68785150a0fec1fc85a912ae3db445e83792741001e55c87ed0b9a25e423983f702421294003853712761a2c44b400b80b2413481e88b8800f04842e6878507ea0fec1fc8007001616ac2f288b11166213c44384a30d5a22e48f68e2c800f04842e68007001714dc53040078b56139c26f85cd0f0a0e0c30280110016001c30185e912d20dec45a836b0ffa1dbc47d87db0ff6024c0a6817e894b0fdc0908ab90fda173429b8a2887ef25e455c87ed0b9a257c05787f307ee28c42528a231262)) (q (ReplayFast.packedGroup 6 0x1f5401841358d16178c3f8408984be0b4c1464071878a178c0e985df00e2220409a80cf2792468c3f68201038e0e5497c829d043610ec044421b8dbe10948d48294811304d49e48071019e08042f181d30bbe22048d187ed038e0e5497c829d078a07c40e985df038e0e5414a828d0dba1b2c10d8089012a090c952919128b5086e10d822b206e516c27f87350aa1080603881352346178c0e9888103f107f625d92e1097d04d62f181d300e222041e28201026a068c06180c9006207e4105843b072607f426687530eaa1ee410684d683ff15d49528549122213720fec1f11fc610ec2ef8325224a06c68eb8550826b08042f181d300e222042ef83c5026a257c0d88cdf0b1613c420180db038207e407681fd0542154c94185510b1219c41be86fb03fe0e6c19280d100ba022c16884e719de15443b1877b29fe2fda168c6ef0bd907fe1e2818f0d5207fc16842a1878a06c42c588810bbe15242a5843910a2522415044038bbe0f140d88fe3038e0e4c1ca879908060a861e281b10b16257c2a4854b0876449415081fd064913c635d8814826b08042f181d300e2220409a84f10aea082c1ca87b5110204d40fc8799053a0f1426691a90ea60a542ed8095043615aa278c5e303a601c4440813503f2178c0e985df040201c47f181c7072a1e6414e843b0a9a152426e84ff122110d621a869108fd0c26001830888a74914431845321d5080603885e303a622041008157037a0c043da437d8e1217ec131430d87a60f745f84301831e257c09a84cd038a0c341be420181861f12038c5e30fe6170c2f181d30602080435a807126ce13c235ad28303a6177c36684cd0d6a154432694de8d6b13342e38789031e166c27f85010eba004491092a90f0e07e2100c5e304021ed2278c4f1184108062f181d306020804326c64d1fc508062f184cd26ce177c1b894df0d6a152c2a684ff0876208c3ae874f002208043c38250860306ec18085e30e8a1ed2180c15702a20c0241ac1f90a022c7c5ff4829a38a012c24244f1879e13c240ac3e5118d01c661a8ca1196604b403847fb8bda49d408545c38bc6170c3f9c68b0fe3556c3db47ed82ae06ec0d087d5838a4be22e1c5c30b5316a42d58cdc8f8b03240d046bb84be0b4c35d478781921dd6025895e8e9f04f401880c312bd098e13182948b87170cac546b98b3651f22e1c6b92aa6178c2e181d286b30ba41ac45c38bc613342ef864d1fc6537c3a7850102a2170c35a474f8bc613343268fe329be1d1409e877512be1bb4061948d07960dea326c4cd0b8e1e242ef818f03761d3c28085a5163e13242a885490c9a15d43dc869927d51ae62f187b50bc613342e3878903a6177c0c786b90a0205442d2877b2506131c35a8fe329bd1dee5ff85510aa61d8c4b446b98bc6074c2668fa525221ae41e9877b0e9e3f8ca6f87870df213ac384940c8f0f04f43ba895f0dda030ca4680310342154c21d94148ef7178c2e6959b0bd61bb445891432aae1d8c3a787450eeb04f44af80c300620684478474f83f21d163dc86f98daa0b6406481f305211ae612f82d30d761ae41f281e501de0dea35dc3c528891ae60a893668b03030c2c0460f8ac234022e1d2830aa11616174837c89e331646808cef2a4a158430744cda71222e2255c25f05aa0a321f3c74917010c060d081c50e89045601381151d0504deaa18d04801f004c09b87af001d0abea5c8f0882fb125414e400f82fa072c6528b33002604dc007817d1a1e0f4c1578b6d17b6247c67a42af891a17642df878903221094835936709562db467a827d875e52da0e8c3c9084a033c36f926882fb329409b8013001e1a2c0e48ba117b60c04144400f9a1204dc0078ca502fa09f45b183af19ce0f4c0e8427d826e3294007817d1666004c13e83d328322db213ec78916de0ebca089419100a20041bf85851066215c13b819107e22f741b684cc82fb0724687827d055e0fc442a9143228e2e840be94e5287e46cc9b780db02861d3c63f427d9742175449584a318fd095e12b8276801f003c68441d187ce0fba007cb33194a003c09b8b331a1e0744a378c1683a307245d0418da3ca543209bcd050d72074435c81370f720634652827d0b9a0f4c00986d30b864c842f08f0900aa494c98686ed0dfe1bec3d582b3123a13c49d0427d8d7204dc0c68ca50f722ccca028c1916de09f45ee46b980261ee40c681d3094b1b4c45c83c9031e170c990848d0bc23c248f2864b041a1dd447241378f72004c0c68ca516661a2c252813687471f54037413796da04dc5d0418d831a329468785cd16660e8c19b895719b50e8e1e988bd0fa6538c5ed418d80261ee46878ca516660e8c35c8337031a17b235cc6d507a622dc45e87ef0fa61ae40579525189e042c04581188d730f4ca929425189d1ac69dc80308b03032401844f1875e0eac5a744a9875a13c42d580bb0d6e1ae49b98581095222343e988350d611ae61d688b3117a20c43e986b184ee0dfca71427781761adc13b46af8e76046c28245db8db61b24037451586de07c41718b2b071a085ca348261026600c2007cc1719ca003c5b6419fa8c6245a09bc137033d122e2458c4e89570f4c3bd448b8e9233d21d2c48b0f0d0e5e35d878683730f441d24013802634320c5c5d507a20c6c2db83b10d3e51341f786b90d5e) (q (ReplayFast.packedGroup 6 0x1b34038842f0f1205441f18fe303fe4bba37dc36b18e91aa6a0687870ce2165a253c3cf07a60f445bf43f78232139cac185ab0232139c2f680710d522bbc59f8ae30b9a0eb42c484a707ee2152354c3cf07a62bca1fbc55307ed173e1e985cf0d511aae1e783d3181d16562ca948c836317740d846a9a49e523406d86a88bdb326408c84e7161d158638e88b88233046478a449990ba226c2f6856119f90466ac586ab09321e242f1807118420f4c2e6815107c63f8c0ea87b903fe046460385eb117a1f4ca928bea86fb217444d837d0bd91aae03884990f12178c35585cd02a20f8c7f181d503fe1ee408c86fb10ba226c2d485ea8df70f3c2c4952517651aae038849917ce1624677885b10ba1fbc44d85ed0d560df224cc49917ee2ff42d585cd0bd622dc3f78071175a2bac355c6ab02a112662ef81910bc601c40a881591fc6075464b85e30f72171c06d87890932326c58585cd07ba477458987c10dda1d8c04888d50d72323a24cc5c701b61e2437d87850b9a0f748ee8b130dda1d8c46a95530d9a13fc2cd84f928f610e429781991cb243cc24c91168df731745e1954f16211bde2f688b3100255da355c0bb0ded168e4da8c868b130f3ca7141cf97ce2f3419b88bd0fa644d45dd41bd8cd64d4a0a8c5e303a6054403885e3037a03b4079862102321ed493881d5053a257a0dec151037a10bc2f1862109ae456c3da86ff0e3a1bec15941518bc6074c0de85e30efa01c40a886210f6a07540c8842f0376070436681ff09061c940e741ff8b8e0f240c885dd0cd649c40fc895f09ba124c08a4151837a10bc2ee85e302a207543da87b909ae475c38e87390aa105460de842f0bc61df42ee807102a21ee426b84d50e3a1bec24a85a30f69014e101805700a6257a0dec5e303a618842f18589037a04643da81ff01e6026433581d483ff07542ba866b03fe0262335c0490ee906f62c481910c42178c3aa81bd0e4a562c0ea81cf8bba171c45c8011039e166c263866b0aa1073e2ee8eb4837b1d540798589037a178c35581cf26364a923aac5890c42178c0ea87b50eaa1c7c3929483117210e4a77857502991d562f185890f6a075431081bd0bc61aac26b92a50e3a1ce692088b88d57208c21d81ce8b1323ac0ab86210bc6162408c87b501324ccc024895f03a916262f181bd0c421ed40ab81510efa17740388589039e1c7c39284d9092a124c2d1c26903aa06441e488b90e724a4a2c4c82323421bfc26b41cf86e2073a269d2490035073e1268fa904a506f62ee80710bc60b6c3938723037a073c08c87b524e208e403a82430b4644cc2c484d3056612540ea941d12bd168e21784390132012c191838d0d56034a0e7c5dd00e20b6c39181cf09a6168c2cd81bd0b121d142f181d511d62354ac594df0665073e0de84c700e20b6c2ee85e3039e07540e981c12b160ccc1e495871f4a4eb43aa41bd80e20b6c39185e30246135c46884390bba07540e981bd0f6a0ccca7792830a95234603882db0e46135c21c85dd09b2124c9a387270bc6234415987b491a301c42ee82db0e461364249849504d2178c0e985dd0e4613642d18745038e07540a887b506660f2483b421d84be0872354c6ed28190c8602688d0818750940d186a880f307c49c288d1049a01e419080c30fd92346025838d28c1231e0278420915316040d191b48f0f10bc7aa878690f3004434d4787885e1774a06887923ae1e1a453cb3b09ca2ca244bcf7b01fe3b0243dc87b0a99223635186690e361c22432c8ed049d16562b08cdc85d7177426486ca843b08741758865074d0bae175821f0b29221627f921a910718348bf41ff80f6177421684ff03fd1dce3b9835e910317b42f585650b9a335a43dc4ff0eed1dc63b8806e90f310bc8ad486982a6236a428c5dd09ae1354978849310a12186129824b0c863f42428c6710e11213e03f807504a50cb6aa5954102f60cb2424cec102e63a923f9c19323591fc635293828fdb07c49ea916e8fab208c91b854c8f8b007c96847999f6a426c0b58ff48f0f1a9c384407da47a01f421d854c8eab1674a8283a68e8b1684a3e8000815b00c42c080ac885b1a1c2168bfe8def528c7f146ef88ce116c76646dd88fe013c24346cb89ba081a35ac20d0872107a335c66b29dd1aa61df939c8c9b10bc9e140cb8aa6032a31bc3cd2831183e12f89428c03326405c8b588bf70b6434a872a8b9f154c21795590c1e173c1e886010ded105e21785dd082e0684076951e8b87451c8a18d79281e46ca2b5c04f24310b461688b2c89fb131429944f183f2031a26ec1931bd508063ae87370a8d01c60389562818f0804063803083fb07f49e443f58b8a0fd20fec5c5019e12340fe44bba24644847e390f50a2218dc396831086d30bb48da42a185420da463043e787ce2e72150c369054102ce46880b28807056c0a98030860307c416c914085430db4615413586d6322a064cc33195e1d2464f4071819201c459f40c980e20a842f181d3080601c409a84fd26c622f43e985e32b160324180864d16090c061e9836907da0eac57d40c9880601c409a84fd26c622f43e985e32b16220489a8b051fc60f8c0fc80f301920c020c0d49d0301100e0388b0e86fb158459843258376105a168cb3d0e922bea150c56116590a561cd938a84371b74365806e8403) (ReplayFast.packedGroup 6 0x2b7a061c149028e2b3a055c02f041202ac0a784e7001e4d4445e87d3018608240a7802f001e139c9a888bd0fa6558c0c785e303ca0f840c082e30782074c1f88365219209e41b387e3004e03ac132826d0c050ade132856483cb0794104802f029e003c2739351117a1f4c0558be70b1230820f2c209029e00bc05581e5001e139c9a888bd0fa6030e06183f083cb08240a7802f001e139c2ad85ab0e72558c0c780ab0bc6079415b877d22c90adea7d8b8306da540430e8703174d0796ab183c50412053c017800f09ce4d4445e87d311661f642d580ab0bc606040e981e5238e14540a087891a0507960a08c148303082405581cf041200bc0a7800f09ce53749a8414f81562cfa0a0c2e306de07c418e94db1f41030e1b58c8c815708242d5802f02820604273800f164a4e4c3b6956301862eec017820902820604ab180c3001e16ac2738b250ec64e4c055811f86ce2eba055c337117a1f4c458889d0b56139cacd86ed164a1d8c9c98739238e0fc41b2811f0f120b8c1e08b7917a63d8c59587e30bc2050c0a78297015607e415b411f85c62dec7b187e30bc22f540a1814f052e07e41a184952259030e19b85ab09ce566c376800f164a1db439c839b0186047c3c48bf3170e0f9435d919b27f2079208fc8bd0fa617346458bf3170e047c1be40c3866e22f43e985ab09ce003c592876d09a2471c64383f106ca322c36a80c28737003c2d584e70e720e6cac58789031e459428a8b7c87370cdc45e87d3116220dc2d584e7164a1d8c1e985e3004a0ddc1f8836503a60b8ca3483c107c63d8c8e5814f02aa08140e282a51656036c2d080ac830308240c0839b0b56156c9b188bd0fa60f4ca718ae2873700bc5994181841216ac01781811666156c4b482618eda2c120c0c261028208240178b330b5606043c4839b0a2a2b4a1cdc5ab0ab64d8c459880106ff2cb4a508acc86fb0ec445185a284c308240178b330ab62cf42d59363126e22f20a0c2090b5600bc0a084e7066e003c592959b117a1db437687d30d0609841be42b7a25a0d0a130c20902820cdc45e87d30d0616ac273939306fe2ecc19b88bd0fa61a0c017800f0b56139c592876d18561b541e38337117a1f4c34188b3100250442d584e7005e003c59287630ab61ce41f8836516a2171c5c083e305b21be413083a1015e0ada1bfc20902820dfc1d88337117a1f4c3418c5686ff08242d5802f001e156cab34141841200bc0a08afa86fb0f4c2d58c551856139420094e317d654045d941418b5617341d5836d07a6550c0a04209841232c21aec0bb0d6e1c6413a94a502150826104862084f30b8c1b787e3052e4932104c2792ac62c3cac5802f001e329c2f186cd0ade2f0427380bb0ab616ac3fd82090116530464942798bc61ee4ab1802f001e156c2d58f1506ba047c13c958b0f12145213cc279061a4d221aecb0f2ac6178c1ae84cd0e8600bc007833711661f642d58c332a36327a1aecc33005e003c657803d193d0d563b1836685ff127c74742938eda14a2130c29305220e6c13081f3052e0d7215ec02f001d09e67b58c6083030f7c13c40e79d022e1a065c3d307a22e62017c5e30f7200bc073837f0df63c540658b2726ce4afc0a1862306aa32ea082c3d10bd1039e0178c9880e31adc15e402f9e2a032c038802f020a139427380e7114e13ac57080f72a5217341d6940d16061bb43c940e781ce04160178f1501960bfc082952906fa0eb40c084a919120dac24c93f4830354a40c0837d80e22b9c5f18bbd06d61a0430e42ff805e3c542d580cb020a0dfc17f83ad191a0dac9fa885d11364afc44042ff80e204145f341cf86da3162082c37f0b5600bc082939300e2073a082c02f00e216ac1bf810515ce060658383ad079a0dac1be83ec820b17342f588bd0fa62b8c1d68c7d06d62c12017c621005e039e2738f1501964afcac1402f9962039c78a80cb06fe16ac0388bc1161e0bfcaa98c61005e0b5c376810506ca03dc1f282cd253e0e6c3f1837a820b16ac2e685eb116e1fbc05d88b50ffa177c1f28181020a564495f8c9285ff554c2d585cd0bd622d43fe88b3107a0a841b88c330766327c630812d05be0b5c0c282ff1176022c0f394eb1925039e03885ab01cd0dfe78a95290195039e37b8c5d01ce55da15ec3ad2a0e0dfc15e45ad85ae1c04642459584ce01ba2b2c3e124250ff61b58b8687ef0f4c5d5421d8006087215ed37b017a530a104c56507fa08220a8c2bd22664eb207dd0b701f63de208cc15910d2082a065c1510bda0fdc065811919be16543119363117a1f4c30b8c0d0b1201c45e7459599e232fc5cc83b10aca497a08cc15119be0fdc67780cb0bda0fdc2e78b968197046406594d72b05032e1fb85ed02a21aac03885dd085e032c0ac8cdf19de16543bd86ed0d71032e1fb85ed02a21b4435586fb07da032c2d68cec8197217444d8855228633bc2e680cb26c51b461d683b1179d188e2b28cb4815b07140564515878a14522fdc36d0c450fde24b83f689a7465c26943198da217ea184c31906110a561df82948eeb0efc82a403d8ab200f21a7c34f233d0a9e23782a68eab11bc9aa434184be0d021b3c3e10f950a6e1b3829a83c70b5c0f147398ba6202a276c0db02464dd20ffc3c70daa1e8a0a8c15107ee046465d84ed164d054678a86212ac6)))) (q (q (ReplayFast.packedGroup 6 0x15240de88231d8e423c048883c8efb07542e3878907ea21ac3df8fe302b21b547ff866b1d8e155404881a30f1a128479746f98c223e942ba81d507ea1ed436685c707921e243dc819106e20f8ca948fe302b21b5437c866b275a0bd4600801106ce1e1a1fac1d511ba1df41fa48dd891a07543dc87b50da6002c75448db91d60b8235ac6cf0d6a04e246cc0b923790dee1f293b906f5235e0d193b90539187e36c861e91ab0ebc468c9d900491f2e0e187ca917b0dbc48948bb87a250b49ab48b7a1ba22dc873871321c922de86e88b70e22438a45bc70f21b922d645a88b71d2a11947c448b788c6118474b48b59d263e1c2338f8490c71b242258ee88d93161431c846108923b6a31cc46508c618e22c2c5852ae6119c2289108866b0cd486a44538b7e0e6a154c6c908a6218c15448b3a1a2436c24e8f3087b72fe41ed8b8a9163192c30c46c988a61b2422c84411db51b26768844d21dd098e1e386c904c5229e81e841b22ae24920a0c3bf0281228e1e9913a9143140409e42ad852e0ab4018489b8ab2226a2bcc5690af113962ea83df278e06da14dc145126a139414d489b86da04b453c489789d254c2269c48d0bb2464c26984d8855f16f415793768d271a4c92e9192910316f478444eb87b6037c27593a68c072204301817b02f23a62440cea71ffe05dc7c8487b873e000c18e486b8e7e0db43e0861183861efa017c02f0c21163e017858e90d300bc58044f5805e13d242ec02f1a2513de01784f68acf00bc2b3483d805e31a241dc02f18bd20d60178c82905300bc67c480b805e33123fdc02f17191fb60178c908f9700bc61847c1805e314a279c02f09e51efe0178b348f5b00bc60d47a5805e34423d1c02f166d1e4e0178ccc8f1b00bc65b4787805e332a3bfc02f16311dd60178c3c8dff152437f93c28af317542bc43758baa0f441b5814503f6477c1ba8ef4843b0874a8082d30efe1dd41a083c50f051cce2fb85a4843b0d040508733031e0f1410e87b28f0703dc0e5477f8e0654023bdc3d312711dd612f950b22ed0b363e1805905f50a0e0eb828305991d463c5878d00dd1d1603d843c8b07131c2994553a8e253921b3c5830aa61d141b3845921f91d16232939e8e7f00bc65447399d7242640808f22851b03fc7b9407f904601fc8d041c5878a07142c0828c8e034e6c03743e787ce2ea237ecbe711ee33ba318c5d90b490de61e98378838700bc0e1426184c22cfa2f5c02f0ea117163b68b868b4300bc3d78caa85ab123497f40f5831e1c0c07a421f878a063c077821d8e060b5412f83e105ea168410f821d03be0a3a07ac5dd1fb203d420f85c5091a1d1426e84390b4a031427f85ea874b18c41d245158de2145237dc6ed1e351bde381940c8ddf1a4c96846e980ee057a2d0c2d523090f563c287831a350c361868bfd07aa318a0cfc76d033d02ae2e880aa826f550c09b45538aa6168208cc3e302311b6eab29440866f064c19b460f8322183a177c11d05dd1b560c888348da3177446a4279905204f208ac1930229010e021827881cf2eac0738ba08d97327c2038c928d63031435846c58dda06a205ec0bd15b11afe09184d323ad0bf67e282fd22350fce8df83f28d733fcc85885212151067e0cf8e808d57088c1ad44a58b122b6c252468d89462c12341c70328f919d6978867528f50ade0ca82b6829f053c5914681a2920a2201cc03903d916363c083118bba123436543018b1a0c444f8886b1325078e12f83010d8a078a31cc44d221d188e44b90b08b17162c7f4432ba3460caa310c6910d2e01ba0dfc191037d18762e3906b1171152643d854884cb099497c46178c1a18243bf460399d23ab22f6c68d245117ae09c93208bd3028401842819022451c41c88552b3d00be0178f1484ff0a0413f84bc8bc71db461542ef8e7e0bba2e7d36d17a517362a780228b9718c435f44a5875a52f2017d58b005e558c25286208b571b5ca2145a982661dd22c1c5a10b0501fe03f84d68b470e2c9af45a18b421bbc1b345a188aa11842318ed08b0b3b8cab9844f1dad160e9fd8ee08acb05a47e4455b82264842136c26d11421eb2011d54700463e3c0b88e9a826f4fb409b426d8ba209b2294d44f0b2d14560a3940889d720ec92b427384b2162456d827289cf1564a2e44e590aa160c9e744d186da45b4a9240538792171c8978052880313a420044cd86de27ba254c08109b10e360f8916f0fda24041c644998b7644da15ec5b7057910067a385771e1905f63a98133031e1e240be8505092616921d9c56928350e862a4854d09fe24443df439b878e1b6c31f87a286fb53342d24367a1ea445422e8ee286870f1c36d81f482fb063c3c480d30ea604cc21886910a0a120c2d2809502f90cde12f83e10b090c462c689f10f490af61e786fc85270d0435d820684f318e4188420984122d340968b608413049c0948c42805f16a401740ab9d020524149402f815633bc19b8343079202ac13c802f057a156c1048969116622f43b1876d0fb21f4c63a8cdd06ce05046058589179900be13c80ab005e339410488bd0fa61a0c6224343815633bc13c80ab005e33942ad861719d90cdeacb80ab16ca00bc055827919ca082445988012942337213cc0ab193109b60a4876d22d108262e586e883cb0dbca424181879e54920a7cacb26f6) (ReplayFast.packedGroup 6 0x335c64983d302ba2f1c89b85b5198105760ae8c93028a2d741d787870f5e33540b18c03121200920b1c7870f5e33546498cd704e2194c61f415d828a2d7466b8c930bca32ea0a2c78719ae324c0a28b9301ba12e442a81fd00562f1a0a2c1c90f0d04461e9827c81d705241b584e681bb037465d83d1000203ac667941906362d7466a818f0792335ca378c030222540c5e341118baa13a41e883ad0d6e0a241bc914b11d2215c06d86ed1062095c1a240eb99ae32ec3c380eb0f5e3352075ca5101cb24640c540dd98d60d6466b409fa0e24f42041cf09019a229a02fc23100be08cca7c83490462017c119809f0a920d9c29f808300a6498c6e980dd0836014c8e482d481bb037472f8e6708c6350a041c2310466027c2a4805f0a7e0d9c1a4808324c6374c20d800106a1020e1188233013e017c1b383490106058c11291a1053208ac0d980f70e0e22d407582e106f6039401987e5103255c41b881ff05e242ec0f4902a81d71c1c82e409f82c608ac1a48083234208c402f8365013e509c29f878701d60724383815d028a044457e8b530ece31920aec70701ee064458482e101ae137c26280010e6504461a482310106468411581c90e0e0574110820502860d945ae857d07b21e1407b8191030e0ebc33b82dd02220004170941901ae458c61b415d98de32545908b5f0c6e32fa075c2050692335c6358b9306ea324a04fc05f01d6177c98383490106058c8d080eb0442027c102814306ca1d8c0ae833f10862114400891710b21d8c0c882b107f20dc43bb8883192a2c2430d828507b22efc3d48577248d05761a48c6a81d7027c1a4808300be08140a180eb0ec605745c2855318dd05761b2833f108e2114409885902ba53948fa8c9482bb0fe45c4409f8692020c0b1822500be08140a18365013e498c0ae80eb004e1d8c0e18b4116be067c5a941c386e253bc179419f8baa4eec8ef409f813e1dfc0e48ac8813f0d241028143013e07245ae409f8386027a0b1c05f0cf619e433a4145879a0f4c637411196422bf458a8ac907b20c2a075c15d0236151c2eb8786813f20f43f6857d0ee9017e075805f046208cc8b9848906920894041896d013e1e240b1816110360dc408d83c306a240fc837409f81d6017c118823322e612243d98349104608cc19987af0c8e0d24411822b02c23dbca02944708ee027a02fc34900be0d2c3c787b480bf03ac115834922e608c41198489010608141b2870b12da003c088816302c23dbc08d85e105c21edc0ea87890792171c02f411182861e8c0cf886881d708cc1a4820502860d940758231090e04447ae81c901d608cc1188487069208140a1836518d605146648b5f192a0ebc2738cc2828b067c0074111901620f40cf879281d708cc1188548813f0f942d6828280c7097c1df81f105a60d0c03194a6811f1cb434e876b0de9023606483d1005e0eac1b6808d19fe03ac6098d010baa0414a92885f18f2215437691471af2036c917408d819200bc1b683d1075606243a487470e9604b455783d51a3617540fd8c8b05be50fc5548145299e0cf4406880f0a0e1424088808d011e1dac3de884b013e1a841cb41fb805e1d24064821f183e346c1e8829703f635e214bd1470e19087e1e880df2a4a21548a38d791a3507ee06d80f18e0648ba075c9191a0100be57d80f107ce03ac62b8c490b6603241d88297005e2d4409488d1226e2faca238bb2805f03c41f381c9005d03c601785d901d6315c06480f116a231641d881fb123230ac5f5821f176654ec47b88550b863112075c0c906220f9c1e88c5718aa31242d980eb2aaa2ecc18d869f2a723112188c02f039203ae0758b50852f0f4c62c40f198ae312406483d102524852075cc4901925284404890f1002215c3ff914702520ebc62b8c55238e248c456893d26fa2fac6228bb30d5a30ac16983e106820844a7a81cd0622122c9148b8101d603c49cc8296862300bc2de831086b31754495434b8f7e217483487a506b21f2c1a587fa86b315841ac81d28ac3070c3e04359906a014c00785eb0b5d0d2e41d834b0b410a5e14b8359006115262c286c90c72218c76c45319b8e40b2264c751041d0fd6861870f21890d462de848d0c610d2e4178053001d0cce16b934283ff158c59641b19f4634520d0c661262500a63cc80291f1e05cc7d641999e523bfc0b68f0482af093c12a834b263505469688fa68233014c26b81bb0bf24f0a08ac3c52a21014e1fa81d50c22177c3dc87b50f120f242e386cd02ae10bc95f81150362014c1b883e30d32120c335824303f2046426e87f309261324abd93ac822b066421781d50b8e1e240c881bb0a6212540d0866b10f9014e0ea87b902ae10bc1fa87b50d9a4bbc0d881d50f721ed41fa86cd02ae066495f842f0b8e0f243c486110bbe0644335847d03f2140426e86d10926132402994df0e6a0f8c08c875d06320452029c5c707921e240ff833300a60544126835128ad06c60ea87b902ae10bc3da86111fc606c4a0694df0ac106662178a6c82af1b6c2ba81d50f6a171c1e487b910d618440c88157117207fc19986c10e3a426c1b883e32a523f8c0ac93ad27860bd421c819882af1b6c2ba81d507ea1ed4366886b0f7e18443cd92910df2433486f877d29be15240ab87870122161c763454983aa21ac3df85df26ce)) (q (ReplayFast.packedGroup 6 0x3f4c7cd86111ec102ce01684791d5e11ac1a3856f01660a9c12782c30fea055c1a4836f1fa605a47cd805911420fa2153ceaf01d23d7c07f87be816700b423c8eaf08d6409c0338347205a196428e842b10e2224c0748dc70f4a1cac2228e0502023c2a016c347205a00b475782bb01d100b60599023068e40b40748363067a40948139281046247ec8199011206a1cb41538347205a196c28e85391fa600b419c88c081670d1c816836501d20d8c19e9025204e4a048fd9033206a1cb4126865722e641ec28e854f1fa6191c198902f0ede1c4c45580b2868f0d1c813845f1d5e11f407483090a76409222fc0e90bf2117c3dc4461a40a111a22fc347204e1a6419f43478bf211c42ba4335868e0c12189c313066a434c29290e0866b148419a445d875e50aa22dc2310466070a22cccef1a361af45f3445786de4f5222ac915113e1eac37d852688a321d421440d18ce20342227c0c7193d11361d788968897440c0769128887f3ca478285211e49024e21f8092889310fc3424447887e13d2222c43f09ed102621f8408881f10fc207440b887e102a206c43f0819110e21f8566885710fc2154429887e10a2220c43f23e1109e21f8426880f10fc34443f5887e13ca05fc469017d0e8e22e80be872f117c05f437b88b602fa1bcc4e3017d0dd627780be86cf116405f436388ae02fa1aec463017d0d4e2ae80be8697155c05f434588a202fa1a1c44f017d0cfe22680be867b112c05f432b889202fa188c447017d0c3622280be8617110c05f4309888202fa180c467017d0aee23280be8573118405f42238f12088a156c3e3055906862ee86b480d701ac0d042b397ea0c320fec1fd05650a362a086ae85070e4443d427383fa453a0bec1fd02f90996274835c8447063c30e420f875613420f3cf7b1eee3d5a076c455017d031e2b180be813b32b41ac8d1881231f1c290851f1ff1021e7f887c70a4642ba02dc091017d007600e809d00b6193c3df808726f21082043c0ed041e526433d864f041e01bc476809d0f7e016c91980031ba603b400e808703ce1c749908351015e140c0638aef161e1294571420f91da02743df85d90c9e016c9198dd320e211ac00e82250a9e186c35386e3022e046c10f40ed803a0274001805b0c9e03b42108dd3010e12dc13287bf0062176490d850300364de2076c09d0f7e193c02d84210bb2193c02d80031ba641c423582290446007410880ed05820aec2a78087041e53e412e83510a06534c40a81ca841f000c9d19479065640a2101c50304b903b6210820f0519007600e864f00b6000c6e9809d058603b415c88ed20b619ec101806e841f48e418083f48407081c28183510f7d03b600e82bf11da000c02d8dd30c9e19ec25980f7163e081c281811d0616083c81483c103950076001805b1ba6193c114822320e2089404e88ed003a0a0c58f84cf04061ab406d846b0a9e021c0f3830901da2cfc5698aef161e3a4413986f115c63e7459c43098062045c10f42038006193c02d82291ba6088c838822511da0074141846b0cf6153c0438203163e4c8405080312a6e0c2c0e49252850b162c82084bf0a96123c3b8428388d6153c2de84b30407133c39587a5050622da00ec82300b6374c838846b044a193c2a7822306220074196413f8a7e150c90d401d80b6193c0018113003a029c0348309027e080a10fc21f05090c4615f835310450c2e28184cf07450c0691c87110e26431a146c72b26f21e92060d099051a3ae204ed07108d60894327854f0446030404e92bb0659027604e907108d60894327854f04463ae484d81711fd90276060907108d6193c2a78223013a188c0bc817b1d364aec141409d813a0306112864f0a9e088c170873900b6374c83882230c9e153c2358225065a0a0c0dd80c1247e3d9c184409d80b6193c04e8420843f087c301409d810e016c05080310006374c838846b044a193c2a784b5013a087c30182f382362c7a04ec0a10c9e4bdc04e81f10fad0b7e2fa8582856b2c3c1b68afa856301cc3ef42a99ea205b47ac41ff809e07fa14bc129193d0a16301855502da05c474e4283909205eca68427dab1209f40b681771d5509f67e28f9502e23a7a138c367091202fa0fdc1fb1949095e27080be82471afc12e8122844333ec0948b70843f05ac0b9816f1d41082e24f93b683ff4864458841c83fb16fc30841fb8ab2327a09cc6cf02721d44a9041e9910a04e20e1c4870a9202fa0d9c72d008505564598f2b09363cb2010c6cd0f1e1c2c1a583e30366008400a8155041506fe24182a9017d06ce24686d3079253242e381910c221e240d985df09ba479406284c10eb906ce30883c929923e94948878f0e160d2c96683c929920f8c2e381910f1206fc0d981c70b4a47942828117023a257c9e483a706c60ae478c41b38b2606cc06281a3254106ce3699040833f0c0405f418b880e02fa0c3c52d0afe14aa0b1cf3b07fe3f12075c3af01d505761b7851a828b0abc990869326f1020e36f83c701064c82047c36b07a60ec4328830b0a6a3a2c451808f10bd037635b9078817f2c7466b8c9307a61e1c0a28b5d075e02fc667941907de32ec42a8857097220041f58b9319aa1c1c60185130aee491cac78bc7015e0ad205fcc93028a2d7466b878702ba2e4c06e87af017e33520aec14516ba) (q (ReplayFast.packedGroup 6 0x5c601d90a521620d9c760415786a6016c0c14149918a0e32095cf131aa24e442e54125891a51f46f8866e8203191c46340ff83be1c02068c5d7228e13b46bc40b38346087a053c20706a2080c18a40a38b060202049c0c70125026e79d8e8d06023cf2049c18b1d9d021604280931f0e0cac7c1409385720d0c7bf40859f0a3e0419e8f8880d73ccc79e837b1e7501a676f83091dcd019e2ec806724ba4d3a033c5d90ec24d3490540658cda4b9a01dc03b06ba03b475d403b9d7e0e8c8514037806e3afc1a290a8806f0cac1ae8ebc806b1a74035866105462382016c0691d5e00d47e9802d02e240aa01ac069005a40ac7578035204a0e8c240802d205601a47578035204a1e846d9808501d205dc0bd8f9b204600ec785849d020200da01dc11300a208dc01880a3060a0cd4991403780d23abc016902b006a40941d1817b2046017c80881771f3603a4042803b006e46ec194834d088e40d4448888f0cca4634479840b081a156498b403780d23abc016902b006a4094a0d83a2806b00d481680691d5e00b48158641006e49e40594037806e01a475780e9005a40ac08080ff1e163d7c82880b2806f00d4816846d204e01a47578067005a40ac0bb817b1f36408c02f90110cce00dc43b87db0136024a01bc0691d5e019c2144035806e029c46588d3117e00d403240a781a200dc0348eaf005a40ac18080a70cfe1e846d99459080e18ac3149033205e121c09f84ad096603a483584cb0a6100de034802d0cfe196c808805f04a900d60348eaf006e00d40d68f9a80cb49cc0688065202201a4757802d205605ec02f902280cb01a4757802d20560c04032817709864c3c0498f9b05320ca42ad81a311b5029e05380d18cfe01a40168270814f01a4757802d2056029c8f680b382ee3e6a053c0691d5e00b481590330c56029c0bd9022814f029c813808500d23abc016902b0602017c80880650cb6516446588bf261e05dc1948f9b00b246740dd80d925760b840e487be814f01a4757802d20560c040338659054e516204dc035035901b6915842a80d301a41a3814908de409c23d902d0cb2013c05980e9005a40ac3d08db300da3e6c0b68fd300ee017c118901110e621dc43a81db00e6229446984430a1e049409590330f9240fc04d80310236101c3858713205e486c3cd85f10f7501b60a4804f00da48fc0348347029211bc813847b205a196405980e9005a40ac7e98fdf10ea234c007854d11924994819406d80d20d1c0a4846f204e11ec816865901d200b481583172066029c7e9806d1fbd029e034831720660d1c0a4846f204e11ec8168659016600b4815805f202201cc215806d90ea234c46440698292013c016902b204605cc0bc8fd31f3601dc0899211247e01a48ce81c90c2101a68118069005a40ac0bc8f9b02e63f4c0898149068e11ec816846f204e196411888732422069c0d28077009e48fc95d887511a622ac01880e906520b8c18f91ed092e4cb414386a301a240d4ad285ff28b101a6016902b02f23e6c0b98fd3022605241a3846f204e48440d2804f00ee00c43d08db300e601b48088f5f0376029c034919c829340940598347005a40ac0a48f0b02ae409c0d7823110e62294221850d1f364aec4bf8f16846302cc2208346835f00b41a3902502923c2c0ab847f204e199c11a901082af0d1c0ab842f0009055e1a38475205a055c3168347005a40ac3f391e11f362334828927f034646347e98497081205cc2859023069200320a4d02501d20d1c01681491ebe06bc23a902d1fc2463446684072a6614c20d7d02502923d7c01683470166409c23f897f046a408c80880730cce10ac43b882d207639f44618329053223ac7e9414981d2127405780b3068e036c9038149000a10bc813414980da118421340b385d600b40d7902302923f4c02f90110a3a00141678231204e198405942eb82923f4c1a381af20461474002846f204e0bac98042318a3a00140748347204a08c478582cf204e11d4267833920590b3e0d79023068e00b4211897e846305247e981af20461474002802d205641447cd82490fce40b20a4c347005a40ac290902708ea40b423790250c5a06bc81182312022196c28e80e9000a133c2988449119622fc0a48326835f1474002807501d20d1c016902b0f4236cc167902708ea11bc267902d204a40c4298862d02f219542f384491f363c2c467804b0142224c0188117163e0fd40d7849729e50b3e1a3802d2056147c29090351fa60fa41ab82cf202220ac039866708a10fa6016902b0a423f4c28e930100090d2618b903285d700b4815851f0a420bac81a4347805a40ac1a39027065603a2158c66705610d1e074802d205603b415c9025231240b219cc5310bcd0b3e1948357059d0bae1a68fd2859f40ec80842a7a486232a016c5f900590a1e6e3858e82af1954059c4cf206100b60169283204d00b62b780b3068e108c0df902501d200b4816851d012a025c3df8157054e21bc8c68fe11e16028401885dd050d0a9e32c8440850f14040168347205a1964211862d0f4221bc43a918d11a6112438585310e2613a481791e7008a3e6c08985511be21ec43cf82ea82af1efc1a3902d0cb218b40168f5f059e481c308886f10ea0a1c8c688d31f36112402284e923cd02ce01684791d5e02cc811816f02ea) (ReplayFast.packedGroup 6 0x22a403d811a8167008412f82d30d7603bc03e83c50b82063c059807b0592026401883990862033c1658b1f0a0608040ef87b2840307d42ca40cf8e061eca059c021039209740b082d3078a02cc11e8089019e046a059c02104ba0724150826080fb008405981c904ba11cc10082d3052a0a2ca40824d1172044c335807701321ebca6f807c849b0084a40811306e20a541e2957d252e0104126428b8042080416985d70cd60a2c0de92f507410a2e335809500421d3c2178334840300841b882a10392003c169819f82c245447f640b3852a0084059825d06e20a8423981c90b8209840cf839b0d760b4c12582930042175c1e2923f2afa0a2c45c94df04010a4e0108335027a087a130c00f02c21de4189419f8d9a067a059c4730d9a09741b880b30cda0bd2059c021052609741b883c503920a5435d82d301de10cc1d9803102c21de405991770bb61e6c38240c384c2030c80042f585a6094a149c02104ba0dc415084730f5e1b341498879052d0a4e3668371054219b414b425d84ba0cdc14942958bf2008212bc29504ae2c9a0cfc485033d0b2678182c884bb063c12f83e1078a0bd410e9501115e09721c5d1a500410d6e01085f903850046008869a806f00dc760833f21550d5e24685dd027107560ea90b0869b016c1ba810a818309540608739109e0a2c9a1923c86931aec1098030824b07242b4842f0f0203cc07b81bb024a0cd44409377055e01542784347904235e219cc05b26b10cd62808a0a862f16cc5b4425784ae0c5a17fceef1de60ae477342e9a24243e41bd911a85a30754096429fa176207c5e6423586ba0cac0768eca811b0b4404683e683a700448c141b787a21a040db41afa56e4c720c2c405011619fc13840bd817a2b1a0afc14709c9046e020813708fe1b7408d866f1106108208dc137008211fc00780870c2e231a023c8f51221010609b81c926b611d404a8249046a010417f90a1212a42140bc81730cce01cc7d78fef08523d948ce4041826e09040168249012a025c23a81c9008242ac84b817902e63ec47f881a3233a044c3748f250806071419a8495277242b4446947c808304dc2ec804108ea4d6c0088249046a090434c909b2132408c841863b008e199c03985fd0852427443792bd0dc21e6c8c6926f081d010609b847526b617040e485d9031e010403b81d3012e004412086910d321d440c2815f02c20ba408d85a509261ecc1e4895f27de242c384925a830b1d441b285c1039217640c7807d051a169424a8493080601bc1508735064501f65da85970a02081c03e895f0f6501061b281370052068c0d7817321623ca424e8041046a090434c81852111074e02580772496467428e84350652100c008823504821d4424a802d0b4a18ec02388a10a820bc40f68817117e47bc81d84410cc642320d7cff31e0a1274020823504821a647f38185805a2c9ca288cea826f074c9ad8185026e09240d7817902e60a7c9998fef06163fc214fcfb106163eba0e9c1d3007e07560ea80ed06f642ca0ead0a30572429a0e9d0b921620d8c19e82ff0eaa42aa0c2d35b214a04dc8558309216104de03d829f263a072404c92d1049208d4abe802907160e24931854506b504b685290b906c642c2078c12d183e03dc078412d80c22dcc5f280b7195e0f3c2fd8c5680c307240104053a5a20182010c7b90c221f0439f81d506da0fc442c87fd03a620a4096805303a61efc09b856f030a1ed4045805b00425302134c269275a49b2188d35b2af2231a153c0111fa102462ac8b2c810f02440434045808a23348c688191bfa103a14ac37506f233aa139c323052a3e8201dc05b1529004634b80110aea09ca008c01100760a9c320863d0d2e436c87b85f9222e05cc0bc83a3200e3f249998ee480231a5c95880110d2a1eca008c63d0c8209cc4408643054e03a4188863f0f1e004422980d7067243cc19a8f3a8673035c1f98f3f0e9a3cca139c2a70c8618f431f86950d2e1ec413980110f7e03a400686db05fa1582188c03b054e190434b8311048e426219ac4a1064f09bc5e64311a196435c1d18ec485d720948f4423386d631e20d7d095212e0c2c84d40fb8aca06ba051c0a321e63b341a290ea8147028c1d18311220d028e76b830b1dc100ee1228249054e190434b90a3007637e48588dfb05d64bec19c8245054e19041248697007642c46fc90a305d608cc97d8dfb066a028c07d82cb0f5a0c9c605433989fa15c219ac641048a092434b803b054e42c431e92fb1e110c9e34b8249054e0c9c24b86410c7a004422980d72a7e0e8c2fc881e864f1a5c34a82a704920914193805b1d7d0c9e59c818b0c7a2cbc35990b485d73afc18890a8854f0a9c34a869705d60c5e675837916710bfe2fc90a485d718f43208695054e22043d242cf81da0d9c2fc8eea854f1a5c12b8375164e1a5c1ba87bf0c8218f444042a385763f2c0b49008852f0a8c14b836706c63b22151d0cb1d8a0e5c86c42979d860aec86742879dd60cfc8884237995a2f0435b8c9880d301a48868ee7062243e2118c36706ba43fa034c06921e20cfc76a406986ce01a2105c36f06450556459820b02a9080e1b58bba83b70ebc1d68b46835f445c8859467200d06b677082ff1dd5069e2fb8610834b0a5c5ac41839ef23dd40768f7a82ef3fdc7f982b91fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x445a01acf6920ea406c01a9072800f0a5400380851f460c2a003c0070f36010c02580b48087019414a8089087201ec02180070f36191409e82950d5a000412b931d01321c7439387570dd64a340299461022a22f44b6873704be01fc58f90bd0359010e05a807b0086001c029c79b027a1ab4375928d077e014c0ff40b580ca0a54044404b80f6557421e4043852a010c39390b08087241c003c26f0096182414a80650c8e09c403d843d04aa1924313813d0d5a000412b809925a24c74074804300d600cc0d986e704d604548f58817103a1fe40ff854503b2396c87990051f8a0bf429e851103de043c0988f85016a001a137c04b052a0194323872705a107fe06382fa83a73cd41b18f40835b2d2c60f84111825012e14a806500961c9c044856b05a1012e032829500960226ab882708097095c2b5807b00ca04f414a800100960d842a29365085a4b4402681b30dce06b429e838f01124c220d9c361052a151403d9365085a013498e8113027a00040de81cb032214f47f181c72ada0a841b88314835b1b8483687f08097019414a807b035a1b8437283c703fe0264021c255006601340258042835b01ec30986a50d4610f49c192f5263a1d54019804d04aa010e07481ad223a3f14879872d0a22010a0d6c0c709760dec87d81b31f79021614a81250ad60d6a01bc295006e207c0d6803f06b500de01b808503a6091c117c2952161074e0428037052a049426d804f083a192c85882952236445c79d80e904de090c86b8bcd05f209cc6224085806e2c9c14a81d3024a013c11780fd25ea0212117cf39067a3d020e9c257006e0a549ad872905e500de14a81c303a6095c394803683a72c9c14a805b1dc106b69ad84db054e0a540d6834f220e3cec0749119222e09bc31a865f06a20a44394822f03a6424488e82450c4a0cbc86b435180b62b8a1a7c287067e127c79c430b8146049412382f285eb062c06390f2824b0c2c09242f385ea0bca1a4c0a30092028c97a82148687044c153841e86131c9425e4235818e0d4c67a40a3814608d405183431d9e0c2476c434381460cfc1b390ec866f12f440f8b27216203f4794429f85220a7a189c81f164d0c2e18582b906250c2e185832b01da43ba185c30b21e90cd65698b4328322e3a18ad0cb21b20dec86b430b86164422189c12506860dec87542e983b6424a0cac0c3032a45d2068d14323661bb4068425585d2112c15c836322010076129801d04a90c36128825505ae208a17dcb6919ba33fc1628b2c85eb0bd419580ed21410bd6854830b21450bce85590b106124292092c12521e643b419e90fc824b0494883830d222904961848363221d0086092802085df220401040418082008209bc13700410b3e167802080cf019c01040d181a20082053c0a700410b7e16f802083ff07fc0104145828a0082176d18f00410b3641380208597482c01042c986a20082157c2af00410b062bc8020857f134c0104297859a0082149c3b300410a2e17d802084c30fac010425d8e0e0082126c6330041092e30c8020844b0c540104215a3260082109c8fd00410806337802083eb12e401041dfaafa00820ebd379004107269bb8020837f15a4010419f8f5e008209ec5f70041046e2f98020822717c401040ef8b820082067c5bf0041030e2de802081830d7489340b39a361db4645407d804216f436c841280d301a41e2825f031e084406094af0f161cf41d382c1057e01f483384d680fb01a4109821101660304a5780c30d7604f40108069042608440e4807d016603041e294af0186467427f81dd0d7623d421692fd04e208a425540c380420f1412f957d0b0215cca7e854505820afc26b40c1804201f43d7806904261aec1e280ef0dd61c142c0859e8167008403e806905a608441e281c90166033c2558229044a089c0b0800f0542030406140cf80d201f40598213078a160401087af019e03be10a82d303be529c11481f503ae1caa067c50305da1bac3a040b384221de2056c42f08fd01f6010806904260b4c10886bb078a097c0e4818f05420dc406780b30b3616741d382bf015a140403e40b38042072416980690422085410986bb01661de444180ef20ce15a498a8099022503be010806904be0f14067818f0422072435d82d30426085405994af0f160e9c15f82c109ae01a4108877905a6033c1b88213078a15140cf87b311520a2c044822904e102ce010837105420f140778161233a175cabe93c90236151c059819f803a1d549758254816710bc059411b804215a48f4853920ba044e00881be81df00842e0818f00fa175c2a585690132000400885a504aa12344768296819f0084034821106e20a8410a8213078a097c0e48393073e0bbc1a780cf0fe603bc1a440cf80420b4c35d83c5039255f49e4858105da1ddc03e85d70a9615a408d80b38132004414b407d833e003a034c25d06e202cc03e82f50402008412e837101660bd4169807d078a072403487b30e4a033a034c0210392097414a80b306e2087c169824b2792136c2e0800300fa063c43082cb297e1ecc17986eb011a01a2067d2fd22ed02ce01085f9004201f412e83c503921aec05980cf290201dc08980992afa4f24217811b08fe080634c87b28237381447694a6819f02cc35d842d114200841e293c92afa02cc12e82d305de) (ReplayFast.packedGroup 6 0x37ca558bae813f04141e083670002031c01782b7031e538c42a885b228e1fbc9ab800f06c633bc8d182c9051613fc07d81a105dd00be15b810500b601845ce80c706ae15b45c083c106ce2e5c0828061173a09fc5bc94e310b61fbc42b87d92ad20004063805b06f6101407d81df02422a1c28c836507fa00bc171809e81f7044c02d818f015e12dc08180db0ec24c3407d89290e46188a1bdc113020a01845ce827f16f2538c42d87ef10ae241402d837b015e040c06d82ef0e3a4c321bdc061097a1ab43028ba884ff01845ce810505b20f141b38b970ebe545c838827e86cf125c1bc8361849a0bd21abc061171d0bd614a82f4856f01841ab8361171d079610883c103ca0dbc17182b70fc6100a1b0c06102290d5e1ef83d1196104160f38105167d079e0308ad2820b17541ab8b2703ce0d845778b2d161e2cf447f83b126e20af4a91942f15f6041457186ad0e862c1416c84cc86c70a5406843618baa2cb45878b3d11fe0ec41b043578baa0d5c57781dd165a2c3c59e88ff15ca0d8657d81050d190d5eaad81f515c621542c48b0e86a30d4c246838b12520d421a9c34302490d4608982d11db209c438f84a8867f0cfc5bc434f8e3e03821a2c36d18ad0aa61c1886d173905ae15483451ea605ac7be434585523d6a19fcbc117ca24645d7433d8ba2200422a432f87861e2422b8b2a862b08643b942a7844a0a5415381c285ab0894246811309aa030c0e180a30cd2190418a806f257a12fa062c1a3022d006e10a848d0186044c3c0843b00b60dd400d92d11a7634f491087f709ba14fc062811704f9006e0eb82150ce6123406184bf264e006c3a8896d09fe0b52195caff16aa31ec63893e518ed03be077818f2ad612bc8f2421b941a2b4c5bc8ba911ee2e5a0eac8250045056e294940c8033064400c82c882a3044c217864d281a496c0ad88ea811306fca1c40198032167481e80888033006400a8614819b030c21c843b09e2086c06684be81fb019c07e81d48133054404c431580aa17a2189c097012a00c2185cb3f0f120c2c189818f062a0c9c3c0948b0592123406d86ed0a02105410384a729c6215441b925718410c9e0df86cd0083506c056824700810c560cf800b1a322eac144885b0fde0d3405780bb071633ba189c1cb061701845ba42c187be0b02183d3ff07710c160fd92cb19490c0e3c5850305910c067f98173216101b6333806c82d33b0c7dc81691ff50bf6476810105210bee33680c305de123438d835709510146028875885f309c400e81c285530aa40bc81731e9502f646c80bc85e70a5409242d1801e0bcc168842305f615c4092948300ea4b4417c42fb85e600fc16842f385a2108c089876100ea4bd4060c04f01810b4621182f305a2030c089841f091a1c6c25f904505dd0b4617d842305a10bee7d182f285f3108c1a98037800e00da179c42306b50ac6158903a82bf2e3c0af8ca484e701a40e540cb99de326403080cb2a4a21545cb8209a28e0e1c068800e833b0184179827318aa0f4c1d8831b169a424c2dd8857100208240ce42f380c20bcc17c8b5117d609843f042f385f606441d88c5505e6003c849802110b60dd402d825d00021fbc084810b0592036c05786bf0b150bee03083b1158a0984a65427395f6018417c82fb0b6e1e3c2f2827319390bee5a68be90b76082446a42f980c20f4ca23940505f22c9c5d8849916990be603082f9158a23e456b42f987a623dca0c8b4685e70ec42e883d30a260c6c849885510ae01848a187ab0dda0bcc07b81d718890bce5f4826116910b4614a80a38902028a167c29504e10b0e34188ea857709c442681c2807318bc01c42b9a2e60854161822481932d6465780c927e50a3e27480b90bde525a008c66d00210a1e838828e84e72dcc3ad8b50822f045ca66921100a20e2a137c755009e4bd410a803e82df031c0c590cd02de400a0f7c0c719fe2f4c2278b2d11ee33720aacbcd03de055209fc2710386007402f813f10c909ae04a81c284ab45442e44231961a2c9c5718aef165e14dc565420381220c4a0d6c1ad11da024407441ff971e13ac5fd41ef84062f020f3c5b70b622cba0e9c5bb0b6e2d9a0d9c305001906b6170846f0d7210fc07e81e682633ecc07e8f4e822b0f441fb410f875e0ec45b940ed8ba2171445140e9852203a2035c0c326421c74112406780d6074c15c80ed1e6d012606184be803f007c21e91670c120c0c13892250092019a074d0bb15c50386246811309520892060d2d1071502d62569570810b127c193402f86da00ba021c043016a0cfc1a28295222d010e02180b522160d7404240b580863b74772832b010b0a541434043810a0a5420282cf00860e8c772408592da021405a80e101d20724177805501f6474c06040fb85de12340618533011103867388e3d0c820382074c0b501d243dc14a823081d3213405a8085087203a4a3387c31f463f340b4900c81d33e8c060c0c1223d02d60428ed31de2190420c8641060e0722042c085052a3bac15c8ee4810b0aec04280e901f621344b680b481f70aec180842312da14bc07d8e61059103ee3e184190c1203ea074c2bb0602445a05ace61011307241648055262a183430483fa810b0aec87b407f8716001a032ccb1070e2e3a029c3d30a69012e7df8ecf02d2400a021d0ff059e)) (q (ReplayFast.packedGroup 6 0xa5409e8001000a008c0068297059e028c00c808103ee1b5200cc295000a0b3c392830900b20a440f74013800a01d497a92d1009e013400982f3099e01fc39540158226001c0e58295000a00540e38389072a0f8c00c81af005e00cc014819904920dc409881772ada05b4303812c806700141209071047a03f40b5402f800a1bbc3e289290dae0a1c1a940198226001c0e581c707960a5400280090c460b84752844f02e605b4057845d16d1005600381cb052a001400480150c460b8411a844f015e05645b48d0119fe31e41b5877a802b0a54002807723d24b44027804d002603f40c14013a5a20a5400287250612016404c81ee800f067c0828009002634040048061173a0f440038725033e0a541048855051254940048061173a001467f8bd3189224640f8938f1825004e0048c9e800f00240308b9d000a001c3958c9f033e00246808cff12321c0c6094007852a0004030896d000a001c81e92e10026013c0ea4007852a001c09282cf12520e2a009c005207a4b84027813f00450016009805b0009004e00981cb033e0412002c02f05b20a54394800520ba53a41384005805e0b640cf81ef0e521c9c3918295000a00dc21d801500863b8477682cf003207ac26d8eb2802b1c9c14a802f0026072c004803f263a207c10980cb1885001600981cb00122e7416b8015005e0b6400782d1052a08d40a39357101e1ca43fe87cd0576055c0bf8187045a53a4121823928ea0014175812105ee1d8c109835f0bc6312a017c11305ae004c8e7848d0e461c9c99b4015973a0f441ed4013822625b416c8061002a004c061848d005e10e421d8139055e1c8c13d402f8026018416c80c30e4e051200fc2d901e202ca009c19f00c20b641f9806105b2035c00982d7001208c40f7805b00330a54747401380c2005449487550025005614a80150e52070a00ac06105b2091c377812500d600fa009c2d9052a1c9c3948067097a0fca004c02f0032002400980150e4204640e54015852a002400a8019005e0d0c05182410f8a031c02c40138012005400c802f052a067c1a180a30026091c12087c506960162004c01900120d3c3948009052a0064040868f0e8a1e74017801f00a9002600a802f0066002406b87c505b20a540b8400980321ca406380150032012c12080090a720162004c0190096090421d8009018e005434786950ea2015c16f80598e4a074202bc0190096092401781af018e005414a816b0e4a0cda025c0330096015c14a805585c22c9c063801500320154049823f02dd015e00c868f0876002400a86950ea20b7c0b8404b80321a3c017804b001a00cc21d8009018e1a543a8853f0a72036402b8055034e2c7a02ac2e1000e03a2025c03308760024063801500321a3c34a8751009614fc29c8725027a207c58f82e1164d012e019843b0012005400c868f0d2a1d44017802323aa0b7c170804b164e0174ac0818b047e08a40f98e0d06be05a47c98fc11e020cc405e404b806610ec00480c7002a006434786950ea20b84593818b0096046c91084fd092a08ec1b480308067044c00a801912da0bea00ac11300321a3c7d191d3208a030c00a8033087a1234990896d027100ce00c8fa30a760a9a00cc019005e09bc019838b05de1b5c3774033803209bc179801900f60a5401780190f8a09bc0198066806b044c3a89521041900ce00c802f07e60b640038098803300bc000835b059e0a540e5803300320aea019c02f06b6072c4b68295027a0b3c0008439087600cc9b3803527fa1f5426786d500b2015402f86470e5608ac10f405f822610640f481b0806b044c1679071005e093c16c87230e4e00d420c803b855e4c3201ac113059e41c4127872700861c8c16c8251005e072c019936712da0a540cf80010c16192c134803503820abca5c81b303de09f40d4803b1d4100d67f18883029900ce089802f06b6072c4b68295027a0b3c83880010e1614fc0dd81590fee0b2418680b5098a106c20c905d00be0dc402180c70066189c18c82f1006a07b440b88bf0136021477d8f411e423a3c0718f4481370fcc04d403b859e41c417f850f1d663a3c0f58eec805f067c01d802f020a031c65783d50b6607945e080b1193202ec0c5837910a502c60008cb100b602c416b806101ea1c0c14a815f05720384112835106ca1d5412940b1892e0eec65885d5146606240c78bfb03ea0b2412c80df26ba0dcc48184f903c20d1c2cc880d0f2e1e5442586f30cba02c439883a483cb0f141b3955b193104aea49812a82ab12f40aa41d1897a0a7a0d8c0c30509011631d804483530d7415140a7814e0852067c0cf11c906861f081e48327030c2c64073837e105a036c07300d9059634c8f9c824b11fc092413783a21b32056c1bf0159040e0df868681f7064c18140e58e6e412a04fc6d705b253d201dc0c7005e0adc082805b013e00ecaad81650ada0fbc42a81f518b100ee082802f0076037c04f805b056e031c2b680e505ae1c0c0d881028077027c082805b056e00bc063856d037200ec07282d700d21c0c117816506f233bc0d48c2681cb2fbc4e98bed01ca2fa201dc05b018e15b401d837919de2464623403b8076175462c409f878204141b3809f01f62f3412682d902070a5409b817081f7027c082802f0b56468c5f3811300b60a2c057834701b6) (q (ReplayFast.packedGroup 6 0x451c4829357000a2e5c24692dd0391000e00a801f005a0004019809500620a7424a8113004600d400b801f00c200b40198031249600540d18133005e0f0401380130762003c4b68295027a067c176839d04360c7c1b58003044e1694282886708ee0d7c1018bbb11ee31d2011c113006a0054000802d0066025400f8031053a068c0178061002e003c4b68295027a067c072838b11ae12540118203067e059c2d240358226005c00f8061005a00cc018924b002a000404a829d034604cc1e0896d027a067c237803721d200d201bc017001e0a5400080a9092204040d640358226005c007896d052a04f41ce831f00061694433808680670a54000869905f100c600a801f005a00c41e081df00020c4c0528113050625b409e85a5002e0e74ab7850480630f040ef802f033e4fbc17280fb27d100be000869905b207c49638097012a16a40e2402d803e018400a802700260ec400b800f06ca0dbc50680ec803f009c1e980150026000434c801f005a1bb4018802f05b21cac356853506ca0522018c013003e16ec0e580270762005c00783d30ba20054a96913722863a043d48b050ec60244596836f07c6415c27d949f028606ec19e402f8026009c00b800f0ba200544e1808f1776173c01383d3002e003c2e880130ffe20048a188570f52471c3b1811e805b004c00f8027002e003c1e985d1002a1eac48a914310022414a96936d22c23c4c6a881210e861ab49ca8bd2803f072c01380130762005c00783d30ba200544b6801f0f560e0448e836b0fa62d5c8e394e307c62d2c0f18b46803f044c009802700021a64376801f0d5a4ea43958b4b05b22d1c15e803b16c9007e01383d300260c5c34f4015804e004c00b800f002a007c016802f0ca600f45b4402f804e004c1d883d307da215c4828801002e003c2e888a30eca1da41c0870b16a22bec4fd80530d3a04aa016c01f0396009c009801506da067200fc02700260ec400b800f002a018400f82b506da0a845c08919028e2faca0482d70d89007e030802700260ec400b800f141a0aa45c040058026009c0cf80010d3200140d586ad0e55005601380130762005c007801f141a005403082a91705007e0e78026802b004c5ba8c59025e3402009c19f1a36004c0138017001e067c00085d107a62cf462b834510da54941d58ba910ae228c42f80611002007c3768b73005a059400a85fa8027067c68d802700260ebc00b800f033e174401781350166228a017c02707a6004c0cb81cb006200bc0cf803317ca44dc2da8cfe8067044c171836f042e005c00082d91f4222f40b286d7013e039458b81cd032a0ab2009c033004e005c0078295033e000434c8b7300c22ea4104814b10aa322c144836f17ca4b1c16c88bd012a04cc0094033833e346a018c027033e0ebc017802d0ffe20048a1885726fa009468d8027002e003c0cf85d107a61ea460f8355191500be0cf8b3c805b009c0cf941119d9009e01682d9004e005c007819f00021a646588caf161e0f740178c990b6e00c45ac806100ca2e3c40680df029624147488c610dda1cac35687970f220edc3a18c3306de01e2018c017001e17440008699077a4b7c16287ff0d5a450c889872a805f009c0008cb107ba005c00785d1033e32bc01682d902ca1bb43d5891512362004409806500c22d640d29160805b044c0138299002e003c0cf8001178232c46578b0f04b20f748db8c99091a00b4030841500ca2e3c0ff881101be052c37688390b320a94630930d083e4b743b1820511be54dc219835f0b4600c41b7951303bd00b65e08027161e067c65791b71932005c5ac85bb27224c7c40186ad193e069444c82ef080a0c12013cb0f17f6009c0cf8bc1005a318410e943703ba30cc5ac8127019100b66588017001e25b40a5882f171e30cc1f281e2804f005c007819f00021a645fd83330d5a006464c8caf0af60b144818b59228e018403240198226000434c83330e0652ac246841f0d9e1b0c218806f01f61e0c20a8206802f005c39182950002193400b8723000200640dd940c8033005c39182d7052a054400040178226005c00c8295000210bc37f88eb05861c0c246803e802f00b410c8019006600bc0138017006e25b414a813d033e000434c842f29f202b40398151006a116c113864b0396010c13c808d217e3edc0bc909e80870f048c0402d803200cc01780a10652147414a80010d3210bca7c80ad00d623b417e8101005a010c79282b11e39010e000804300da42a404290ac8087421c042908a807f0a54000869908fe0c440e1402f805e0a54000832501f100de01780010b3602a407c81bb020500ce00080330a02054c0814033842200640178207052a000434c8017012e09c48dc824e805f0a540008699086e09aa00cc0190dee000200cc01900c20a540008699085e53e404480ad02a2165c16587810dba12541898403008d008e0cf928c803300640008699052a53e200cc1cb0002025c0394015816e2f92009c0010d324e1419081f1038900361198c9e8013044c1ce8590800f044c1ce831c800b0b5c16c8b8f16f22df415e8ba8800300040048b2c8003067c02d8005002a004c0068001061e411439584cf06b500060038295027a00044b682cf01461a5434787250e3e02041778b1f098e035c27f80fe801b001c0e580130376) (ReplayFast.packedGroup 6 0x538c42a802919dd010e00483d100722ecc1d583ef10aa00a45f34039804e00f400483ad29c61adc021885710b620c444387ef0f9e09d4036813b006e024438c81d9070a096c31683970caa51644668045231a2064397810d00721d1c107407586162f9a027c07505c6009c01e8013001e0f243c4836f03424264027802f02863e840f888bd0346098c18a80d280eb009c01e8013001e0f243c481a1009e050c04f8027007a02646808361052602b40df82470601013e013803d0012045404c80a11a0230841b08047037e06d40398281085e0a4c03a86ed009d0286013803d013f015c609809d85820d82009c789028e004c04d8009245220343ec81470ba606dc04f8d01013a2f9a04fc009245220343ec8027028e174c0db84a300ae2ebc609809d8b62050204dc02719de128c00f4013804e002443685d318b206dc02b8bb300262faa04cc6cd0059006e089818c8007006c0014011851e000a000c0010021025e2268002812b0d340014093800208da048c0dd0005023e0008122811b0dd4001405b80b6000a042c8d90005020600082be80ff044c111407b822605f203cc401000501de132800280e7000435440718c02000a037c00110a101b613b800280d750640014067a26e000a032d4110005017e3e8800280bb4f940014059a92e000a02bd46f0005015608992dc80a700048cb405180024baa027c11324b5013608991e4809704240014049816e000a023c0df0005010e05d8002807f02e4001403d89d2000a01dc0011a3100de0858002806b041c0014033800232b2018c00116e100be00082da805b00043d94027800200245d292db16e2346400083d10052215401394e317c1009e00080291206009c345943b1a2e1ab43028cfa80530a5410440278002000c675809d190e0f4442a88952a4a31541b782e3117a3e8409091ed0e8633ec2d88517001e0b041bc82f4801300046568009171d008e17a8b9c801332c42ea80091932008c0078147070e502440786ed0f9a089421181fb241a327a011c0030baa0f7c16083750672036c00d4009800600040e58cb128de2fec24b84e9004608dc3598009195d008e00087b3000613a40e58cb128de2fec0048bc10176008c160800f052a0e1c4068811110e1fbc3e7813b0216061438c402380062f0405d84e9069a1fac44386cb027500263c4801318c2052c00782c1026e113c0048c9e803f000c677946f1815004e0c780128033000c147844d0349005e0008cfb04422dc465694231839001662b8be519da0fc42d881410269000e5878b2d167e000459c801715c6000c0028b2700e22b34366802b10aa451c00c8327166601849148ad280330004002801f164d005e0008003000a2c9c00b86cd00c22b4c00c800f0582007e12b82f48033000400b8b3900c22b4c0c780030f12536444d8147160a2bec2af916515dd005e0888acc802b252ca5040038002005459e83b1167200145938c81121e1f4c001957f1739000e00a800300022ce40028b27167a320448787d3121a201c00a819707f20ed400b832b02ba053a00bc001167200145938b3d1902243c3e9807107f2471c56b8af5043a2ba200ac001167200145938015294220244878c81167900565668b3d002a0f440f3401580020014593831b1671004e8b280688013062c14a90f2800b004c0048b0f167e001414a8ae3005621540688ad28027000400481cb0d161eca004c113000a0a54061819100c21234010825d0fee13fc280811700120d9400980cd042a03cc0fc80c105a9004e00082db065a00a403b80c123d1002658783f110ae2004030837f161d001659f800102262ccc5878b3907a6174400280610012076c289801301ee4c343768ef680272b5457683071585002600087b30226030c0028191091a2ccc3c484250dbe0f1c9a582c90122479417780c509f2033c05588bd1609001656981cb00022c3c59c83d303ea2154a71890316660014004868b28761ab415f80db1d221bc4576860515e100260008b390a2a2b52002cb33161e0f4c0fa885529c6052c0028ad915be226c2518ad6800b000423987b2800701845654001804e005c0078015000600040308009005e001408a85ed1755002600080610006009c00983b1002e003c1b28a0d175500160018be6800300040028003002600645ba85bb0011000600a81f10002000c009802716ea05741eb84b1191900160018013004e1bf459f40018006004c16c82d7000a00040e980088003123400040099116009a002c2d70006009c00983b1002e003c03084a707de21548a393571755000600a800505b2000c01380130762067c004800111da007c1b283f110ae241422c86c6803f044c00b813d073a25b47ee801e8003044c00b813d073a25b414a80010d3209c44a380970472007e191831f07220f041be40098226005400287270e460b5c16c80030026009c00b800f12da0a5409e819f00021a643a1955d23ca4b34ab580d509b209c44a3820311be08b41af82b302aa513447b867c800b044c393896d027a067c16690e902261c9c16c8049000a014416694172972072c00b813d073a25b400483890722071c2d293af051a0dbc355820a800b044c3938049059a005c09e819f078203bc0d180088007044c01380130762005c00783d3003e018400182d70e461c9c849885510ae)))) (q (q (ReplayFast.packedGroup 5 0x13e4005819b00121ffc12e80f726ce22746588021042a050c00781fb08461744293400b80020014657806116b202bc02481c90dbe2f02004c00117f601845ac8c9f0b6a0694019819b0ffe20148a187ef012a0084007944b19610016000806116b2327c2da81a5018600cc130936d127a1fac40186ad11320bbc9908405015e0c1401080948003072c005802d07921e240c780050012009c246868b05922de408a8bab005621548a1800100fa10540068b7d0326029c00980e70862047407d83e10991003612c80228017001401680090d16065c000800d058201d2000c29500160e2c1a481bd000209c2006c005005a0a543c4818f05921a2c24680c300fa105400682ef117201fc00d804d01ca141400e80a704ce10c40fe401d85de00bca9b85cd04290036002848d082a00b403e8009001e174c14a8789031e0b24345800d01f61cec0098081005e237c02980db010e01543ee838b06ca153c028801c8027123420a818f014e10cc358400d80fa1e24164808f0c3e10c428280a72a6d001600480050026003463a835919dd00360e5800900260f44013831b000a003464583591a350036004801307a200e4002800d17760d645f3400d804e00f400f802900260014004800f04aa058445d8295200a156400640298792009c01e8013000a00a463c809d191900a604c8027007a004c002800903720d6406d8d0106c206fc149842f011202b4a40824112fe50ca00fc0090026001403480451842323414d8c58802700240138005170e2e5c00f8b43226a21548a183cd06362ea41e48099007a039c5ce804106c100160048027000a2e5c0098ba9022a0c6a009c005172e007c5a18013078202640c78027007a00243c48b9d022a2eac1b0803916f245945be80292286512c0078041837e0102014c0271756063c3c4916516fa1bc4171800910aa238c1f8871706ca19fc7d088bd015a01ea011c6f1228620dca2587a70556003c3b180db037e165a00fc009022a01aa002c00907a2007c01c8027063600f400982f1039602641e0804f17ca008c3f48855112a087460f804719fe012c1b0800501160a4c00740238052346a00fc09b0027010c1398023004e007c004802307a2010c013803d00d60c6c0098c5716e602640348c1f10da0db40238057001d004e0e58043004e00f40118009013201a4009800f008a3164610836d008e015e02f808b0526016a022c00907a2009c02b8beb2a4a00a442a4023808600240138b97170200f41d58115066a2eac1f7809900d2215442d8b7d22861f3ca2586f1001e1c5c33f80ad0045010e0048043172e2de408a80388087010c5e6800907a2) (ReplayFast.packedGroup 4 0x40308011002e00340618005075e304c012885510ae450c1308cff010634040108008802b004400283af0029004e0088005075e004c00ac129294216d440088d510ae424c6104013800201840088017000a0ebc6098bd3079e019c2bb85131a010046000800d04ba008400780f703ae1bb410a842326ce050c00283af00163404a5085b50ab203ac3ff883f191a227462c8355030d003614a800d000a00040308cef007601944008857007e00f404b83f102f605d40b1400d800a0ebc1e9800d002a3372006c06b0009002e1e990930ba2370a004d44b001d00160058001006601845ac800519320174657800917f6169c5e083c700e232c403c86ad04961d0c14a86f107ba16e401e81a5193e01643ff8805220a450c3f781fb02b6036c01a400b8002001464c806116b200cc02d80188013000403081a500020184002800916b2326402d93670286016440187fd089e05fa004c00100c22d640028c99196203dc0049529037e31841ec81a502b652b402c4009800201845ac80051932003c00481a500b10026000806119621ffc40291430fde20cc44487cf1d0231840d2800101ee00cc0028c99007a01840388b59068208445e0809301ae01dc008813b1e4e09140458405059d0016000806116b206440d28c9f0b6a001465787890592)) (q (ReplayFast.packedGroup 3 0x1c64202808b0cfe0b3a003c00107ca03dc0048061006200140018b6516ea0f4c18d8b730c1e001c1d58b5105ce018a003c00100120184018800500062d945ba83d306362dcc30782dd04be4d9c0a183e501ee424c42a884129f62d5c1b5833b040a0b4c1634003800201840048b7500120004030800d1696001401886f1000e424c005885b001e1fbc0108003011a016c06d804a800f0014004800100c200345a583cf091a030c018819106ee0ea41d5810f03b62d443c4808303e20b240108023022e21549cc8006801b00240008061000a00c407b81d700062dd43768b69001e09b40058b570682076a004c0150026) (q (ReplayFast.packedGroup 2 0x98c3a982f50c42008c05688950282003a006c009000201845ba8031000a000c5b2800b000e2d2c37883d3007a215442d91430fde21fc3e7944b0f4e1c540078763052a003402d80950096128406d806f084602fc0638b68801b08040dd8072801700f45a3808505d21adc42b885b110e1fbc3e7813b006e) (ReplayFast.packedGroup 1 0x2018400280090062000c5b2803d16ea0f4c18d8b730016001c5a5800d004a060489a837716a22d5c5b488bd03e20cbc2d883ff23da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33983 : (runProg 6 (evenMask 217) (s33983,get4 s33983 0) p33983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z7351,(R u1 Z3 1)⟩,⟨Z928,(R (R Z4460 u60 60) u124 124),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6470 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3660,Z7562,(R u65 Z127 65)⟩,⟨Z1128,(R (R (R Z4664 u60 60) u106 106) u124 124),Z1128,Z1128⟩,⟨(R Z1866 u104 104),(R Z5697 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2649 u60 60),Z6683,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z366,Z3868,Z7751,Z366⟩,⟨Z1330,(R Z4844 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R (R (R Z5851 u60 60) u106 106) u124 124) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z6907,Z2820,Z2820⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4187 u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z7138,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3496,Z7498,(R u65 Z25 65)⟩,⟨Z988,(R Z4518 u96 96),Z988,Z988⟩,⟨(R Z1763 u106 106),(R (R (R Z5585 u60 60) u124 124) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7643 u24 24),(R u65 Z221 65)⟩,⟨Z1166,Z4702,Z1166,Z1166⟩,⟨Z1943,(R (R (R Z5737 u96 96) u106 106) u127 127),Z1943,Z1943⟩,⟨(R u49 Z2700 49),Z6757,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z459,(R Z3979 u72 72),(R Z7805 u104 104),Z459⟩,⟨Z1356,(R (R Z4867 u72 72) u127 127),Z1356,Z1356⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨Z2873,Z6964,Z2873,Z2873⟩⟩,⟨⟨Z696,(R (R Z4244 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6260,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3199 128),Z7206,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7517,(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),(R (R Z4550 u96 96) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,(R Z5616 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3767,(R Z7671 u24 24),Z270⟩,⟨Z1192,(R Z4732 u127 127),Z1192,Z1192⟩,⟨Z1975,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1975,Z1975⟩,⟨Z2762,(R Z6822 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4031 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1385,Z5063,Z1385,Z1385⟩,⟨Z2231,Z6004,Z2231,Z2231⟩,⟨Z2942,Z7016,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z758 80),Z4350,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R Z6370 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z7255,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7536,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z4595 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R Z6612 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3825,Z7716,(R Z322 u39 39)⟩,⟨(R u29 Z1267 29),(R Z4809 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2042,(R (R Z5801 u106 106) u127 127),Z2042,Z2042⟩,⟨Z2781,(R Z6856 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z561 u76 76),Z4138,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1411,(R Z5158 u106 106),Z1411,Z1411⟩,⟨(R u12 Z2255 12),(R Z6070 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7084,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4410 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6428,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3380,Z7315,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7377,(R u1 Z8 1)⟩,⟨Z954,(R Z4470 u96 96),Z954,Z954⟩,⟨Z1733,Z5553,Z1733,Z1733⟩,⟨(R u113 Z2506 113),(R Z6478 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z139,Z3675,(R Z7571 u24 24),Z139⟩,⟨Z1137,(R (R Z4671 u106 106) u127 127),Z1137,Z1137⟩,⟨(R Z1870 u104 104),(R Z5704 u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6704,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3876,(R Z7770 u104 104),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R (R Z4849 u72 72) u96 96),Z1341,Z1341⟩,⟨Z2148,(R (R Z5857 u60 60) u124 124),Z2148,Z2148⟩,⟨(R Z2835 u127 127),Z6946,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4200,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5258 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7152,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R (R Z7504 u24 24) u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),(R (R Z4527 u96 96) u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1788 u39 39),Z5593,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R (R Z7652 u24 24) u104 104),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),(R (R Z4712 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z3992 u72 72),Z7820,(R u12 Z472 12)⟩,⟨Z1360,(R (R Z4875 u72 72) u127 127),Z1360,Z1360⟩,⟨Z2212,Z5976,Z2212,Z2212⟩,⟨(R u128 Z2884 128),(R Z6975 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4252 u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1500,(R (R Z5310 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6276,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),Z7211,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7522,(R u65 Z62 65)⟩,⟨(R u84 Z1035 84),(R Z4563 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1823,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6573,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3774,(R Z7680 u24 24),Z290⟩,⟨Z1196,(R Z4758 u72 72),Z1196,Z1196⟩,⟨(R u103 Z2019 103),(R Z5778 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2769,Z6833,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1394,Z5102,Z1394,Z1394⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨Z2965,Z7032,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4360 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),(R Z5472 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z6380,Z2382,Z2382⟩,⟨Z3327,(R Z7267 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R Z7541 u104 104),(R u1 Z99 1)⟩,⟨Z1091,(R (R Z4610 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1840,Z5667,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6636,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3829,Z7725,(R Z326 u39 39)⟩,⟨(R u93 Z1292 93),(R Z4813 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R (R Z5808 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2785,Z6863,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z567 12),Z4152,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2273,(R Z6122 u24 24),Z2273,Z2273⟩,⟨Z3016,Z7088,Z3016,Z3016⟩⟩,⟨⟨(R Z904 u20 20),Z4416,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5512,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6444,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3392,Z7323,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3464,(R Z7489 u24 24),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),Z4499,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1737,(R Z5566 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R Z6486 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3690,(R Z7605 u104 104),(R u12 Z159 12)⟩,⟨Z1144,(R (R Z4682 u60 60) u124 124),Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R Z5712 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2664 84),(R Z6736 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z429,Z3880,Z7777,Z429⟩,⟨Z1346,(R (R (R Z4858 u72 72) u96 96) u127 127),Z1346,Z1346⟩,⟨Z2156,(R (R Z5863 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2846,Z6950,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4218,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5271,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z7177,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7508 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),(R Z4539 u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1797 103),(R Z5603 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),(R Z6540 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z250,Z3758,(R (R Z7660 u24 24) u104 104),Z250⟩,⟨Z1181,(R (R Z4722 u60 60) u124 124),Z1181,Z1181⟩,⟨Z1960,(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),Z1960,Z1960⟩,⟨Z2743,(R Z6798 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z484,(R (R Z4007 u72 72) u96 96),Z7846,Z484⟩,⟨Z1370,(R (R (R Z4888 u72 72) u106 106) u127 127),Z1370,Z1370⟩,⟨Z2219,Z5988,Z2219,Z2219⟩,⟨(R u49 Z2908 49),Z6987,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z722,(R Z4326 u96 96),Z722,Z722⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7229 u24 24),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7526,(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),(R (R Z4577 u60 60) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1827,(R Z5642 u127 127),Z1827,Z1827⟩,⟨Z2574,Z6584,Z2574,Z2574⟩⟩,⟨⟨(R Z294 u72 72),Z3797,Z7692,(R Z294 u72 72)⟩,⟨Z1200,(R Z4774 u72 72),Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z5784,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨Z551,(R Z4044 u72 72),Z551,Z551⟩,⟨Z1401,(R (R Z5124 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2241,(R Z6054 u24 24),Z2241,Z2241⟩,⟨(R Z2972 u60 60),Z7042,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4368 u127 127),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1556 29),(R Z5488 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,Z7307,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,Z7546,(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),(R Z4620 u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1852,(R Z5673 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3848,Z7738,Z343⟩,⟨Z1307,(R Z4824 u72 72),Z1307,Z1307⟩,⟨Z2050,(R Z5816 u127 127),Z2050,Z2050⟩,⟨Z2796,Z6869,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z574 12),(R Z4163 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5187 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6148,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3041,Z7093,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z920 84),Z4436,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5521 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6454 u24 24),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3397,(R Z7334 u24 24),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7493 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),Z4506,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1759 u106 106),(R Z5576 u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2514 113),(R Z6504 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3710,(R (R Z7635 u24 24) u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1148,(R Z4692 u127 127),Z1148,Z1148⟩,⟨Z1930,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1930,Z1930⟩,⟨(R u84 Z2673 84),Z6748,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7799 u104 104),(R u65 Z446 65)⟩,⟨Z1350,(R Z4863 u72 72),Z1350,Z1350⟩,⟨Z2160,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2160,Z2160⟩,⟨(R (R Z2866 u24 24) u64 64),Z6955,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4239,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5284 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6248 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z7202,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7513,(R u1 Z38 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1808 103),(R Z5610 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6544,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3762,(R Z7667 u24 24),Z262⟩,⟨Z1186,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1186,Z1186⟩,⟨(R Z1971 u104 104),Z5757,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2751,(R Z6818 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4016 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1380,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1380,Z1380⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z7002,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4336,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5448,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6360,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z7238,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7531 u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R Z6601 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3813,(R Z7706 u104 104),(R Z299 u72 72)⟩,⟨(R u84 Z1240 84),(R Z4801 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5788 u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2777,Z6849,Z2777,Z2777⟩⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,⟨Z1407,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1407,Z1407⟩,⟨(R u12 Z2246 12),Z6060,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),Z7057,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4384,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5495,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,Z7554,(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R Z4656 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1859,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3856,(R Z7745 u104 104),(R Z347 u72 72)⟩,⟨Z1322,(R Z4829 u72 72),Z1322,Z1322⟩,⟨Z2083,(R (R (R Z5844 u60 60) u106 106) u124 124),Z2083,Z2083⟩,⟨(R Z2810 u39 39),(R Z6889 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4179 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1471 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R Z6186 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7110 u24 24) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z924 84),Z4452,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5535 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z6462 u24 24) u104 104),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3417,(R Z7341 u24 24),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,Z7355,(R u1 Z4 1)⟩,⟨Z934,Z4462,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6472 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3668,(R Z7567 u24 24),(R u65 Z128 65)⟩,⟨Z1133,(R Z4666 u106 106),Z1133,Z1133⟩,⟨(R Z1867 u104 104),(R (R Z5699 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6684,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3873,Z7756,(R (R Z374 u16 16) u24 24)⟩,⟨Z1335,(R Z4845 u72 72),Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R (R Z5852 u106 106) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2823 103),Z6918,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4188 u127 127),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5246 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z6200,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7139,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7501 u24 24),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),(R Z4519 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,(R Z5587 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R (R Z7644 u24 24) u104 104),(R u65 Z226 65)⟩,⟨Z1167,(R Z4706 u127 127),Z1167,Z1167⟩,⟨Z1945,(R Z5738 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z3982 u72 72),(R Z7806 u104 104),(R u12 Z460 12)⟩,⟨Z1357,(R (R Z4869 u72 72) u106 106),Z1357,Z1357⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u128 Z2875 128),(R Z6971 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4246,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R Z5302 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z6264 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R Z7207 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7518,(R u1 Z43 1)⟩,⟨(R u84 Z1032 84),(R (R Z4551 u96 96) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1820,(R Z5618 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3769,(R Z7673 u24 24),Z281⟩,⟨Z1193,(R Z4754 u72 72),Z1193,Z1193⟩,⟨(R Z1976 u104 104),(R (R Z5773 u106 106) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨Z512,(R Z4032 u72 72),Z512,Z512⟩,⟨Z1386,(R (R Z5070 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2233,Z6008,Z2233,Z2233⟩,⟨Z2946,Z7017,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4357 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1533 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R Z6372 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7258,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7537,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R Z4596 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5662 u96 96) u127 127),Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R Z6616 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3826,Z7718,(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,Z5803,Z2043,Z2043⟩,⟨Z2782,(R Z6857 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z562 u76 76),Z4139,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨(R u12 Z2257 12),(R Z6072 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4411 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5505 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3382,Z7316,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,Z7381,(R u1 Z11 1)⟩,⟨(R Z958 u20 20),Z4476,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1734,(R (R Z5556 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2507 113),(R Z6480 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3677,(R Z7573 u24 24),Z141⟩,⟨Z1140,(R (R Z4672 u106 106) u127 127),Z1140,Z1140⟩,⟨(R Z1894 u39 39),(R (R Z5705 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6719 u24 24),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3877,(R Z7771 u104 104),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R (R Z4850 u72 72) u96 96),Z1342,Z1342⟩,⟨Z2150,(R Z5859 u127 127),Z2150,Z2150⟩,⟨Z2840,(R Z6947 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4208,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5261 u96 96) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6220,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7505 u24 24),(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),(R Z4531 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1789,(R (R Z5595 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7653 u24 24),(R u65 Z239 65)⟩,⟨(R Z1172 u24 24),Z4716,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,(R (R Z5746 u96 96) u127 127),Z1950,Z1950⟩,⟨Z2731,(R Z6771 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z474 12),(R Z3994 u72 72),Z7825,(R u12 Z474 12)⟩,⟨Z1362,(R (R Z4883 u72 72) u106 106),Z1362,Z1362⟩,⟨Z2213,Z5980,Z2213,Z2213⟩,⟨(R Z2889 u104 104),Z6982,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u80 Z712 80),Z4314,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R Z7215 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7523 u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1036 84),(R Z4564 u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1824,(R (R Z5637 u106 106) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6574,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3793,(R Z7689 u104 104),Z291⟩,⟨Z1197,(R (R Z4761 u72 72) u106 106),Z1197,Z1197⟩,⟨(R u103 Z2020 103),(R (R Z5780 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2770,Z6839,Z2770,Z2770⟩⟩,⟨⟨Z531,(R (R (R Z4040 u60 60) u72 72) u124 124),Z531,Z531⟩,⟨Z1395,(R (R Z5112 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2238,Z6024,Z2238,Z2238⟩,⟨Z2966,Z7037,Z2966,Z2966⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4362,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6384,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z7272,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z7542 u104 104),(R u1 Z100 1)⟩,⟨Z1095,(R (R Z4611 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1846,(R (R Z5669 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z6640,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3830,(R Z7733 u104 104),Z340⟩,⟨(R u93 Z1293 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R Z5811 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2786,Z6864,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z568 12),Z4154,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1419 12),Z5179,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6124 u24 24),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3017,Z7089,Z3017,Z3017⟩⟩,⟨⟨(R Z906 u20 20),(R Z4420 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5518 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6449 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3393,Z7325,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7490,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4502 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,(R (R (R Z5569 u60 60) u106 106) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2511 113),(R Z6488 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3691,Z7625,(R Z164 u20 20)⟩,⟨Z1145,(R (R Z4683 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2666,(R Z6740 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7789,(R u65 Z434 65)⟩,⟨Z1347,(R Z4859 u72 72),Z1347,Z1347⟩,⟨Z2157,(R (R Z5866 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2852,(R Z6951 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),Z7178,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R Z7509 u24 24),Z35⟩,⟨(R u84 Z1024 84),(R (R (R Z4541 u60 60) u96 96) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1798 103),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),Z6541,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z251,Z3759,(R (R Z7661 u24 24) u104 104),Z251⟩,⟨Z1182,(R (R Z4723 u60 60) u124 124),Z1182,Z1182⟩,⟨Z1967,(R (R Z5752 u96 96) u127 127),Z1967,Z1967⟩,⟨Z2748,Z6799,Z2748,Z2748⟩⟩,⟨⟨Z491,(R Z4011 u72 72),Z491,Z491⟩,⟨Z1374,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1374,Z1374⟩,⟨Z2220,Z5989,Z2220,Z2220⟩,⟨Z2916,(R Z6993 u104 104),Z2916,Z2916⟩⟩,⟨⟨Z724,(R Z4328 u96 96),Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z6354 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R (R Z7230 u24 24) u104 104),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7527,(R u65 Z67 65)⟩,⟨(R u84 Z1040 84),(R (R Z4578 u60 60) u124 124),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,(R (R Z5644 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u72 72),Z3799,Z7698,(R Z295 u72 72)⟩,⟨(R u84 Z1228 84),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5785 u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2774,Z6843,Z2774,Z2774⟩⟩,⟨⟨Z554,(R (R Z4046 u72 72) u127 127),Z554,Z554⟩,⟨Z1403,Z5128,Z1403,Z1403⟩,⟨Z2242,(R Z6056 u24 24),Z2242,Z2242⟩,⟨Z2979,Z7046,Z2979,Z2979⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4369,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1557 29),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R Z6402 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R Z7308 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,Z7547,(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),(R Z4651 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1853,Z5674,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3850,(R Z7741 u104 104),(R u103 Z344 103)⟩,⟨Z1315,(R (R Z4825 u72 72) u127 127),Z1315,Z1315⟩,⟨(R Z2051 u39 39),(R Z5838 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2802,Z6871,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z575 12),Z4175,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6172,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3045,(R Z7107 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z921 84),(R Z4442 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5529 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2473 128),(R Z6456 u24 24),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3399,(R (R Z7335 u24 24) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7494,(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z4510 u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1760 u106 106),(R (R Z5578 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2515 113),Z6508,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3713,(R Z7636 u24 24),Z194⟩,⟨Z1160,(R (R Z4698 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1936,(R (R Z5724 u96 96) u127 127),Z1936,Z1936⟩,⟨(R Z2675 u124 124),(R Z6752 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7800 u104 104),(R u65 Z447 65)⟩,⟨Z1353,(R Z4864 u72 72),Z1353,Z1353⟩,⟨Z2162,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2162,Z2162⟩,⟨Z2867,Z6957,Z2867,Z2867⟩⟩,⟨⟨(R Z693 u16 16),Z4240,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5292 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3195 128),(R Z7203 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R Z7514 u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),(R Z4546 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1809 103),Z5611,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z6548,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3763,(R Z7668 u24 24),Z263⟩,⟨Z1187,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1187,Z1187⟩,⟨(R Z1972 u104 104),(R (R Z5758 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2752,(R Z6819 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4023 u72 72) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1381,(R (R Z4900 u72 72) u127 127),Z1381,Z1381⟩,⟨Z2225,(R Z5998 u104 104),Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R Z7009 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4342 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1509 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6364,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7241,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7532,(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4584,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R Z5653 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R Z6602 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3818,(R Z7707 u104 104),Z300⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4803 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5796 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2778,Z6850,Z2778,Z2778⟩⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,⟨Z1408,Z5148,Z1408,Z1408⟩,⟨(R u12 Z2249 12),Z6062,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7061,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4386,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6416,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z7312 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,Z7555,(R u65 Z118 65)⟩,⟨Z1122,(R Z4659 u106 106),Z1122,Z1122⟩,⟨Z1860,(R Z5691 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3857,(R Z7746 u104 104),Z354⟩,⟨Z1323,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2816 103),Z6894,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4180 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1472 29),Z5220,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R Z6188 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),(R Z7111 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4457 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6464 u24 24) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3430,Z7343,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z7370 u104 104),(R u1 Z5 1)⟩,⟨Z936,Z4463,Z936,Z936⟩,⟨Z1712,(R Z5550 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R Z6474 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3671,(R Z7568 u24 24),(R u65 Z129 65)⟩,⟨Z1134,(R Z4667 u106 106),Z1134,Z1134⟩,⟨Z1868,(R Z5701 u127 127),Z1868,Z1868⟩,⟨(R Z2651 u20 20),Z6692,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z375 u16 16),Z3874,Z7761,(R Z375 u16 16)⟩,⟨Z1336,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1336,Z1336⟩,⟨(R Z2133 u106 106),(R (R Z5854 u60 60) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2829 103),(R Z6920 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4194,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5248,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6208,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7145 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7502 u24 24),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z4520 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1786 u39 39),Z5588,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R Z7645 u24 24),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),(R (R Z4710 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z6767 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z3984 u72 72),(R Z7810 u104 104),(R u12 Z463 12)⟩,⟨Z1358,(R Z4872 u72 72),Z1358,Z1358⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨(R u128 Z2877 128),(R Z6973 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4248,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1498 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6268,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3229,Z7208,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7519,(R u1 Z44 1)⟩,⟨(R u84 Z1033 84),(R (R Z4552 u96 96) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1821,(R (R Z5622 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z6570 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z3771,(R Z7674 u24 24),Z282⟩,⟨Z1194,(R Z4755 u72 72),Z1194,Z1194⟩,⟨(R u103 Z2015 103),Z5774,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,(R Z6831 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z518 12),(R Z4035 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1388,Z5096,Z1388,Z1388⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨Z2953,Z7018,Z2953,Z2953⟩⟩,⟨⟨Z767,(R (R Z4358 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1534 93),Z5464,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6376,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,(R Z7265 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7539 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4597,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z6620 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3827,Z7719,(R Z324 u39 39)⟩,⟨(R u93 Z1286 93),(R Z4811 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R Z5804 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2783,(R Z6858 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z563 u76 76),(R Z4146 u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1413,(R (R Z5162 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u12 Z2260 12),Z6080,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3011,Z7086,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),Z6436,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,Z7318,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7383,(R u1 Z12 1)⟩,⟨(R Z959 u20 20),Z4492,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z6482 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3679,(R Z7576 u24 24),(R u12 Z146 12)⟩,⟨Z1142,Z4677,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,(R Z6723 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z406,Z3878,(R Z7773 u104 104),Z406⟩,⟨Z1343,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1343,Z1343⟩,⟨Z2151,(R (R Z5860 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2841,Z6948,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4210 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5263 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6224,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7174,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7506 u24 24),(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),(R Z4534 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1791 u39 39),Z5596,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),(R Z6537 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3741,(R Z7655 u24 24),Z244⟩,⟨(R Z1173 u24 24),(R Z4720 u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1956,(R (R (R Z5747 u60 60) u96 96) u124 124),Z1956,Z1956⟩,⟨Z2734,Z6772,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),(R Z3996 u72 72),Z7835,(R u12 Z475 12)⟩,⟨Z1368,(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),Z1368,Z1368⟩,⟨Z2214,(R Z5982 u24 24),Z2214,Z2214⟩,⟨(R u49 Z2895 49),(R Z6984 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z713 80),Z4316,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1502 29),(R Z5420 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6284,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R Z7227 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z7524,(R u65 Z64 65)⟩,⟨(R u84 Z1037 84),Z4568,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3794,Z7690,Z292⟩,⟨Z1198,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1198,Z1198⟩,⟨(R u103 Z2021 103),(R Z5782 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2771,(R Z6840 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z538,(R Z4042 u72 72),Z538,Z538⟩,⟨Z1396,Z5118,Z1396,Z1396⟩,⟨Z2239,Z6048,Z2239,Z2239⟩,⟨(R Z2969 u60 60),Z7039,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4364,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6388,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R Z7543 u104 104),(R u1 Z101 1)⟩,⟨Z1112,(R (R Z4612 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6644,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3841,Z7734,(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),(R (R Z4819 u72 72) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,(R (R Z5814 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2787,Z6865,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z569 12),Z4156,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1425 12),(R (R Z5180 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6128,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3018,Z7091,Z3018,Z3018⟩⟩,⟨⟨(R Z907 u20 20),(R Z4426 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5519,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6450 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3394,(R Z7332 u24 24),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7491,(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R (R Z4503 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1751,(R (R Z5571 u106 106) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3707,(R Z7633 u24 24),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z4684 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5716 u96 96) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2667 84),Z6741,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7797 u104 104),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z4861 u72 72) u106 106),Z1348,Z1348⟩,⟨Z2158,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2158,Z2158⟩,⟨(R (R Z2864 u24 24) u64 64),Z6952,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4232,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5279,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6244,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R Z7180 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R Z7510 u24 24),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1799,(R (R Z5607 u96 96) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6542,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z3760,(R (R Z7662 u24 24) u104 104),Z256⟩,⟨Z1183,(R (R Z4724 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,⟨Z2749,Z6809,Z2749,Z2749⟩⟩,⟨⟨Z502,(R Z4012 u72 72),Z502,Z502⟩,⟨Z1375,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1375,Z1375⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z6994,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4332,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z5441,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z6356 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R Z7231 u24 24),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7528,(R u65 Z68 65)⟩,⟨(R u84 Z1041 84),(R (R Z4579 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1829,(R (R Z5647 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3800,Z7703,(R Z296 u72 72)⟩,⟨Z1231,(R Z4799 u72 72),Z1231,Z1231⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5786 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2775,Z6845,Z2775,Z2775⟩⟩,⟨⟨Z555,(R (R Z4048 u72 72) u127 127),Z555,Z555⟩,⟨Z1404,(R Z5131 u106 106),Z1404,Z1404⟩,⟨Z2243,Z6057,Z2243,Z2243⟩,⟨Z2990,Z7054,Z2990,Z2990⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4378 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1564 29),(R Z5492 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R Z6404 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,Z7548,(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),(R Z4654 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,(R (R Z5677 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R Z7742 u104 104),(R u103 Z345 103)⟩,⟨Z1316,(R Z4826 u72 72),Z1316,Z1316⟩,⟨(R Z2052 u39 39),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2805,Z6876,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z579 12),Z4176,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1469 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6180,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7108 u24 24),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),Z4450,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2474 80),(R Z6458 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3405,(R Z7336 u24 24),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7495,(R u65 Z23 65)⟩,⟨Z979,(R Z4515 u96 96),Z979,Z979⟩,⟨Z1761,(R (R Z5581 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z7638 u24 24),(R u1 Z195 1)⟩,⟨Z1161,(R (R Z4699 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1937,(R (R Z5732 u96 96) u106 106),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6753,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7801 u104 104),(R u65 Z452 65)⟩,⟨Z1354,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1354,Z1354⟩,⟨Z2189,Z5874,Z2189,Z2189⟩,⟨(R u128 Z2868 128),(R Z6959 u24 24),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4242 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6253,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3196 128),Z7204,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7515,(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),(R Z4547 u96 96),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3764,(R Z7669 u24 24),Z267⟩,⟨Z1190,(R Z4730 u127 127),Z1190,Z1190⟩,⟨(R Z1973 u104 104),Z5759,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,(R Z6820 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4024 u72 72) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1383,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1383,Z1383⟩,⟨Z2229,(R Z6000 u104 104),Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R Z7010 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4343 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1510 29),(R Z5453 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6366,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7249 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z7533,Z87⟩,⟨(R u29 Z1057 29),(R Z4588 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R (R Z5656 u96 96) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z6604 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z3821,(R Z7708 u104 104),Z303⟩,⟨Z1254,(R Z4804 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2029 103),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,Z6851,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u76 76),Z4132,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1409,(R (R Z5154 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u12 Z2251 12),Z6064,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7082,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4388,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5498 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3373,Z7313,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7557,(R u65 Z125 65)⟩,⟨Z1124,(R (R (R Z4662 u60 60) u106 106) u124 124),Z1124,Z1124⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨Z2626,Z6681,Z2626,Z2626⟩⟩,⟨⟨Z357,Z3861,Z7748,Z357⟩,⟨Z1327,(R Z4839 u72 72),Z1327,Z1327⟩,⟨(R u45 Z2089 45),(R (R Z5849 u106 106) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2817,Z6903,Z2817,Z2817⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4183,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),Z6192,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7121,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z926,(R (R Z4458 u60 60) u124 124),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5541 u96 96) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6466 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z7344,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨Z953,(R Z4466 u127 127),Z953,Z953⟩,⟨Z1723,(R Z5552 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R Z6476 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3672,(R (R Z7570 u24 24) u104 104),(R u65 Z130 65)⟩,⟨Z1135,(R Z4668 u106 106),Z1135,Z1135⟩,⟨(R Z1869 u104 104),(R (R Z5702 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6696,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3875,(R Z7769 u104 104),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R (R Z4848 u72 72) u127 127),Z1337,Z1337⟩,⟨Z2139,Z5855,Z2139,Z2139⟩,⟨(R u103 Z2832 103),Z6921,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4196,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6212,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7146 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7503 u24 24),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R (R Z4526 u96 96) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1787 u39 39),Z5589,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,Z6533,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7646 u24 24),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),(R (R Z4711 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,(R (R Z5742 u96 96) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z6768,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z3990 u72 72),Z7818,(R u12 Z471 12)⟩,⟨Z1359,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1359,Z1359⟩,⟨Z2211,Z5968,Z2211,Z2211⟩,⟨(R u128 Z2881 128),(R (R Z6974 u24 24) u104 104),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4250 u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),(R Z5309 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R Z3233 u64 64),Z7209,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7520,(R u1 Z45 1)⟩,⟨(R u84 Z1034 84),Z4556,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6572 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3773,(R Z7678 u24 24),Z283⟩,⟨Z1195,(R Z4756 u72 72),Z1195,Z1195⟩,⟨(R u103 Z2016 103),(R (R Z5776 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2768,Z6832,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1392,(R (R Z5099 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2236,Z6016,Z2236,Z2236⟩,⟨Z2956,Z7029,Z2956,Z2956⟩⟩,⟨⟨Z776,(R (R Z4359 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1535 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z6378,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3326,(R Z7266 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7540 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z5665 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6632,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3828,Z7723,(R Z325 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z4812 u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R Z5806 u127 127),Z2045,Z2045⟩,⟨Z2784,(R Z6860 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z564,Z4151,Z564,Z564⟩,⟨Z1414,(R Z5164 u127 127),Z1414,Z1414⟩,⟨(R Z2263 u60 60),Z6092,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3012,(R Z7087 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5507 u60 60) u124 124) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2457 u16 16),Z6440,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R Z7320 u24 24),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3463,Z7390,(R u1 Z14 1)⟩,⟨(R Z960 u20 20),Z4494,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z5558 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R Z6484 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3689,Z7581,(R u12 Z152 12)⟩,⟨Z1143,Z4680,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R Z5708 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2661 84),Z6724,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,Z7776,(R u1 Z408 1)⟩,⟨Z1345,(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),Z1345,Z1345⟩,⟨Z2152,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2152,Z2152⟩,⟨Z2843,Z6949,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4216,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,(R Z7176 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R Z7507 u24 24),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),(R Z4538 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1796 103),(R Z5597 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),(R Z6538 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3756,(R Z7658 u24 24),Z247⟩,⟨Z1180,(R (R Z4721 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1957,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1957,Z1957⟩,⟨Z2742,(R Z6794 u24 24),Z2742,Z2742⟩⟩,⟨⟨Z478,(R (R Z4006 u72 72) u96 96),Z7844,Z478⟩,⟨Z1369,(R (R Z4887 u72 72) u106 106),Z1369,Z1369⟩,⟨Z2217,(R Z5984 u24 24),Z2217,Z2217⟩,⟨(R u49 Z2902 49),Z6985,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z715,Z4322,Z715,Z715⟩,⟨(R u29 Z1503 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6288,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3304 128),(R Z7228 u24 24),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7525,(R u65 Z65 65)⟩,⟨(R u84 Z1038 84),Z4575,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1826,(R (R Z5640 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3795,Z7691,Z293⟩,⟨Z1199,(R Z4772 u72 72),Z1199,Z1199⟩,⟨(R u103 Z2022 103),(R (R Z5783 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2772,Z6841,Z2772,Z2772⟩⟩,⟨⟨Z550,(R Z4043 u72 72),Z550,Z550⟩,⟨Z1400,Z5121,Z1400,Z1400⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨(R Z2970 u60 60),(R Z7041 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4366 u127 127),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),Z5479,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z7285,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R Z7544 u104 104),(R u1 Z102 1)⟩,⟨Z1114,(R Z4618 u127 127),Z1114,Z1114⟩,⟨Z1848,(R Z5671 u127 127),Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6648,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3847,Z7735,(R u103 Z342 103)⟩,⟨Z1304,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1304,Z1304⟩,⟨Z2049,(R (R (R Z5815 u60 60) u124 124) u127 127),Z2049,Z2049⟩,⟨Z2791,Z6866,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z573 12),(R Z4162 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u84 Z1441 84),(R Z5182 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6140 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3023 u60 60),Z7092,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z908,Z4432,Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5520 u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6452 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3395,(R Z7333 u24 24),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7492,(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4504 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,(R (R Z5574 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6500,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3708,(R Z7634 u24 24),(R u84 Z183 84)⟩,⟨Z1147,Z4687,Z1147,Z1147⟩,⟨Z1924,(R (R Z5718 u96 96) u106 106),Z1924,Z1924⟩,⟨(R u84 Z2670 84),Z6742,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7798 u104 104),(R u65 Z441 65)⟩,⟨Z1349,(R Z4862 u72 72),Z1349,Z1349⟩,⟨Z2159,(R (R Z5869 u60 60) u124 124),Z2159,Z2159⟩,⟨(R (R Z2865 u24 24) u64 64),Z6953,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨(R u93 Z1491 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z6246 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z7181,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z7512,(R u1 Z37 1)⟩,⟨(R u84 Z1026 84),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1800,Z5608,Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z6543,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3761,(R (R Z7663 u24 24) u104 104),Z261⟩,⟨Z1184,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1184,Z1184⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,⟨Z2750,Z6811,Z2750,Z2750⟩⟩,⟨⟨(R Z506 u76 76),(R Z4014 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1378,(R (R Z4897 u72 72) u127 127),Z1378,Z1378⟩,⟨Z2223,Z5993,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6995,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4334,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5444,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6358,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u127 127) 128),(R Z7235 u24 24),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7529,(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4580 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1830,(R (R Z5650 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3810,(R Z7705 u104 104),(R Z297 u72 72)⟩,⟨(R u84 Z1234 84),(R Z4800 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z5787 u60 60) u124 124) u127 127),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2776,(R Z6848 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z556,Z4124,Z556,Z556⟩,⟨Z1406,(R (R Z5135 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2244,Z6059,Z2244,Z2244⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7056 u24 24),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z830,(R Z4380 u96 96),Z830,Z830⟩,⟨(R u29 Z1565 29),(R (R Z5493 u106 106) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6408,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7310,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7553,(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),(R Z4655 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,(R Z5689 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,(R Z7743 u104 104),(R u103 Z346 103)⟩,⟨Z1321,(R Z4828 u72 72),Z1321,Z1321⟩,⟨(R Z2055 u39 39),(R (R Z5842 u106 106) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2809,Z6887,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4178 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1470 29),Z5216,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7109 u24 24),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),Z4451,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6460 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3412,(R Z7337 u24 24),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7496,(R u65 Z24 65)⟩,⟨Z980,(R Z4516 u96 96),Z980,Z980⟩,⟨(R Z1762 u106 106),(R (R Z5584 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R Z7640 u24 24),(R u1 Z213 1)⟩,⟨Z1165,(R (R Z4700 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1940,(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),Z1940,Z1940⟩,⟨(R u49 Z2694 49),(R Z6756 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,(R (R Z3963 u60 60) u124 124),(R Z7803 u104 104),Z455⟩,⟨Z1355,(R Z4866 u72 72),Z1355,Z1355⟩,⟨Z2197,Z5938,Z2197,Z2197⟩,⟨(R u128 Z2871 128),Z6960,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4243 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5299,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6256,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3198 128),Z7205,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z7516,(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),(R Z4548 u96 96),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R (R Z5614 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z269,Z3765,(R Z7670 u24 24),Z269⟩,⟨Z1191,(R Z4731 u127 127),Z1191,Z1191⟩,⟨(R Z1974 u104 104),(R Z5760 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R (R Z6821 u24 24) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z510 u106 106),(R Z4030 u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1384,(R (R (R (R Z4902 u60 60) u72 72) u124 124) u127 127),Z1384,Z1384⟩,⟨Z2230,Z6001,Z2230,Z2230⟩,⟨(R u113 Z2939 113),(R Z7013 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4345,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),(R Z5454 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6368,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7250,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7534,Z88⟩,⟨(R u93 Z1070 93),(R Z4594 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5658 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z6608 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3823,Z7713,Z308⟩,⟨(R u29 Z1255 29),(R (R Z4806 u72 72) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R Z5800 u106 106),Z2041,Z2041⟩,⟨Z2780,Z6853,Z2780,Z2780⟩⟩,⟨⟨(R Z560 u76 76),Z4136,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1410,(R Z5156 u127 127),Z1410,Z1410⟩,⟨Z2253,Z6068,Z2253,Z2253⟩,⟨(R Z2997 u106 106),(R Z7083 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6424,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,Z7314,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7559,(R u65 Z126 65)⟩,⟨Z1127,(R (R (R Z4663 u60 60) u106 106) u124 124),Z1127,Z1127⟩,⟨(R Z1865 u104 104),(R (R Z5695 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6682,Z2628,Z2628⟩⟩,⟨⟨Z360,Z3866,Z7749,Z360⟩,⟨Z1328,(R (R Z4842 u72 72) u106 106),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),(R Z6905 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4184,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5234 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6193,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),(R Z7137 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z927,(R (R Z4459 u60 60) u124 124),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6468 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3451,Z7346,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33983 ok33983)
