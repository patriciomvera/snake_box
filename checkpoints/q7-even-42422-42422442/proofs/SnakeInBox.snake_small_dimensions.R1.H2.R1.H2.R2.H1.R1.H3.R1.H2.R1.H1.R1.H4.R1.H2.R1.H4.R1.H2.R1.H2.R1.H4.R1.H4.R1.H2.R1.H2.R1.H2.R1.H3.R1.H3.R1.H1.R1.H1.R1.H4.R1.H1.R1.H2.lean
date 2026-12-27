import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 1008889885857595416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504451858498) (lf 1130485978969063432) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 1107967979624792086) (lf 16577781959) (lf 16577781959))) (node (node (lf 40133852274697) (lf 864777994370547742) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251149) (lf 9371846795140289593372) (lf 3020251149) (lf 3020251149)) (node (lf 16040845455) (lf 1044920335768289302) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 1153029267752779812) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 15033720928) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 7084360466799689891884) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 1130537659237564472) (lf 53332287348821) (lf 53332287348821)) (lf 2105599)) (node (node (lf 47832447049751) (lf 9371756716550672252944) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 7379562419573154644020) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 891787498916200456) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8265096191712208519192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 137997836812296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 11543273516) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 16845946950) (lf 14027399313) (lf 14027399313)) (node (lf 1103514964915290292) (lf 882806687940509752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114358941237388) (lf 7084234350616960499728) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424633258007) (lf 9371810775139363586092) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 138001997561926) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 963857191810515078) (lf 116557896908816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 12885426230) (lf 4362592287) (lf 4362592287)) (node (lf 548899) (lf 127552744914956) (lf 548899) (lf 548899)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 7084324429206577840156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 882790748511567884) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 114362497499206) (lf 17114718439) (lf 17114718439))) (node (node (lf 86321394720901) (lf 1144013272338382900) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 864777994169139230) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1130494776941264932) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365782) (lf 1153052359779008582) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 46732801155093) (lf 6346391609265000529936) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 98967723868206) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 6789032397843495747592) (lf 794717) (lf 794717)) (lf 3211543)) (node (node (lf 101715094462613) (lf 6346391613663047041048) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 109964048269376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 130851414065166) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 963853888912908312) (lf 2617434119) (lf 2617434119)) (node (lf 7046733833) (lf 98966515908636) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 1130493676355878932) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 135255500439656) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731956875) (lf 12885450816) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 91269867700262) (lf 48934106488855) (lf 48934106488855)) (lf 2089211)) (node (node (lf 99516339626117) (lf 8264916043329066860560) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 116559910174766) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 17180983304) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 10478164998020038606868) (lf 783709901670432792) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 140747421188116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211625)))) (node (node (node (node (lf 548871) (lf 3342711) (lf 548871) (lf 548871)) (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 738675560167014408) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 954849988058832926) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315234853) (lf 139648446742556) (lf 7315234853) (lf 7315234853)) (node (lf 1071978771065159822) (lf 11007123492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852679253) (lf 1044925280483475492) (lf 7852679253) (lf 7852679253))) (node (node (lf 5435957263) (lf 963886874261880899) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 1130512371275055172) (lf 53332287348761) (lf 53332287348761)) (lf 17249067201)) (node (node (lf 87421443301523) (lf 954842291477331984) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 109963242962996) (lf 499757) (lf 499757)) (node (lf 1153045214564942032) (lf 8560226073697495678984) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497))) (node (node (node (lf 1335435) (lf 10939293750) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 9371954879332323426328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745223) (lf 1071941932593037320) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 108863999754296) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 810743601377476654) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 783713200205316126) (lf 3154436111) (lf 3154436111)) (node (lf 16309199059) (lf 2056280) (lf 16309199059) (lf 16309199059)) (node (lf 69826975162455) (lf 1153030369411907652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1543675923) (lf 7895891089861657165840) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9371846803936382615596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (lf 3514795)) (node (node (lf 48929945346069) (lf 7896161305839299887120) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341879) (lf 1144019866924613686) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 7674674273965792755724) (lf 1876163) (lf 1876163)) (lf 3293515))) (node (node (node (lf 11074117765) (lf 1144003925214478352) (lf 11074117765) (lf 11074117765)) (node (lf 7046750245) (lf 7895981168451274506268) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614601) (lf 1044920335097200652) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 17181491270) (lf 17114718383) (lf 17114718383))) (node (node (lf 6346382602072256233604) (lf 109955995164726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362461229) (lf 1008893184392478750) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001705) (lf 140751447720016) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321931657363) (lf 7084261372214724771856) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 11677384750) (lf 12953526453) (lf 12953526453)) (node (lf 761885) (lf 6124994647185017716744) (lf 761885) (lf 761885)) (lf 3424537)) (node (node (lf 84122707067016) (lf 86871619387416) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151800) (lf 117660629778496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1153012773601722382) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 734173611149213724) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 954848888547098652) (lf 7046897673) (lf 7046897673)) (node (lf 14027415751) (lf 1130511268542185492) (lf 14027415751) (lf 14027415751)) (node (lf 17248919761) (lf 135255903092846) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671497359) (lf 13422362659) (lf 10671497359) (lf 10671497359)) (node (lf 1482805) (lf 9371900839435329765406) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1062940781927301158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 208914457788476)) (node (node (lf 6641530511650192507012) (lf 7084333429808762830864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 7896161322331974303790) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 7305658325498614562824) (lf 1827031) (lf 1827031)) (lf 3277107)) (node (node (lf 846763051944411276) (lf 7895990173451506008088) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 10067050518) (lf 7047274535) (lf 7047274535)) (lf 3244397)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 828747552714588168) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 127554355527716) (lf 1908965) (lf 1908965))) (node (node (lf 110511187370117) (lf 1144001175226966046) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 8265105201110486532124) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 12348489755) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 8560172046994641551398) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957257) (lf 1144030862041055299) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 954857684640120876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972287513) (lf 1044942876092203076) (lf 48933972287513) (lf 48933972287513)) (lf 17248821441)) (node (node (lf 118207768879239) (lf 105562780467216) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 117659824472116) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 140746615881736) (lf 827459) (lf 827459)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 1130481581190922252) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 135252279214136) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 7822203200455068467230) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 16846258284) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386258998) (lf 1044942872669519940) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161191059) (lf 6420169578360718196752) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 127553751547992) (lf 1728715) (lf 1728715)) (lf 3227913)) (node (node (lf 48929945329673) (lf 9371954874934276915216) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 15033172022) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 82472901722126) (lf 1892515) (lf 1892515)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 3825524745) (lf 7379481341585722294300) (lf 3825524745) (lf 3825524745)) (node (lf 128106595131529) (lf 1098963530625744908) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 134154378182736) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 117653516083254) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362461201) (lf 7822284265248361283614) (lf 4362461201) (lf 4362461201)) (node (lf 990909030104334484) (lf 1130537657895387172) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248985273)) (node (node (lf 117108525670547) (lf 7895918111459421437968) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 1144009971319881774) (lf 516147) (lf 516147)) (node (lf 123160135106716) (lf 91268592222216) (lf 123160135106716) (lf 123160135106716)) (lf 3490077)) (node (node (lf 101165338624136) (lf 6420241640352802766872) (lf 101165338624136) (lf 101165338624136)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 675621313871790100) (lf 15638241477) (lf 15638241477)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1008895937198424092) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 7379562406379015110684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027382927) (lf 85222083985428) (lf 14027382927) (lf 14027382927)) (node (lf 130857723298000) (lf 17181884534) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 11745222795) (lf 963880277192015939) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 783720896786710572) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1130537658029604902) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884563509310)) (node (node (lf 7822230220957683957892) (lf 8264925050528321617936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 9371909855430677545006) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1153012773199069192) (lf 1826975) (lf 1826975)) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 7084360455804573614104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 139653010145376) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 6789149499130388987926) (lf 6912794663) (lf 6912794663)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 117657945423896) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 891797947497889800) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 17181212708) (lf 7315742795) (lf 7315742795))) (node (node (lf 900799099506311300) (lf 864785697394393132) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 774706000950558750) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843409) (lf 13154607172) (lf 1843409) (lf 1843409)) (node (lf 134706483601589) (lf 1153035864956862502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697043081) (lf 5829855753602429288464) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 105564659515436) (lf 31339772796951) (lf 31339772796951)) (node (lf 778323) (lf 1107993270875504708) (lf 778323) (lf 778323)) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 109960827043856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864795044384964764) (lf 8265096207105371308084) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843811) (lf 91268860657676) (lf 843811) (lf 843811)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 95668720124038) (lf 7895918118056491204636) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627318318) (lf 13154058308) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9887652990688889487364) (lf 900818886352986164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 7084360459103108497438) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 2097179) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 1153035867104346182) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 7379400270195359711248) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 8265105209906579554348) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130537662458789992) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 10330573028832560988180) (lf 85772107743256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325167) (lf 1144030862041055286) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 91268994875406) (lf 1990851) (lf 1990851)) (lf 3178841))) (node (node (node (lf 4764803079) (lf 900803493190197272) (lf 4764803079) (lf 4764803079)) (node (lf 303113) (lf 8264925057125391384604) (lf 303113) (lf 303113)) (node (lf 8560226109437932765320) (lf 1130512367651176462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718383) (lf 15838576728) (lf 17114718383) (lf 17114718383))) (node (node (lf 17043571204103) (lf 900825483422752832) (lf 17043571204103) (lf 17043571204103)) (node (lf 532497) (lf 109961766567966) (lf 532497) (lf 532497)) (node (lf 1098999269653250196) (lf 1130511269750145062) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753999134904)) (node (node (lf 117108525703317) (lf 774698304369164304) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 114358336749576) (lf 6510338079) (lf 6510338079)) (lf 3440927)) (node (node (lf 1302683) (lf 7822194189957278826520) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9932832788) (lf 15906676901) (lf 15906676901)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 783713199668355102) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 10403102742) (lf 13624729743) (lf 13624729743)) (node (lf 7986913395) (lf 1153012775078117412) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 14227767363) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 7822203208151649861676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 1130512370469748792) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099734106302)) (node (node (lf 47830836387863) (lf 7379508356586416799760) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575925) (lf 954862082686631988) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 882780299661443080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 10551960982613777399830) (lf 9371756720948718764056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026930679425286276) (lf 698134917183275016) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 8781397859094644441110) (lf 15638257831) (lf 15638257831)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3211639) (lf 90117) (lf 90117)) (node (lf 999886538786652302) (lf 1143997876691976216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736542807803314182) (lf 9127026696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 140747555405846) (lf 16577781927) (lf 16577781927))) (node (node (lf 4899151881) (lf 900806791725080606) (lf 4899151881) (lf 4899151881)) (node (lf 7315234859) (lf 116558702215196) (lf 7315234859) (lf 7315234859)) (node (lf 1071978771065159878) (lf 1130531059885998102) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16309182643) (lf 891802892078989348) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 15033172035) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 7379508371979579588652) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 1130538758749208632) (lf 48934106603593) (lf 48934106603593)) (lf 17249067233)) (node (node (lf 84023517546408279848181778) (lf 864770297587744784) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401323098192) (lf 8560181037701221892104) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375425))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 9371900836136794882072) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 1044920334828765192) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 130853024677926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 13087637548) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 7895981169550786134046) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 16846028880) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560181064089500958776) (lf 2023543) (lf 2023543))) (node (node (lf 114358941237384) (lf 7379382255796850196496) (lf 114358941237384) (lf 114358941237384)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1044943975603830854) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 1253401) (lf 117657408552976) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 954868679756480566) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (node (lf 319525) (lf 7379472334386467536924) (lf 319525) (lf 319525)) (node (lf 114912455614661) (lf 891797947766325260) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958119) (lf 13288276038) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743109) (lf 1144013269854871604) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 900806791724974110) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 1130504672546062372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001717) (lf 1153055658313941062) (lf 17249001717) (lf 17249001717))) (node (node (lf 46731190509573) (lf 6420178585559972954128) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639449) (lf 8264952088618760306734) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 78074452492296) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 101715094462601) (lf 6420178589958019465240) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197728441) (lf 7822320312737077985344) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 4764917767) (lf 1008895936929988632) (lf 4764917767) (lf 4764917767)) (node (lf 466953) (lf 8264952078723155656732) (lf 466953) (lf 466953)) (node (lf 1486246156182241290) (lf 747682760227078164) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17248936145) (lf 17181769832) (lf 17248936145) (lf 17248936145))) (node (node (lf 87420906365063) (lf 954868679756505152) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 137999850078246) (lf 65426915254295) (lf 65426915254295)) (lf 2056435)) (node (node (lf 117108525670533) (lf 9371720687753653223440) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 117659421818926) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 738665111585325064) (lf 1843423) (lf 1843423)) (lf 3375401)) (node (node (lf 10478164998020038606860) (lf 7084333434206809341976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940565910847266882) (lf 7896161336625625464904) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 13490512007) (lf 1130493675550572552) (lf 13490512007) (lf 13490512007)) (node (lf 1621353597059760200) (lf 108862657576996) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 110511187370119) (lf 963857187447791646) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234829) (lf 7896161312436369653788) (lf 7315234829) (lf 7315234829)) (node (lf 1071978771065127054) (lf 16845668388) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852679221) (lf 140748494929956) (lf 7852679221) (lf 7852679221))) (node (node (lf 1140957193) (lf 963886881576763476) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 864785690750533676) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 1130517868833275972) (lf 48934106505241) (lf 48934106505241)) (lf 2105569)) (node (node (lf 118207768879251) (lf 1008885487811084304) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 7822320306140008218676) (lf 499741) (lf 499741)) (node (lf 140752589668560) (lf 1153035862943596552) (lf 140752589668560) (lf 140752589668560)) (lf 3522881))) (node (node (node (lf 1597579) (lf 734173610343907344) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 6346391615862070296604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 1130537656016338952) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194860933164) (lf 114361557975096) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476787339) (lf 95668450803758) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 7084333437505344225310) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 15570526312) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162423) (lf 936856480538820676) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3422724115) (lf 9371630615761105649680) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 116559775957036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 140754334302278) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 48929945346057) (lf 8265096187314162008080) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 963880277192015926) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1153030365653811212) (lf 1876131) (lf 1876131)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 711652308504789016) (lf 13221601413) (lf 13221601413)) (node (lf 466983) (lf 9371720694350722990108) (lf 466983) (lf 466983)) (node (lf 128106595147913) (lf 1130531059214909452) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958063) (lf 13959364688) (lf 1958063) (lf 1958063))) (node (node (lf 702640716170477700) (lf 1335350) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154485265) (lf 1144001175226859550) (lf 3154485265) (lf 3154485265)) (node (lf 121510330671253) (lf 1044925283906158628) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001657) (lf 140753863868504) (lf 17249001657) (lf 17249001657))) (node (node (lf 99516071190675) (lf 7379409277394614468624) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 954858784151748654) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 7305586267904576503816) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 101165338640532) (lf 7822131139562495524888) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441922748) (lf 123158187999296) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1153035863346249742) (lf 7852564549) (lf 7852564549)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786177097736) (lf 963856087936057372) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14027415695) (lf 891797948303196180) (lf 14027415695) (lf 14027415695)) (node (lf 17248886993) (lf 17181818990) (lf 17248886993) (lf 17248886993))) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 8265105202209998159902) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 1130533259983028262) (lf 135804116164807) (lf 135804116164807)) (lf 1711431637323710524)) (node (node (lf 7822122132367603810436) (lf 7379481334988652527632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466539) (lf 8265096203806836424750) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 747672310840082440) (lf 17114587351) (lf 17114587351)) (lf 3309875)) (node (node (lf 990878240020267148) (lf 8264925054926368129048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 139652204838996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 135249997512726) (lf 7986864231) (lf 7986864231)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 7822320290746845429784) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 1130504670667014152) (lf 14430036103) (lf 14430036103)) (node (lf 15638241481) (lf 129753378816036) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187435657) (lf 783720904101576748) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 9371909845535072895004) (lf 130303739076749) (lf 130303739076749)) (node (lf 184723389874192) (lf 12349300792) (lf 184723389874192) (lf 184723389874192)) (node (lf 13724904574675183108148) (lf 1153029267886997542) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724190736521) (lf 1008923970718318659) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 1008900880973873196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 1130531062973005892) (lf 53332287234073) (lf 53332287234073)) (lf 3162371)) (node (node (lf 118208171532435) (lf 7822284257551779889168) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 78074720927756) (lf 876647) (lf 876647)) (lf 3227973))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7379409283991684235292) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 17181376568) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 1144009973803499566) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 7895990176750040891422) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 15973179502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 140750642413636) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 6641530507245635469328) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 7896161321232462676012) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 138004279394392) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 48932092846101) (lf 702645108377616408) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 17046683702) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 6124994650483552600078) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 89620398653464) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897703) (lf 95667980976156) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035209) (lf 140747891376140) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718439) (lf 135253889826896) (lf 17114718439) (lf 17114718439))) (node (node (lf 774704907479523460) (lf 123156241842230) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 532525) (lf 7896071241543333707806) (lf 532525) (lf 532525)) (node (lf 1098999269653364884) (lf 828753601303609382) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443580601)) (node (node (lf 117110136283283) (lf 9371657637358869921808) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 7379562416274619760686) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 101164197019656) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 237595) (lf 774702702415675416) (lf 237595) (lf 237595)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 1144003926019784732) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 14966988943) (lf 1044920335634071572) (lf 14966988943) (lf 14966988943)) (node (lf 140753462198480) (lf 747687704002871332) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938911367) (lf 963880284506996808) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 7084333445201925619756) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884026638398)) (node (node (lf 7822230220957885309060) (lf 9371729694952907980816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 9371954891426951331886) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 7674674271766769500168) (lf 17114587295) (lf 17114587295)) (lf 3408183)) (node (node (lf 1302559) (lf 7379508360984463310872) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 7305658333195195957270) (lf 16040927463) (lf 16040927463)) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1130512367248523272) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 101166210285606) (lf 7449960523) (lf 7449960523))) (node (node (lf 900803497552822404) (lf 864785690951942188) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763674252) (lf 7084324430306089467934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 16845930564) (lf 15101206673) (lf 15101206673)) (node (lf 16443547861) (lf 1044926379995103270) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724123619464) (lf 6420151563962208682000) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508531) (lf 7822284272944942678060) (lf 65424767508531) (lf 65424767508531)) (node (lf 778267) (lf 1130538759554515012) (lf 778267) (lf 778267)) (lf 3227907)) (node (node (lf 963857191877664914) (lf 7822320286348798918672) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 101164465455116) (lf 942187) (lf 942187)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 900809545336029200) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504802) (lf 6420241642551826022428) (lf 126455515504802) (lf 126455515504802)) (node (lf 57730333810761) (lf 747682759690207244) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 127556503011396) (lf 17114718443) (lf 17114718443))) (node (node (lf 86321394720907) (lf 12080930868) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 98966650126366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 2097307) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783975) (lf 1044943972181147718) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 85771570872336) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 9371909854331165917228) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 1130538761970434152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326223)) (node (node (lf 10330573028832560988168) (lf 7895909108658213191704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 1008923970718318646) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 101164599672846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211609))) (node (node (node (lf 1543626759) (lf 900827138058944536) (lf 1543626759) (lf 1543626759)) (node (lf 860197) (lf 9371729701549977747484) (lf 860197) (lf 860197)) (node (lf 1044945627757707400) (lf 1044920335231418382) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960233) (lf 15972810840) (lf 16040960233) (lf 16040960233))) (node (node (lf 25840603766799) (lf 900827140743299136) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 7822320294045380313118) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 891803996086911014) (lf 1761367) (lf 1761367)) (lf 135256306679992)) (node (node (lf 99516071190661) (lf 7084324422609508073488) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9127526408) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 116561655005256) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845)) (lf 3260771))) (node (node (node (lf 7305658333200028598407) (lf 810734798842003486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 9371810766343270563868) (lf 15772016811) (lf 15772016811)) (node (lf 16040681615) (lf 1130494776001740822) (lf 16040681615) (lf 16040681615)) (node (lf 16577896691) (lf 7305793448880598712356) (lf 16577896691) (lf 16577896691))) (node (node (lf 6420178585566483398790) (lf 14228676692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 7895990184446622285868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 138001058037816) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 98965710602256) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 963869282075590708) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 8560172030501967134728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 10551960982613777399822) (lf 864774695634255896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 698136016694919176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 1153012774138593302) (lf 16577847527) (lf 16577847527)) (lf 3178869))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 999903581552459926) (lf 7379562404179991855128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 10402988040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760533807327459983364) (lf 10940039198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 117658213859356) (lf 59926403964941) (lf 59926403964941)) (node (lf 999913480043151502) (lf 1130537656955863062) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224480056519836713138) (lf 8560181053094384680996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 15033983072) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 140754334187576) (lf 48934106603545) (lf 48934106603545)) (lf 17249067201)) (node (node (lf 84023517546404981246148614) (lf 900799095143579664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499765) (lf 8265006135112823734324) (lf 499765) (lf 499765)) (node (lf 123709958095056) (lf 1153030365385375752) (lf 123709958095056) (lf 123709958095056)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8265105198911463276568) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 135251071254566) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 1008900885470511148) (lf 5033287691) (lf 5033287691)) (node (lf 3154468879) (lf 8264916051025648255006) (lf 3154468879) (lf 3154468879)) (node (lf 5839167571) (lf 720923) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 936849883469054008) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114358941221000) (lf 83572547584016) (lf 114358941221000) (lf 114358941221000)) (node (lf 93694038668630720082395158) (lf 7822320301741961707564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (lf 3416479)) (node (node (lf 13745439023113) (lf 123154966773776) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 963875879145439286) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 3825524773) (lf 94568469331996) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147973) (lf 1130512367516958732) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 127556637229126) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 105557411676195) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 10603642910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 1044949469739286608) (lf 16577896681) (lf 16577896681))) (node (node (lf 46732801187861) (lf 6641539514444890226704) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 864786790262161454) (lf 4362543129) (lf 4362543129)) (node (lf 761941) (lf 81372987424776) (lf 761941) (lf 761941)) (lf 3326231)) (node (node (lf 101715094446217) (lf 7084261376612771282968) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 9371846814931498893376) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 17181032462) (lf 7852630117) (lf 7852630117)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 1144003925751349272) (lf 4765048839) (lf 4765048839)) (node (lf 860217) (lf 864776894657511452) (lf 860217) (lf 860217)) (node (lf 1925323) (lf 1130494775867523092) (lf 1925323) (lf 1925323)) (node (lf 17248919785) (lf 135255768875116) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956871) (lf 963875879145463872) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 139648580960286) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 1044926383417786406) (lf 65426781003799) (lf 65426781003799)) (lf 2056427)) (node (node (lf 117110136348821) (lf 6641611572038928285712) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 123156980039726) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 9002749773083725561864) (lf 17114603743) (lf 17114603743)) (lf 3195179)) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 9371900862525073948744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449944167) (lf 101165136543766) (lf 7449944167) (lf 7449944167)) (lf 3178861)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 303139) (lf 8265006119719660945432) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 747682759421771784) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908967) (lf 114360215797796) (lf 1908967) (lf 1908967))) (node (node (lf 84122371432581) (lf 1008895937332641822) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770662473870) (lf 11141341222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852564565) (lf 8560118003799113007142) (lf 7852564565) (lf 7852564565))) (node (node (lf 44531361882121) (lf 1008922875703066708) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 900814488306368556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 107762542116932) (lf 53332287332425) (lf 53332287332425)) (lf 2105537)) (node (node (lf 87421443301511) (lf 1143993478645465104) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 9371846808334429126708) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1044909887320686600) (lf 140752589652176) (lf 140752589652176)) (lf 3547567))) (node (node (node (lf 1335443) (lf 774708755769425936) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 6420178592157042720796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1130538755527983112) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 12348751928) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 7379481342685233922078) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 16846225512) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 8560226106682844512324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3422740499) (lf 5829873768000938803216) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 138002668650576) (lf 2056415) (lf 2056415)) (lf 3178761)) (node (node (lf 48932092846103) (lf 9371900831738748370960) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 14227767350) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 140746884317196) (lf 1925351) (lf 1925351)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 774708756306296856) (lf 11074183301) (lf 11074183301)) (node (lf 319497) (lf 783712100693688348) (lf 319497) (lf 319497)) (node (lf 128107132035269) (lf 1062934733606715404) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718443) (lf 127557308317776) (lf 17114718443) (lf 17114718443))) (node (node (lf 774698310208405636) (lf 548918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532527) (lf 7379562407478526738462) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 1062939682415673380) (lf 134704470204565) (lf 134704470204565)) (lf 16577798329)) (node (node (lf 117108257235091) (lf 86871082516496) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 963865983540707374) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 675614716802023432) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 828746454143238280) (lf 7895918115857467949080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 139650862661696) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 140747018534926) (lf 15906709733) (lf 15906709733)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1008892084880850972) (lf 1400875) (lf 1400875)) (node (lf 14966988999) (lf 1130512368053829652) (lf 14966988999) (lf 14966988999)) (node (lf 1153052362330144976) (lf 135256305746036) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 96217938911371) (lf 954873077803057219) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864371) (lf 9371909846634584522782) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1130534359494672422) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 7822230220957885309074) (lf 95667175669776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466523) (lf 9371900848231422787630) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 990895282651873428) (lf 9371729699350954491928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 17181098006) (lf 7449927751) (lf 7449927751)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 7896107267041817853976) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 882790748243132424) (lf 15503777927) (lf 15503777927)) (node (lf 1908937) (lf 134151425392676) (lf 1908937) (lf 1908937))) (node (node (lf 684626317392527492) (lf 810742501865848876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712329) (lf 16845832248) (lf 1712329) (lf 1712329)) (node (lf 16443662549) (lf 936839987864404006) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 1144031961552699459) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 1144008871808253996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 1130533261996294212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3187075)) (node (node (lf 118208171532423) (lf 8265006115321614434320) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 139650057355316) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 81373255860236) (lf 942183) (lf 942183)) (lf 3260741))) (node (node (node (lf 872488965) (lf 79169333936144) (lf 872488965) (lf 872488965)) (node (lf 3691372583) (lf 86871887822876) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745221) (lf 10403020812) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 108864805060676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957888523) (lf 98966985687092) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971407) (lf 8264925058224903012382) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 16846274670) (lf 1744981) (lf 1744981)) (node (lf 13798732086115580952630) (lf 936857580050448454) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161207443) (lf 702640710331105296) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8265096202707324796972) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 48932092846089) (lf 7084252369413516525592) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 963886874261880886) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 8781325797102559870990) (lf 1925315) (lf 1925315)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 83567380447256) (lf 1543577607) (lf 1543577607)) (node (lf 7046750217) (lf 7822203199355556839452) (lf 7046750217) (lf 7046750217)) (node (lf 1044949476249747652) (lf 10403037198) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 17181573200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 139648916504630) (lf 1171471) (lf 1171471)) (node (lf 368657) (lf 8265006123018195828766) (lf 368657) (lf 368657)) (node (lf 1098995421161226388) (lf 1130504672680280102) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248886969)) (node (node (lf 86321931657349) (lf 6420241635954756255760) (lf 86321931657349) (lf 86321931657349)) (node (lf 417819) (lf 105564793733166) (lf 417819) (lf 417819)) (node (lf 6510338135) (lf 107761266884616) (lf 6510338135) (lf 6510338135)) (lf 3359007)) (node (node (lf 253979) (lf 7084324427007554584600) (lf 253979) (lf 253979)) (node (lf 614467) (lf 8265105220901695832128) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 101165002326036) (lf 16443613413) (lf 16443613413)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 774706000279396382) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 16040730767) (lf 1130531059751780372) (lf 16040730767) (lf 16040730767)) (node (lf 140753462165712) (lf 8781397866791225835556) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10671480967) (lf 1144024264971190339) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 7379481350381815316524) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 140754334040102) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14093884494345342271550)) (node (node (lf 1237015) (lf 810727101388193808) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 864790088797044788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 828737104132898824) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 10551816850382935736334) (lf 98966247473176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276696404162) (lf 9371954912317672259668) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 7674593214670058078230) (lf 16577798375) (lf 16577798375)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 936833943771676680) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 114360350015526) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022609030) (lf 11543085091) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 7379472335485979164702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712273) (lf 13288128539) (lf 1712273) (lf 1712273)) (node (lf 16443547829) (lf 140748629147686) (lf 16443547829) (lf 16443547829))) (node (node (lf 936828446616682632) (lf 6641512492847125954576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 1130517868967493702) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260675)) (node (node (lf 963853893275631750) (lf 7896107262643771342864) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592311) (lf 9371954894725486215220) (lf 4362592311) (lf 4362592311)) (node (lf 876611) (lf 114358605185036) (lf 876611) (lf 876611)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 6641602571436743295004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 1130494775330652172) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958123) (lf 135253084520516) (lf 1958123) (lf 1958123))) (node (node (lf 95117487743115) (lf 963869282075697204) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 8264952079822667284510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 2097403) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 140750776631366) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 7822122127965194256400) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 9371954890327439704108) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 140754334580840) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 10330573028832560971784) (lf 8264843990133075312664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1144019871287591070) (lf 1144031961552699446) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (lf 3277145))) (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (node (lf 3825508361) (lf 7084360458003596869660) (lf 3825508361) (lf 3825508361)) (node (lf 1044949476249747592) (lf 1130531059349127182) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17248936173) (lf 16509747288) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961448974183116652550) (lf 12885426211) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 7896107270340352737310) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254355) (lf 1130512369261789222) (lf 65426915254355) (lf 65426915254355)) (lf 140753999036600)) (node (node (lf 117108257235077) (lf 94567664025616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 1269899) (lf 9371720692151699734552) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 117661166649416) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 17181081620) (lf 16443547813) (lf 16443547813)) (lf 3309923))) (node (node (node (lf 1122313) (lf 89620801306654) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907023) (lf 882790749182656534) (lf 14966907023) (lf 14966907023)) (node (lf 16443662547) (lf 882795692824231972) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 1044936279022436408) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445881521099197104318)) (node (node (lf 30238650327059) (lf 7822230214356251344912) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575901) (lf 1008905279020384308) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 1153029265873731592) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506491)) (node (node (lf 86441664369572064459407374) (lf 10200989720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276495052932) (lf 698139315229851656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 936831191771381782) (lf 16040911047) (lf 16040911047)) (lf 3195253))))) (node (node (node (node (node (lf 155655) (lf 3277175) (lf 155655) (lf 155655)) (node (lf 999903581552459918) (lf 105563317338136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430052551) (lf 16845438984) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 101166076067876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 123155772080156) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074081079438) (lf 1130538756467507222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007157) (lf 1153030367264423972) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 17046683715) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 891820488761327684) (lf 53332287348809) (lf 53332287348809)) (lf 17249067233)) (node (node (lf 84023517546408279848181766) (lf 9664118800) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094009373) (lf 9371810779537410097204) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 936823495189987336) (lf 140752589668572) (lf 140752589668572)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 9371909843336049639448) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 17181229094) (lf 7315742765) (lf 7315742765))) (node (node (lf 9597722763) (lf 1144008874291871788) (lf 9597722763) (lf 9597722763)) (node (lf 7449468971) (lf 9371720695450234617886) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1269848) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260727) (lf 1044936275599753272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1204243) (lf 7822104113566684741648) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 8265042159511796252716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (lf 3449251)) (node (node (lf 31337759301653) (lf 139647641436176) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 1008911876090232886) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 17181016076) (lf 1990885) (lf 1990885)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 954852740864573456) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 7822194192156302082076) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 936833944040112140) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089199) (lf 135253218738246) (lf 2089199) (lf 2089199))) (node (node (lf 95118293049477) (lf 105557613084726) (lf 95118293049477) (lf 95118293049477)) (node (lf 385069) (lf 963857187447685150) (lf 385069) (lf 385069)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 1107999865461997648) (lf 16577896633) (lf 16577896633))) (node (node (lf 83418980840614172431630340) (lf 711647909585862672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 900815587817996334) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820701) (lf 82472499068936) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 828746454143238280) (lf 7379409281792660979736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 7674593210272011567118) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 9597689991) (lf 9597689991)) (node (lf 860169) (lf 10469425180) (lf 860169) (lf 860169)) (node (lf 1663115) (lf 1130504671472320532) (lf 1663115) (lf 1663115)) (node (lf 15906709713) (lf 17181802604) (lf 15906709713) (lf 15906709713))) (node (node (lf 96217938927759) (lf 1144019866924638272) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089970077883973778) (lf 7896161313535881281566) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 65426780905495) (lf 1130531060959739942) (lf 65426780905495) (lf 65426780905495)) (lf 208914994659388)) (node (node (lf 117110136283269) (lf 783705503623921680) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 139649654702126) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1153011673687425032) (lf 15101321375) (lf 15101321375)) (lf 3195187)) (node (node (lf 121506572181645) (lf 7822203197156533583896) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 117661971955796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 114359276273686) (lf 7047274567) (lf 7047274567)) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 319523) (lf 9371810764144247308312) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1130494775062216712) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 11006574628) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499205) (lf 1144003926154002462) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 9371900838335818137628) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 1153022670817132582) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1144030862041055267) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 11543167020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332377) (lf 138001863344196) (lf 53332287332377) (lf 53332287332377)) (lf 17248821441)) (node (node (lf 118208171548823) (lf 7379562399781945344016) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559213) (lf 116560312827956) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1107960283043397640) (lf 843877) (lf 843877)) (lf 3178821))) (node (node (node (lf 1597587) (lf 878296495001272336) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 711654506655629340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 140754333794312) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 127555697705016) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 15838961772) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390102) (lf 1153035866970128452) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10134659219) (lf 6346382602065745772560) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 123156845821996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 1044949473161969744) (lf 1826971) (lf 1826971)) (lf 3211529)) (node (node (lf 31337759285257) (lf 9371909838938003128336) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 14362001462) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 81373390077966) (lf 1892547) (lf 1892547)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 13221666949) (lf 13221666949)) (node (lf 860199) (lf 7084333436405832597532) (lf 860199) (lf 860199)) (node (lf 114912455598217) (lf 1130533258238197772) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 130855843250256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907479523466) (lf 116553870237750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 385041) (lf 105563719991326) (lf 385041) (lf 385041)) (node (lf 1098999269653364932) (lf 1130533259848810532) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248985321)) (node (node (lf 99516339626131) (lf 7822131135164449013776) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532881048) (lf 1008901980485500974) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832803997) (lf 90169080578056) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 101165338640520) (lf 8264852997332330070040) (lf 101165338640520) (lf 101165338640520)) (node (lf 140750441906360) (lf 7896161332227578953792) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 82473304375316) (lf 16443580645) (lf 16443580645)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 1144000075715231772) (lf 3154485291) (lf 3154485291)) (node (lf 16040730823) (lf 936833944576983060) (lf 16040730823) (lf 16040730823)) (node (lf 140753462198504) (lf 17181868148) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671480971) (lf 954873085252239432) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412501) (lf 9371954882630858309662) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 1098969578946330662) (lf 135804116164759) (lf 135804116164759)) (lf 1720444884563640382)) (node (node (lf 7822230218758660702340) (lf 7822203192758487072784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 8265105211006091182126) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 9002758780282980319240) (lf 2089183) (lf 2089183)) (lf 3424565)) (node (node (lf 990895282651873420) (lf 810731499434704920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853765) (lf 139652339056726) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 738672808166719510) (lf 7986798663) (lf 7986798663)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1130511267736879112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 135250937036836) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 94568939175980) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 6641602572536254922782) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027399313) (lf 13153894427) (lf 14027399313) (lf 14027399313)) (node (lf 16443662517) (lf 8560226090190170095654) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059465) (lf 5756068777307456864272) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 7379562415175108132908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 711652314142883974) (lf 9371810759746200797200) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12684992669) (lf 7896161325630509187124) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 90169349013516) (lf 843843) (lf 843843)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 864770297789153296) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7822131141761518780444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 738675560435449868) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 114362363281476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 24740957921293) (lf 900818892459933748) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610195) (lf 16510050422) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114783987) (lf 8560226107782356140102) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 7084252365015470014480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 9371900847131911159852) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1130534363923857512) (lf 2056395) (lf 2056395)) (lf 3211535)) (node (node (lf 10330428896601853558792) (lf 7379400274593406222360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226783) (lf 1008922871206674486) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 466981) (lf 7895990175650529263644) (lf 466981) (lf 466981)) (node (lf 936859236700815496) (lf 1130511268139532302) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 15570108504) (lf 16040911023) (lf 16040911023))) (node (node (lf 17043571204107) (lf 139646432993334) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362444817) (lf 9371810767442782191646) (lf 4362444817) (lf 4362444817)) (node (lf 9003002017000365523092) (lf 882796796832153638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999134952)) (node (node (lf 99516339658901) (lf 6641602564839673528336) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455200006170) (lf 7822284274044454305838) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523620447) (lf 108860778528776) (lf 8523620447) (lf 8523620447)) (lf 3408159)) (node (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 114359142055956) (lf 15906676933) (lf 15906676933)) (lf 3195235))) (node (node (node (lf 13355901063) (lf 774708756708950046) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 7896071240443822080028) (lf 15772000427) (lf 15772000427)) (node (lf 16040681671) (lf 1130537656821645332) (lf 16040681671) (lf 16040681671)) (node (lf 140753327947984) (lf 9002758795676143108132) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 11745222791) (lf 14227767331) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 1130511270958104632) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106334)) (node (node (lf 30238650343447) (lf 7084360451406527102992) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 12080037940) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 7674728314962298044424) (lf 53332690018385) (lf 53332690018385)) (lf 3506487)) (node (node (lf 10551960965571011592206) (lf 8264952076524132401176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 954873085387358340) (lf 9371954913417183887446) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 747680007421476886) (lf 15638257863) (lf 15638257863)) (lf 3309935)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 3557138469) (lf 7896161310237346398232) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 85221278679048) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 11140792358) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609028) (lf 11544059948) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062952877763625100) (lf 94568603549726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 16443416757) (lf 7305793459875714990136) (lf 16443416757) (lf 16443416757))) (node (node (lf 936828446616682632) (lf 684626311821590544) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 108862053744710) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 963857191877664902) (lf 8265042144118633463824) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592303) (lf 900825483422728246) (lf 4362592303) (lf 4362592303)) (node (lf 942147) (lf 9395961868) (lf 942147) (lf 942147)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 9663963152) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 774704901438930972) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 828747552983023628) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 17181474884) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 1008905283517022260) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 9371756724247253647390) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 1153051260267364422) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 9371648630159615164432) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 84122774184073) (lf 9371648634557661675544) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1144037459110920246) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9530179598) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 954846689523949592) (lf 4764852231) (lf 4764852231)) (node (lf 7046897701) (lf 7379508363183486566428) (lf 7046897701) (lf 7046897701)) (node (lf 1044949476249731208) (lf 10403086356) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17248936169) (lf 2097240) (lf 17248936169) (lf 17248936169))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 116558836432926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 936839992360697894) (lf 65426915254343) (lf 65426915254343)) (lf 140753864818872)) (node (node (lf 117110136316053) (lf 7822194185559232315408) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548443) (lf 7896107279136445759534) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 135249057988616) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 1286173) (lf 6641611576436974796824) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1153011674492731412) (lf 15369543845) (lf 15369543845)) (lf 3178857))) (node (node (node (lf 1677860873) (lf 86865915330590) (lf 1677860873) (lf 1677860873)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 1130511268676403222) (lf 16040648847) (lf 16040648847)) (node (lf 16443662515) (lf 8560172045895129923620) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 9371729710346070769708) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1130531062167699512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 47830836371475) (lf 8264952072126085890064) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 1144013269854765108) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 7674737322161552801800) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 105014031999119) (lf 963853888912801816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1130484879457419272) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098960780235833366) (lf 16040911015) (lf 16040911015)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p29032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efa804c04508a9401e28f90058a461212801c5d71fb91d463a883570fa21df2800c06b047f085c2ff823e9f9f01ac79f47618f021d827a8c56b1ea11d167e787448483085c12082009ff3085c301823a9e7f085c79f4fbf87a2170c7df44cb87a63fe2263c4cb098d0fa61e883e89fff01d47cb4ffd8bce100a7fdc0f100613fe627084049fef02a429d4fe78cb23d42278c1c51fcd13ae27884ea9feb11f429d4ff387b601dc27984168faf18e42d187f1101e1f5a005c00b01b93fc602783f89eaf0e8c3f3c5571ead003e2f586170d66200c404880f0f021f5c3a285a3001e0612245c80f0fcd121e243852b09151cd640687348fe720143f94fef8516171c7ed4779903e1de41ab4fed897a00f40a34feb8f021d122c7c58f08053fa60ab80d09e43085c79044d9837e026a26ac4d50a4213627f3c04101350fee1ec83fa9fcb037439c879c9fc7153c0f54fe18a6214ac27a479986d60aea3c8c791101e01943cc473f901a1cfa7efc31f0d653f761ec804b07f13f6e30b862a8b6316bc2d8803089d713ac29d4fd98bda18e27ebc5ed08053f5602380ca9fa71adc2dd4fd180b23f1a7e7c78110113f3640787d70b451e663cd8f7c8d6b1d343ab46b18f321e422cac6b50b2a1ac27e5c03709f93f262fc84c89f8f0f4c2f784df08093f161dd85731eb93f0e3d0860b0f8e1f8a27ec3d10b9612ec1f444fb89f614a427e4fc1894e13e27dfc4bd07d11ce640287389f7b006400a81969f7700540cc47438fea1d0a18bc6bd03350c4e18b835b06253ee60ea8557075e1bc476e81f89f6f15a420384f49f6b152c7d9c5610b093c8603c8f209f63063c2b684f89e5705642a784d28b1312642b185889bab15bc32386f6835f0ee4795419f833e37540d88e2c833f06bc0da8dd88337067c010819a84bf097c7d88e1104ba38ba7d8c26104d2381a12fcd5d1aa6097c6a74faf9cde386417b8ddc9f5b085402482289f570d0c19a833f13f53ea609781689f4f127c7d2c70b0b153e8e2458483015a03ea118c5df0461131e263853a840f0d7c1ac8567040d3e86077803084830edc1204f9f825e06627b1c52d090908160ec8f6304093e7605380fa9f3715a429d4f99814e033277dc1d91df614ea7c8c1511f213e5e10b86030481163628f8523090508162b882048b17163428f858a8eff0d5c3c6877e9f2b0ca47c9c8230eeb202c3ba4f918a9e3b427c7c297053e09d40654f2d876e3cb20f7c1d703dd3e362b385849f17029c0654f8989521a127c3c79b0ffb203c3fe4f85843209d40184f8387620f127c0c0e502453dfe01185ba9efb17c4201c3d308053dee1e98065080920063fa88009ef3013c0b54f77842e17fc2dd4799901e1cba396c799101a1cb2409cd0105e231da3d8c80b0f611c9640987250f9615f27bac37d07810f9e1e883e688030f4c2004f73901a1e627b8cf711c42090c7084f7184b63dbe1278e049edb019c03684849ed724a448f8181123119f6371867c9ed30f442e1843107cd3d9e2b185848cfb19f429d4f6584e602ac07d4f63825e05aa069c57307761bf2067c0cf002e034a7b0c1d5074e05dc0fc4f5f8f9e1f443c44f5d83b208127adc3b50df90f3e27487270eb105ce0e9857d097e07820b6c16d003205ca1e6c21500861774183822e813f0f3c1ac83cc813b027c00a809c8e33013c1fb471780261c6438b4f598dc21adc37d85290d093d5e2bf8f558de63d4e40e87c88e93202c3a44f178012000478b4f5187721bfa264c217047d131626284c90a753d3e10b85f904790ace05582b301f51ef634f86da8e3f1c7c3de85148dff1b8437f4f4d842e08e21fec3d907f93d2e1ec821500a200c27a4c5d707e93d1e2eb83fc8fdf20343f7446d88d211b4276853a9e8b177c02883f88f2f1f1c3cb475f897a284a391c7230ebd02be0ee80ae9e2f145478b83e89e871fd43de4f3388e211bc160472b8eba15fc39587d28eab3ccc3aa4f418c660b0279fc603047d3cf610b82409e7704cc0cb4f39825e065a769c54d1da53cde07c82c09e6b0e5c0f64f33903e1f22798c16302a200c2797c14d02ba00c20f6c54f03d93cb62b881d901f2081a795c6e10ade196437e4f29842e18141204f2787220f2a792c7930e672014399473d8fea1cf23f4c8050fd13c8e40787909e43181411f47b3903e1eca78fc74d0f951ede77187ca8f6b1f443db47278e4e1ed278ec7b70fa21dda78dc38f1e053c6628a8f178f22203c3dd4f158ede202c3a746f98dc21be2789c791101e1f82788c76f1016205a787c27305793c3639488189e1702c43128f029e130d1c76c4f07895600c2162c36b05893c1610c821b06e93c0e139829a9e030d7415e4eff9dde0f0277ec7850e9b20543a64efb826a08123b6c8150ed93be61ee83df0a753bde25284e89deb04e4779c68709a53bc60e9854903c13bbe77187849ddb0e540ab8ed09dd7152437347d582be07423c5c72b0f151c5638a87d50b453ba609780309dcf07641034ee5894e134a771c81510253b863c18edf903e1d5276ec8250eb71f443ad481d903e207276dc0b105353b661c683c49daf0e4c14b4ed5903a207c3c14ed3872e07ba394c7290ea107b60eb815903d93b460eb81ec8b07074c2a1837d03c116060ea8559074207e228bc5830a2e1602767c62306e214ea766c4650905) (ReplayFast.packedGroup 6 0x3fd623c8ff4a07f174c81ec305045d111622283f88e5b17b402c8035021a100c3968084a077177411750398a3e13e281bc3931e0540d60c58136a06701ac7e450318ba608b27cdc4a71f3540be25e83e8a05b1a7c26a502b837e0252202c4e108461012814c5df045d409e1b2829aa04b01142278098a047177c11650218996138438fc71f0f3d407e03481c30129403e0218228a00b011404c4fe58ad213d27ebc06d089602627cfc04508a202623fac12f201e3e7a15cc2b90fe936de2588681026d132e03184ca846f08dc6db4f698afa1dec3e5458f89261eb43d58f231ee6163a70ac05f1fae0ab47f24e0b84f616ea704c5290a6212225afc2ad0c71133626683fc846f382c1ff8b5f00d608dc70483e11f921152704ce15046e38242288e109c2b382c02f82370832179c2018f730fbe3da411b84190bce182c2e090051c293efe1ff84869ed309947034e0b96be3c847054f259e26182a6f1c3b307952d7e6db8e051c1a04245af82370832378c2288e091c1e017c7be82a90f3a1ce406e80030f363c8c27e824b1c0e1b4c70a4de3849e38426e9c5c7014200ec14580b91e4a0f9a5afc23716be3dc25d5c24f1d111ebe3d78f6896bf112c7054ac38e9a160a4ffc5c10c151f762df860a8f5f1e4c3d7849286130c2426747a38f4a1d2a3b0c1ad063e138c4ff42379f7e08da389c153026d0a7e01d8f68846f36dc7028bab0e260a7c3ee8de31efa1e8c3b085f100be08dc3e18ac2942b172c1f44237942a2d7c0c082a9046d2eae7b88ff11c152b0e5618add02ee2eaa561c17b02f22b0a5afc7c3138d1c6e38d80dc933f0114742480b80da026a3eece0d133e202a389cdb7203e1f74389829f16be021c6e985f91e7a39f632584869ba70a7c38987dd203e40840e28e0b1bc6383c27090071cfa2f8c3698dd3097e3852810ce050496381a80fcf711f7f1f74800848696bf121c3e190211f7e036c80f864b16bd3efe80f8adc9edf02a40654cc985c204da3eec06d0f8e1f147b78e108f9f00fc04c47139c1a1f746648713007e38343e78e858ba20fe273ec80f0da6134a664ce0d133f01b43e28e848e371ce438d47139b6e38343898cc90fba4092389ce0d133e1c4c66487dd20451c4e664829f00da1f1c38981c520391c4e6f18e0f00b638446e98e091b2e38143c6812900720f44050820f0e251f763ee806d0f8a3efc73e84311d114096706899f1fe2408a80dc56704053326706899f20363324811c121053e40864ce901f9c16383c2708de2a03b381470382531c21406e03684170b4a01141fc50058da238627f8c06d0f893326664806d10163832664c04502420262663c5730411207e6638cc90a751f0e2b882028b1f163c1f3429f9fe24014034881f0f8a0a7c020803f008a1f0c706500580d2207c3e2829f008a1f7470647138e261e3a7f8c069053e00640ce47c3811a1f0c4cfcdb70206365a3e1c99d200e203c3e184d1133e266c2808e0e903f0a7c00c8069033a070c40f8e069f7f10ec2178e7e9d9f119c2444e7b8bfa105a14fce7b00d20a7c7034e859c2210ec7074e8385020bac3b34e7b80d2207c3e284870cbe386240fc2651c2120562eb83f8901f14a42988484901b119c018480b9c1e108c7054807817600c2402c54d03d51f3e3e78e83084a3a223fac5ff1e791f763ee8e83083639f23eec42f084639ea3edc70d013d1f662b883bb1dcd1f4639e80128f9f10ec2118e848f8f181420b47c58bee105a3e1cf670ac640120b9c54302e51f061ec8ff0847301d411c424183b20902110c6e51d9d07860e981e083eb07540fa41fb83aa07ea106c20d0441078e0e981e287c70f441f143e587a20f921f5c3d107d507f60ea81fc83f307540fc41f783aa07da11bc20f046d10161e984048f1b10d47df475d8f1a1d723a9c78d0ea51df63e8877c8f031f443e7473b8f021cea3b4c7c70ed11c863e387208f431f1c3d0476f90161dba3bdc8150ef51d9e40a87668f4b207c3d24771903e1dc238ec7f50e391efe3fa88068f5f20143d74463901e118a3b2c80f0ec909c640782708ed720343b54713901a1c4a2d1c7dd0b451ea63ed85a28f4f1f642d1451d8f8a14723d2c7bf0a391df63e1851c8ef71f0428e44638f4e118a3b5c7a508c51da63d4846286af1df41ab47678ef60d5a16fc76b05bd1d963b382de8e3b1da416f42718eca09c2009c71d00251c6e38d80128e271c4c00947218e42004a7f1c1d71fc53f5e02f8fd69f1b15347c64fd188563f42118c21504613e263718f889bab1b846ea4f7d80ca3df238cc3d90e313d6e3708f5a9e930f647a44f4787b23d1a80cc07509910ace03882b29da7075c769413783b604da342c6e30d0909f610c827c8def1b8437b46fb8dc21bea37ec6e10df908ee10b823a83d3075c0f441eb83ae07aa0f8c1d703e108be10a822e84570854115422d842a08b21fbc3d907ed188e3728622882f0f6c20b42e784360b9a259c3df096508a610a822884070764101420983b20822100c1d904013bae1c58eea87f30f641fc43f587b20fd280bc0751e7d3f9e2b78fe69fe718047f9501580ea3f22069c6e101a5404e03c8f289e8b0f647a2423d806216bc11e4239842e066c0738238a0230624018500f81be00c214fc1c301350a6614c835d053d40362918488a017192c3384fbf807a)) (q (ReplayFast.packedGroup 6 0x14465fc259199531f608584211ba530fe23782671a4530ee085828b00fa0d7c1b8829b0fdb04944ae47238e4601f4899828b11460d7c1b8829b03b6149c29a81dd1e9601342e982630fda08ac26b824d19ae318c67784c116551fb61268cd28e4708342f984c884431a5c188420d9146006c00e835f06e20a6c29c852f06ce149c29a8221041a0af4391825904ce098c61d836d0a6a30dc6248c3f0ba617e479f87ec98770dc41b3820d0e460b041af829b02160a2c075895c98131fac3cb83e68fdb16ec11586848e470dc41b3820d057a149c29785390a6a0884451801b003a0db460487ed07c21c8c12d8257184630442fc85d11e7e16ec3f7c6d30d091fb66048bf905160d7c1b8829b06ce08341608cb30c2e0a8460a8fef0fca1fbc075895d1fb21fb2604c8a300863134022835f06e20a6c1b3820d057a32cc297853518121c8c12d8d111f9e405468c8c7d1a1a13e42718b2c98130dc41b3820d1146010c62682bd0542302260cc4c105ee2c1a604c5c70c2e18ac3f287ef0c72178c26447ed86e20d9c5fc8c19021e3ccc60e47238e4601440228c088e4730540218cc4841b30ec1068723181244cc1338f3d0bf2332a391c20d187644cc12c825b1e7a17e461145c98ab24432106c8a306be0dc414d8c3b196631341068af705560b3c65f903112b9083612185c90082185c01981d715ee291431582cf0fda2574391808d206208344eb813d18c530ee65981dd03b63d2c451804300660d7c1b8829b19be2fe41268c3b1e7a17e41338c4899bf0a2c67485c71fde2bdc3f582ab059e1e5c4ae83e720623034219849d19bd40c679e85f9093a19c2674cc15049a335c79e85f904ce344211ec217047933361ed848c989b33348968c4c999b0a1c1458ccc91470d7c1b8829b19d244bc4519030a273076c0ee9138a06330ec121824f186e40c462448a38516228a89cc22d042a16a4018513787420f02451c1db03ba227c4518030a26b44ac2289133a266090c12c8c0ca26732fc1268c08a25744ac12d824f197d44ae665824319c933a61af8371053644bc0ed81dd19d244ac0188215226544ae1af8371053644bc674912b2267090c666512f83b6077410b80310b5244bc6269133045a3332899c287114544be8978289114544c612d8c48a25f16a4897828b114544be1168c36a25b0a2461b512b8b5208b238fc4df0e3e3f1a115c307045544a61ef83db09ed17562eb85d5099d449e2a08eff0dd139f624a840701f239f2892c39d064a0f043c3c7750f0d02b62a780ad014e14ec1b081eea247150c839502d82ce40b2890c193032a00c288fc55703a6150c3bd511d84f20b0288dc56d031e080a88cc56d031e3d7288bc543220144562a191011e3e15f2889c5432202444678f857ea21f14c429584f8a21b07ec885c7550af9442640e8edf075e43740fd863301aa1232883c4a70ad2101c7db84f7220b1a8c881c1751f7144061c380b703c543fe2ab855915ad43f60728413090d43ee05880d5024143e62098030a1ef147c29187b085871af42b586fa857f0b0c1b282bea1eb15a40c584f8a1e705647f150d9872a4362878c7010d7a37527f3c6bd1fcd1c1e38390eb8c9243aa877c15909a143b63c5851ca1d70ee437e50e98a9a3bb2873c4af026d43960208098a1930d3486450e3871a0d1c1e450e180e23d3286fcf21090d130e2618816a1bb0ebc2af86f2a1b7119c05750d982ae07a286bc5d90459422609c9088a1ab0ec478450d380ea3ce27a0c0d51e8143461a483c8a19f17641154f119e220bea866c54b20c5432e38281aea1930e441e450a18a9a4282863c49d0245431616e90c38d2242a23d8c49d0c9603ac24444c38f62130a859c46721654306317862d0b7542fe3438eeaa17b0e8c37850bb8e1612642c550798e1a41e285cc3850d221b9a84cc397018a07a40a48155010e3e1484c50b78c8e19ca85ac0c32169196613980eb0cb20ee416050b5817a00c2859c0e1015d42c63be8818a15f0ca47c986f0a15b1c2c83f50ab82be134a854c38520e21b9a853c7750eb142962ed83f8a14717fc11d50a18ac6161624c8584a13b0e5c84e509f895604da84ec54d1ad1426e1a683c4a13303140f4829b052a055484bc5d9045d42561c585490c4a1ba2849c38f20cd424625384f6a11f08d43788f93064d423624e8124a11710442dd50898d0e0c42843c235064d421606281e8a1071c34840c34d013d41fe24d858aa0fb057c18845898a9a162283dc70d079541e61a4809e8b131c442c45077875e1bc483acedd03f541ce09e81e0a0e33c4417e506f862a41b61b58296a0d7059476850698efa2092833c3b10795419635686f08e1f1c3c83050638ac2161a830c54b0b0d417e2fc823aa0bb1d1c0db505b8086026a3dac7b5104935a606281ee8e8f1d343a34d4b89a6133c032c04f1029015e026822880ab015402b806500c6352202bc0551ad201846a5405580aa015c02c8df29e3306cc25e803d1e320fa282cc5d320af010c1164ff188963fc282ac5d10f813ba60378ee8942b130450a42b980e20ae2829c049045941462ee822aa087177c821503f809a40fa33fc67f05cd413e02685dd061608ba826c04b07ed412e2ef904980a20ff213ec62104f9411e097830502dd4116183822ea08701441fd5041851a0dd2222c5d10889) (ReplayFast.packedGroup 6 0x15c4619c0e91dcd30a62be8c0d9ea61bc2602c5011ded1bee2b983bb0df52ff634f90aa97f73d7c2bf4a1f8c8e034a474c39320da0c3a3e8c54903c51bde32986bb0ded1ebe3a9881b0dd11d7e35e86d88e731af437b473780e23e5a398c38b03c51cbe1da8bc08e2f0ee432486f88d631a5c2dd45cd8d763f4a2d6c3bb0ae6034c37d86411fa50d460a78f84865b0eec663432b865a0d4419545998b863c947e5453988921f3a266c04f0999112e225899e8a5f01a409781bf0339149e0bb8c78861300947bf423783621d7a0d2c1a5123a04fc49941a5828a050448b40858f6e1ba201accaf00672ff401988e9010a0184106807917fa00cc0428061041a23a40388034810b099c65f4035806614e4297848d0c3a2ff41b6853511d217fc11b901904ce09646918c5b1902332c1e98059020a1764030820d1892009400a803501423ddc1178305060e31cc34281a502523fe415080dd0e6e1ce438b879d0e62166461480851a2208fe20c8f44846f099c62641dd8696066a030c04900c1002e0058184806700cc60240618bb20a4c116403380c232340358033041a08dc39740618066092c64940338a5e14d401981a3038a070c0ee8061042e3cfc5fd84f91f920c243e3823f18f2327c6538c5f193232dc0318c32861302442d684c880c300cc0e1852f0a6a01845fc8c0d1fe101865fc81dd0612149c03080328a4f044c10640618d9a070c0e281a31f3e31e46468c9f194e317c64c8cb700c2107461943098a7214bc5fc866709090776033806b00da2fe4297853903b908de14986b083bb173424640338066076c0ec8c7900d2065a019c033007e1f42019c527186e30ec50f852702ea14bc29a809b012a00cc08981dd2256112c27b8309186a090c11b41dd8a72076c29781dd042e1eba61dca1f0a4e30dc04d8bfb042e44d261bc5390a5e3db250fc5270a7214bc2ec822d05263db410645278a4e0464106806b0cce2fe2293c3e502ea14bc2938535013a0254229844900d613dc18484d1186a093c6888c731a46287c6984c358a6a149c268852f02ea13dc6708cdb19ae318c50fc4e1097a06a450f4c298842100a3e7c1190f9d308e06a8484983f41141178c1d860a134a608c55f03f5207e3058f13053d1f463e8881f182130662a4838b0dd1305677083c09823083403985390a5e120c106807100ce301433388e88fa3207c3e886671822083460a8c0504ce32aa60ac3e500da08fa608c37106ce0b0462a8c35196632ac12788a3191a404c64f47d1903e1f425fcccab049e3232474c24d04ce339240fc65d19751f4629c852f0911173601180250be617320a3c7d1028d08fe40f823f083e10d468f481f9a0e34442148d0c847f08fc69143e58bae011422783f8841b0f944748043103e0832474c20d049e16b42648c8c847f1074698420d982a32aa019c20d047e00ca40fc25b19111ebe01883db090900ce60a83e5041a085c0ed81dd006634bc5fc83db0062010c12d8e0c80670f9410682170a72076c29781dd0066010c3d7403387ca083460a803306e20d7c1b3829517f23ca41608c1d01d630623d7c03108b30f6c241403384fe1ac4608821717f623a4019843118920a1c6654033842e2fec47481db03ba116440f83db006200cc60e810f050e1ebc6654c1da26230da60acfc90419304662382871c1923a64748c408e5f322412b8c92841b0834397912b17fb199465d481f8a7214bc293853518860a1c40f4bfb83b607741ec8045006123ee2db863091d30a1c662472f87ca07740ed8215008600c47a58c990a4e14d4646824f049632ac649903f09a2329c62f84bd11f51ac6021913888b30ffc5fc43e5841a307461d8bfd07ca196c5fc43e583b6075c0ee81d91892308c6978d23006a2fec21383d300b21ac41438ccb042a3d2c22c8d1114fa23a447580b50062013463983e50e5e02140d181a5187d0f96791871702760f92358cc49184634bc6918bfb00b2109c01a81db03ae077412c8ccb042a3d2c22c8d1114fa2c8c4758031009a088c6398b89027a051404286b107c92ff67908bfc981b1b3427c4bfd98a6303462885f7041a0f6c1b881db06ce149c29a81dd049644cc60882151e9640fc60a8bfd09a2307c25e85cd057a30a41558b608b9b17341b685350c3a16ec36986cd0d09314e6288c3b03b6149c29a81dd17f60934131913319a63d2c81f8cd709a2318c67084bd024a2682628cc1d184609346724c4d84c633f261fcfbd190130ee60e8cab0cce0832619c4bd0e3d30761338c0497f704440858c4697f314e42978482914702840808e148fdb013c7d4472383b6075c026816a8b630f641ed845a8613076c0eb85270a6a05ac18481688b5b076c0ee85b089af16b4318422b8bba08aa106ccaf11460d7c1b8829b041a1c8c26b87ed17f2023c5fd4c19821e25725fdc28b12ba0b3c3258af697f314d429380450082134426b828b17f62c8c5958c1918e22fe42178c6b08de31ba60cc4bd194d2fee0228c9897f3107459147ed91460834391835f06e20a6c26b87ed051611d45fd8101023625723f6c28b06be0dc414d8c1d021e1fb226bcbf9008a010c0208c4d186e096c62484d70d9e314a26bcc33186e31041af852706da14d4628831509ae3062391cc35041a228c3918c3b187e31f4133847518b531f61338c7d1a22))) (q (q (ReplayFast.packedGroup 6 0xc3c2ec90d2836f1d643a481b6a3fb01bc0cb4353874a20743b883530ef147ee0a98310a3d30ed48f450e3876a1c2487151f98c2a1b7a777ceef1dd547de1d98ee6a3eb1a7434b8ceea3e7404c2434ed987663b628f8c3ab075a2bba8f7c49522dd47b618c8778a3d714cc29284d0a3d31c2437e51d5a34e47546a947479dfa0f021e7c4a50aba0f3a0dec747037947862a391e0a3cf3e7400a8f8aa3cb06343e151e38a8e0df48f0c13f03c1477e32b84c905750c061b58301052d408e16c9022a3870e4c17f91c2a3bb0ff4825804b052946561c982232329467e1c98223233d476e00e802f02d50f261d983c8a3b314ac8ebc0bf015d4756133824d1d1947168e28758a3a71a7c1fe51a5a0f246928e8cfa10f85473e1c58ef0a39b102424351cb895a1ae434b90eea39343048e3d0ab0b753b761d7855f1dba43728e2c7490375470e1478374a3833d740378ee6a37f0e4c0b080c703d146f604a91b9237701040f451b9807e02528dbcc1304ca30928dac51f0a461232406c80d091946ce7b28f9d053546c62038569090546be01f8096a0ef15a483b51819f2646028d6c82118b546ae259853aa35315741d78c5b03023b7212ed1a904ba094470251a99aa209146a751a7a34e094c1288d5ca34f38841348d50a0bb0e2c82e8ef0a34b0b645e551a3827207328d0c5711f420824244818d10193a3e7478d7104ba39e28b6c5711eba45b4773519f807e0a528cec6a30de9466e0378f64a33301ac264432fa14e0cba8cbc2731e6d337e3178cde9e6f0edc79b5195818e0a5277bc5051ded464e0bb8328a32305d47ae518fa146461a8c6c55f1ec1462e40784f6a3133fe48098f4d00ea13ea8c3d01321c2121a8c2c7010df9460e1ce833b078146060bd86ad065545fe7a98d60a2fb0d1419c8a00a2f70dac18a517986fe1b9a37fc6470dfd146e28d86f09e6f192c79b51778d4631aa8bac36305c21bbe7d08ee68c8b05d4322435386a61bba8b9c56900f145c634f815f06251ac68a486b1062545be30a845ca2db06247d045ad81a618ec2d6427b84f642aa83bd07709ed45ae3518dd48dfb191c37e5169809613428b3c06700de07228b2cd69104d458e2038486a2c33c8427d515f8322103c27d4edd9dba07e284fc15f05c2427a8aec21b213145461d191509e8343747a08c1098a7063c629515b9e1a1f4229ec53d1dd94566372827706e9455e1c982250d3a0c3a8aac63309113f2e2af8fcaa2a718cc33851519022206c8a7cc551ad1453630a86daa0230634808514b80ce02628a4c2250d3a0c4a84fc189213d3e8607a8fa08dfb15bc37e5147894e3caa8a2c5490dd10d4e1a982af064d450e1d581faa2833b8c3744ffb81ee3fea89dc549071644ec0f046138c2603ce34e86da81db03cc076513f8446056c1894d2f81b60eac697513d846a386a89dcf0d1dd544e61118f8aa26b318c3ab5131829e0584018512f80ea3cf2705c36b06ba0dc470549cf944a06044e7512d86d60d7418740ed81da00c2895c14b006133361ee8ccca24f41cc1b5835d21a543d65008bbb02f22b22877c2e30d09434e1878311009a08b27acc2e30d2e3d6285cc549150d3d4635e8f50a1571194311509985c200c23d7c3890a921ebc68650898e9a343283bc531090541ce15e9065058141ae025845ea08b3b4482281ee9c173c147058374a0070e7c801506580e21322822c047019940c61ca902f83de3b440238f98a0470b3c5ad5019892a191c30a87010ce9287e3808a1ea0070e745a74fd985c60dd27e9c3d907b611527e5c0db03f507d60c081f49a0f341c18a445987ba11627cfc22505313dfe60a8f609edb012c1fe4f5b804e06727a9c06b1e993ca617f83749e4b15cc1dd86fe9e2719542dd4c798a9e31e270ac701035d374e1ce8efe9ad31e2c1e04d3182721a1c26a4d2f8aba07ea691c175039532661ca8c989a3f06042ae81f89a33057c26a4d1180ee00c2686c5492201341e1b5829c99fb1a247e64cef8c7a190c2dd4ce9872a3b42672c40708a933862b4848899bf0e4c1128273052d191620384fa8c7f18fc32285ba99b7312484c45998882166211bc437046d02b60eb80ac99af0dfc8934cd38bb60fd2626c54f189930162aa8c04999712bc87a4cc7894e43ba662c1011ba532fe2af90768e5b0e0c8394405884e1cb2031c063080900f601e902e85bf084c16f471d84261c723b2c2130ec909c6108827088c70f54231476987aa1da23b5c3d50ed531ae2af8c6a98b70ea462d47d187161f4237bc56f0ded14e603685389977151485c4caf886e3f2a50ac03d142932ae0e090d2993f0e5c6b44c998a9e41aa2f6c5ed055a185c31c4c93872207b2629c57118a513362ed84cc933f014481147c788a2267a03cc0790f8d08c6028823099030ebc76f881d190132361d991189903157c63581f90d4605d427c4c7d9e8a400c14a4c799da207bc0538f3098e7058c0f84c718abe204476f881d03f631be15690dc98d70ebc3784c63871615243a68ee303c242247754c5f8a8a04fc1c581e098b7156c8324c558abe3b7c40e81f9063e1bc2629c3b701f20822628c5570af931360b2869f09a5312606290d8988f1c247ad4c438aaa150c2be4c418c921c0406943cf879e07e261fc39503d9051e0508039028d30ee2ae817903f130de074811c986b) (ReplayFast.packedGroup 6 0x4c26020912b01354c1e0208314a60b0cc41e052dba5864b6a6cec105020234fa086c39305320a5c13991e6820f043408181071b394c0e0c0910a820f03fc6ac41038206041c69f530180da010c04c47558eaa07e2086cdbd1b2604346a1510b8ab2442c0fc52ff816e28d2794c04322950c0e1818f28a5fb2c2c4c1911514c94bee0e48305039d4be64cf929d08bd4b9e0ad814b1f413a2674492e7049209846b552e79ac609547394e899d1236341238e9a9a0f0e4c025804f1a0d2a5654a92e6a5ef4bdc6ce810b1ab14bde08781111a7d00ae2dd921900554b3e96782d925a545ee7c78299052e011c8bd52f5873a335a979c18f09ed4b4e88692d2a5cb11542eb863095e74b9457952f19e8a0c1c26a52ef9c3e38b41298e56a5db0e540eb92eb9e0a426684c83749c470ab41548e22a5d31e042bf52e795362aac165894895e74adc57982d512d14b9616c8954a5c70dfc1e052e180de019c0e652df8b92443496ec3ab074e2d124a1c94305b24b724a1c943059a252296ec2cf15554b6e55582c715354b1e16892c6952b4b6c54a82d112814b6e16482d712853d1e7a3845ea5b315641d092d78afe1d540fd52d595360b544a452d385a62502968cd5b04ce395a967cacf0b920e9c5d052cd86722aa257acaf50a262742965cc1503f54b261d585c8a58f12445ae5087874a421a962c49d018a0492961c2cd25830b4c54a510d8ab20e8488652bf8a62123295ec7810a2d255616682d312a94aee287899aa5730b4416b89d0a40f13cc90391209eb7007c7ad52b7859e0b1c4ad52b58a9e327a959c0e9223505c6010801502e148c634a9230a5630e8c1d08aeea55f03a43ec52ad8536013484b52ab9e5e074291bc2dd027a0be49548247036d0be616e8383027a463491b82f8a5530ebc0bb92a8a4fb0cc404f514587161d3477187d1228a02c493e4c338ae20ecc61952a9a42a4632953c2dd24854a967d6805703d14a8e0ac81f0a1eb273c87a5285874e4a12663c54f198d487e2a781ee80574a0401585ba826704cc1ba51fd8d0247f24e7d21f139d4a86063929f82aa07a294ec04301291a06013802101f500ae184802b01f511d623f847508a904ce09982e78d020b9a853c2dd074e429a908c3a90d5a48447c99086838f3d347a98075038d4a6e2908fb6a0fb1a7c83e529983023e5294bc19100ce073a94ac36320a531ce2a78397018e31ca949c2351ea6389a948c3a924213f2e1d68fca951b04f4546513d866a44f2947c56d1f8106de1d4855f02ee06dc0fc4d9b9b363eb4703451b8ad232021a9c81d0a360d4a03dc41300f541c61bf86e88edb41c43b6528d8d7212b427a528b8d721afc86052898a9e3e6a943c2a3064947967d091e500614a163ac877523254a0e1d383af177d490e13783810ecd378e1c88de2a3270b7419b91928edb0e1437542fd8eae1db417e4efb8cfa1a823c3cefb0ddd0c9e16e839d247e1e1c1934ef1a4863bc278ac3831e2a151a940c029004603ea93fc337065149f63128298a4f71cb41d282dd0ea149e61c1813d0e9e1cb2341c683095e0b9a925c3b1071e492a770c3af1dc10bee16e82faa4ef192c337500d8a3e40328b2c3a322c9025e2248096896312c434252759b36043c715512585ba4492939d26b0de544961999124a4e31b8c17283749e833b7c40e8f40a1531a442a28141215148462ad9210830f189434386ea8307061c0038182a4df19dc23a866ea48f3bc47758139248d2a360a08a8c9e1b151c7868cbaa4d70e2c935526d86821d1c396526b9042209c934c2b51ad1426e1d9909a9e2b051478a5267807e032a932c17b1f29498e1ce83a3177d0a161428778a4c305146ca525f8aba2fda92ec5f70b75491e3438ee4856b0e2c92340ab856a02aa7cac3a90d5a3e5462d525b852a49662ec924ca4af09cc7819255852e494e02492518ba608ba927c6951f114936021822ea49709cc78588210eae3d02924c13d20b9491e3a68ee31de2491617a8eeaa4870bdc77545478706151c0a281e0a18715240a290c2a4831e1491fc39d07813c2e1c585490e9a3b8c7854f41875e3d0291ec04102d1347e1d38d1e9e171f4478586e8a47717d4360502980a240a23a7c74f0ede0be2853c1810aba0ca485381f8a4730ec41e352378ede1d6291ad23516fa0cfc5d35235866a0ce45c24f159e2a0bf2919c01900420252918c69b0b7548be014801b019548b61ef83d9099d48ae024804706193c4e3278f12a453007c00a80cca44f157c1d781f898ab0ebc62a4c11875e3042912d21300860c32911c15720a64362770c3c11dc246328bed17d174e0cf450645cf8ba6173c1895221880e462e2b4918aa43f05ec0bb8aeaa43b18cc06a82bea1bf437c15f5165a2ca1bca90dc27921b5486610c82170579485e2328f9aa42b429c1925075a1ba0ebc2af9074a4270c34904822ca4231ab437a520fa3be01d415d43218752157c635832103f13f663718fd8a41b011c0248312a3bf477c16050459aba35441248d4e84fb148c2339044815702ac13e4ef9895e14ea377c5711df21bba905c21504360c3a845c489090e119484549059f3207a2480c901120a00c2901c69f0a9e480a829d20920a60c32904c30d0bba0c42903c467091945d62b89174a40b01dc0ce520382ca3b921abc75b06ad48061428766a3ff)) (q (ReplayFast.packedGroup 6 0xbc1858c990ce207741c9884525e23dc415990e1052a31f4078902d019521161c986d50d961a7c8f7845f0b620fbc03984091f163d9414a821505fe3e2486041dd8daa19c4017830b09ae23ec8328af30d3247bc22f85b107de101c7fd81dd0e2712ac389430b805e326407780f90e1a1a7c18584950cd24bc457982991faa41ba185c0f9005e1c3436a86cb0d3e03d4077857108b24384579830b0d334bc47b8430b8ce2117c18583ef22ba3e248608607842a3dc22dcc081037512ce17186988617102430341f788723aaa0ccd2bb124500be0fb802f033208141a58393039e07448cd815702b63e2c14a830186161b6c80b91d4840b0d2c1c98665039e07440378157206e46ca0ccc02f069607dc077819901f235620ccc571069619ac367866508b24b54474402f8e1a07dc2598701130a08140cc884508e619a4238839325a24c7407b80f104e640dc14b81d7005e0c041858ce90a4a0dd415b91d4805f46fc36d932d07be16e401785af0d82065c27b4845833219c4312803509662614386820503ee15043808845235603dc07891d504be46dc15b84c90b5e3db20ccc70d040a26140fb84b30e0219ac36486cf0cca23a411181990a8240dc422c0d50ec34c742ed419981aa15042ed931d01ee03c4996802f08b215a40cc88451ca638ac3b08de6908b4cdc4224205930a03e4102866b1ab1393679e91d4840b03e42b8898503ee11641028d59a1c24752102c0f501de183436486cf0cca23a4111932d0409261638681f70966035438083310d961b4436a9339130a123c239866908e215046ac903725ba47f47264d5981aa4b446ac80f700de39364a184fb25b2282a6acc39301aa3d9414b830519d2148427a8a0b25b20b6499549858ce218947a485410bb6261499b8e531ca2393c6ac8e4d268238da99cc6d50e1a12cc07c92d1263b25ac289850d124e0b3c4f351b7a36e098c1338cfea0830e4c17f830519d207a42929040a5f744c476845db8bb6392a96ac2150446404497d5037872603c41399037052e0124065515786fa078a86bc219052d241629f8bc683ef1c3406a870103ee123c239847108d6150499e8839920a20be96a82d9263907de0fb882f0cca0d2c0e8815b21ae097a417c4b303ee0d2c2a0870d01aa1c0433886cf268a073c0e892f7025e056c57980f922ae211c7fd883905a620ba423c83b0a1a211a967ce4d1c3a09546ac51ab842a097a818c7bf0d6526164c285130a1a249a4e0c70d15e524162ac92d90afe1f248848bcc8bb74ce42ed47198a1e2f6a0fbc5410e1a12cc06a89050e32123c3358471267a4b3c4e092d5141607dc0ba84fb0d7e41948ea4719896624142a0870d01aa1c0499f90310ce2097c03092f723561c62818c70d0a8203543679031268a4bdc8d55345a41a3e628d5c95d05a64506490850f132540c672593390e3124162a0870d096603543658905091e11c499e92cf13824b5450581f702ea13ea4e0d2d913824caa494c5071251241636a86cb06621c34259933f01aa19c431284d720ca4cd457980f722820e5481893431e723ef448251418a82033c97b91ab265626141c591410a260e8449053438a42147c2c684f9082d4d062f58598a67f1c3499ec0f915e54b4e2c681f0a38f183430886cf0cca434c10d836b238d455e8ab85570afa1f2476f92d2a06b12bc81a533ba67629041688a3aa6770b5c1658a4e8bb725342ed89a6a673124456c85db17c14b4e4a68c11134d1c668ab92d3159e176e1d785c887eb3d141fa87190bb60c4a753cea704c609946c64ea79aea099c753533789222f6c2878a109e8f3d1c1fb53359c3e093c72b4a0b941628242848bce9417143c2808a0aa6671edc373532f92c625cc16489969ae7150c29f8a82896712cc8f74d0780a2341a6a0cd41021e35ca180c3930601455e4a9910d132d08161c980ef22ba455c188816b096208140b58365005a4722995c9190a1e253a4d7c9af0a1224aa8d5c93d0a1e245a614c55718513d1e1ca8161009607a2259d32b08fa11e424a85750c2a19c431280351e8e101c24a80190c2a117c2eb855123560d841c984b30a7546ae00c855123560144027932f26631b4418a532f8032013c0288551061a46ae1b782e323554cb61ca915d06220c3c10a9130a6574cac24a86151e8f3d1c3384d6ba65a35ac1218d62a65b09641268e72a65705841ca84950c2a19c422f85b303d14ca61bf91369fff3ffc27a52f5816e21b20fbc5590e5607da4e0d2d905ae27042898a9c930b261497a898ea64f48ac068471385c21c4a47dc5ab11f54c962ec9056a28315640fd91410ead40d6170903489af169426b53239ab6093470f532185320a5c7c7836b24554c667a29318a5e30c14978531f820a04246ac52dd8a2e1f2476f80d5128615640fd83a125b94c764a082d325a91a6634c8f88a637267c98cc4d10616133a98bc5d50c614c5622c845f0812131c8e4869906212d4e00b801501f525ae4b582d9059e2d4a4b5c98f059a25aa96fc56f1e4a0eec7f98f5c955b356c71c8e1f1c96396c96f843305562ab2989c18b03954c460e881cf02960682987c36306b24892895c04722553ad675a8ec5085a361a986ce571ab6095470f506f872641ba985c01b01a1426672b85e71c853db61c9828f044642622d9c5d71ed912ce31885b30965) (ReplayFast.packedGroup 6 0x26bc423856921151bbe29492be898f1d542bf42c18c0a16ea13ecb0b23522c720b3c5590e961d3476f87cb02a707ec084857e821b1c343b085b10056043464c827d02a6125406792d1173e211425389a9236a4c6412f41538b62043413e869f0056121c8068e091d4e0b04269815302ce133c1ed8c992632033c1fc912d020e16ac86d90f910890b0601584870b6209f420592f904bd09f6086869f0b6200ac335900d1c124c6c89686ef05822702086c70d0b6200ac380810d091e125433583f5098e066413e80cf173f36746a1810b1b2509f61fa84c7033215041ca827d135212342a985690afe282c3e487cb103a3b8c8bc86870db61a8c85e82d713ba144c59449a99e424752263cd5b1b7e395c71c810508722662086c5b10056131c08689a91d4e06640678106935f01e48ea49a98056121c1ed8e090e1a16c45cf835906ba0b04579410d8b621854086845e898f16c40158e09090e0f6c1ca8b9f0e0226bc4d48605098e4bba5cfc6c90d9e43bc8e349afa01a0e540f78ce9008e121c8e6861508be101c1fe84cd0b4e1b0436d49a9a01a07bc243827d2452267667084168b631c343b0802f0e1a0d2c36a83310b62123c24a854125a220bc2ac857f0f921f4c76f878b2652281c2898f61173d211642289230a1226724c2c70d0b621d863258af28b631c3401589ae898f4b3c99b8199833211ee289850d142d0f7680b84f482cb4c7c6a181111b7900be0b2847b0cba198c32f802b005e0f7434f84c70f7a23a44c29007101e4c62263c69f0cba079e0f392f11f110f760b2864b0cbe1d84015847b02ca00bc1c9865d00aa18f432186630cbe15c436886cb098e203c2428f6d21de0f747a385ba898f0f6c015816506961b2c368847b005e0e4c32e80550cbe15c47b68f4719de0b8c8e584b1240a080a017c3930cba0154331865f0ae207648f7845f081616c423b91f5005e23a41128cef0dc60b8c18884c706a100be1c9865d00aa47d4365835107da00bc67743519a0e0e4c82585af052e0d4483747c1a632393a2d9cf4721ad0596015847b0b6615c466683931e9a3f544d487c10d3e1ef433488e900aa11f4111815f02ca3b9c3e18365240e0a6c7ad81dc93533d3423d802b0ae23f548cb85b30e1a33341c983f520da19a402a8f47224e123429891291d4e25ac2868507179e0b644d45129a39613d435f8eaaa24f11ec01585711faa3d348cb9036a1af472c2088eaa9e8f1a747a3506da32e121c81bd01323a93f5666683930cd6183430886c90d9e199424480550a623e2e8778eaa9e9b00ac23d85b30da23d343e092f10cd216bc7c4c16520dd3d361a586d508f6465c01585b30e1a15c463e8f4d00ea080a7b6cd0707ed3d1e11285e09d5716ec13b91c898fb4c7498646b1a63a3a222d9c571199a12548e6861523de122422f8407081614c423285b30ce2394415945b38d3e31f466242b38c5e0e4c2d9904b07fa0acc02786b09ca318bc1c986d10d9643bc860821504360864159831523ba05949174e4f87264c826acc07523a926162b889849a23169420b47c18ae2333434f8489090e14c42918467198a133c0b381530f821f0c2d58d10998b14c429184d298fb057c0a9819d0f8526be86f8af2930b3fcc1014951a5d22092494cc0d0afd205616882d715fd1e1e23384848ec3428c8ea46ef86c60d64187448182ae074223dc02b0ae247dc01b41ff9c72367c6df8e571ab6396421c8cc4806f3cb45794027804e0064066402f85c63e22015c02f005600dc64c847f0cc6197c22e82b923aa1a7c32e81e7a5e216ba01bc70d005600dc2394055842a435a01bc02f0056120423f847b0c96198c32f865d0e020d2c36882b923de01540f3868116a647f40b5803720dd079e2ba81e6806f410c01b41e783b2176c2d7855106ca0dcc10c82230f0d015606a85410ec23d1c0f381ff006f015498e8e391cae392c7218d5b0dde00dc218858e8ddf392c0888d5a83cf46fc0eb839320820a5c14c906f06e608640a781e70ddd176e1c9829722720a6a2d7c39322f511ce32f80f8821b412c12f40f985724752017c02b0c962702015c02f08e600ac33480f9193240da07cc473005604343358669072603e48d9807123a911f64748f4509a900ae017810d0d3e32640158205a41a3e2a015c02f021a11cc10280f901ee326481b86650f7a1a8c3ea85410c4a00d43168cdf04e61a7c1c980d50e020acc97b8295044600ac40a85db09aa16bc0a985692516065c894402b87261174015847908fa0d8c1b49314840b00bc08682050cca1ef439b91d4840b11cc017870d01f232645a9839301aa1c0433891b30c2a081400f806f00e641dc4b580cb0a82176c97b88458a2624a241cc52d0a6e120a239c0f901aa1c04422848f08e611c4235870d0a8220e2422c02f021a270407b869f12a2402c26b8845099217647b849518d3e18343088845a24e0d8c1ac90d28b5f26bc65f89190a12254222cc56908b103e6086802f0ae203e407a869f267e21142d784590cd63932422c393108a0c3c189821b02ce45d2422c39301ea03bc10a82231f4245748fd430b892229f2159c21504320a520eec0cb044641b4915410d8e1a0432015c45d0b6201cc2048f651fb200aa086c02f0e020c2c64c80d503ba123c24a84730cd211c4235854125e2043441c41dd8daa)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc1d3910a8f6f15242bc87b71dd5211e1a6870d23f1211600b801501224aaa35ad1cf0d6a07e23fac2dd24c91be62ab837f074615fc3e487cb0fa62074771878b217a1b9c1e086a30d0e0cc436d44c387721be2239c3791265105665d8691098508f61c181e0847701c47a741fd875e07f20a5c99d090d03e61d68c28805700ac24e823b01f2052c38686d5047a192c8518473018a431c23f8c9908ba1054986423d81f21b54368802b093a08ec3388473018a030405d806111f6048c072823c882b105423e41f5874e07d2391c391079119462a090b88b6b0e0c89144b181e2486a1b8c2e5096109ee328827a86bf0dc401a862506be0a6a2c7c55f2211133620d858e852701bc3fa423d8b6a0e54898915d062908ee11d802b093a1c3409280f90e0208f407480eb077a133432f82b905251336380802b093a03e4386823b047a03ac07483bd024a1b548c3829288fb11f45e1850f140911f6289850d1411105616682d315e90f7e1d48b4486db0df4266423b81f200ac24e812301d6438436a80e1024a08ec7b8435184b6090c74b42939ee22fe41468303180e099c656423b8092034207cc02b093a3e0407c865f0c86192c726416b81d2048a07cc02b01f24b1407c802b093a052c3868125017a030c38083930526199411d86110d921b3c306861500aa03a407580e511d23cf41469323215605ac23e831106c60db41b78f3b22ba105483b835082d70a3405e80c3093a0e4c1de8f3926860f7c0b591db0e4649c4755429381f200ac24e81250ce20a4c12f4755873e31c207cc7550cbe00ac24e80f9024520362ab8f550af91f061d1839f073a2d423aac02b093a048c07080e5024a1f041ed880d072a0304996915d0d9e19c43aa9052901b00ac24e812301c2049442286651019211633886cf241a03423e0c02b093a049424380e101ca1f04332858d11f6203467491310b6b16a42da8630901b0344024825e8f831c348f7802b093a049424380e101ca03ac07480d5029619c430886cf1e9e483411683131e7241dc90680d107f23264996854106a22ab23aac8fb22624c9a358cd79086236321efd31907be3c1a34cc3890dcd16be1c381e282970d2c0a54473a11a00aa0a5c23d08e6052a26bcac118b62b5a042c0850af908f6863802a829700ac26b849d0296199411e823a86a316bc479850111dd08f607080e501d20e4c02a834b024a07441a89310829700ac26b834b093a048c07580e501c204940e880c3029608f48ea45b182b6088c186441587b64bac7ec84150611135e1a5802b093a16c433284d7024603ac0728e4c8c5b0d2c8b845b3803e005406845b1869600ac24e86710d9e049409181d1014e48347f445af8a0e143448544cd8e8e078a22cc14b20690d4622c912a8603155c2ac855515d90bfe2a0857c8567036c96441ff8aae15644a941e798c61f441b58eda83bb0e847ba410d855a3042017c0db228500ae38681e7005e197c32586430056073c89791d48057079c086802f0cbe0e4c32e80550c96198c015816503ba07fc40690070332211434f91cb11d248b41128cee83ff192c81b41dd9ab6392c72b930d087e404c8f7896a805f079c0868393005608ec017866903ba07440e7815b02ae0c047c741dd821a0e4c017866900aa1254015823b03ce3a9c0ee8199108a32643de856923961afc7278ccd044a3aaa0eecea7173e07748da86ef03fe32643e041ff872601541fa8f47099a211a0eec39300aa0f6c0ff8c990f7a393c0ee8601044a007c86b841683ff0f6c1c9805507ea16cc4d7402f83ce0434380802b047600bc24386710c5e07fc15981d102b60ff422f92d10eaa472c4d742b38e0200ac017810d03ce08ec33881ff090e05941598ea683ff19c431280351c1240341c9869f09a6133c905806503fe437c1de42b3821a18b41ed81e703321024159845e84770e4c33586650ec2382402a83db0bee184436486cf1f15079e1a5802b03ce198c0b282ff101e190c3258761101a1b2c11d930d1fca21120f3c70d021a0e4c17f802b090e19a402a8761101a0d441a586d10b5e079c11284cd130a4b4217fc34b0e1a00ac2d8866302ca192c32e86d5021a0bfc3689013261a079c0cc42ff8b62198c017810d0726197402a864b0daa0f6c380840b08be1b443658d0720260ef47b88bf9044a0bfc6778fd909623e122d8c34b0b621b54086802b0e1a1b4479082bf0d3219a40f38c7c8d33059499a8699033116c636a83db021a00ac24a840908be3824728867086a300ac64c8351101a1d841a586b1005e0d2c386802b06a21d8464c810d101a1c048da86ef0b6233a465592d1041a26160cc884785b2282a3b0c66b0ec1203624a845d0ec3197c2434351821a3264017802b0e021c3436a834b0da23c841a885b10d63198c0b2819925a116c664c81d7057e0ef482086b086a30f6c64c8495081616c422f865d06a116c61ed91bf19320e4c24a840b201a07bc67480bf226216ac02a83fd0cca117a266c6ef0ad23334894420d8ad213da0ffc48707b60e4c8e6845f21820b8c7ec828f061a1334896410d821a16c40e88157130a033c3ea849507ea19ac33486630296056c0e7802f005615d45cf81ff108e154410687610ad20644666880c8ec3073c6ac9310841b0f6c03b89af0062083486d837308d91d5624383db02ca) (ReplayFast.packedGroup 6 0x1ee47918f7309fa00047e347bf8a5a0ffc29984f50f7e1f3a3fdc24f19e51f3e021802517c61fec28a47bf80d217be1278c7a89c314b41ff8ca90a6613d42f38525099e010c012821502ea1384265879f0f7e17bc25d902112161f3c5da81770042474457345ef9a36336433c83230bdd183e65485e70a661494267802500d63f3c30784cb0f3e1efc3e784bb097e346c63486790bde0c7c8cc8cf70b4a049a3e7c4e10a5a0ffc29984f50086009481087fb17c5183e29683ff195214cc29284cf173e3f3c27a806b008600941b983690c1e1ccc6438c7f09be12ec5f187cf0ff7068c25080948f9f137c78b871e8e6701ac80f811723be3d4a307cfcf022a1b6a2fcc26519ed16a60d6902087cb1e4450a43e380860c140e2923302dd0f862e1860b0fc23c8c1f1423f935e312a02ec05d19b1083e673825119fd049e026903c822b185409381150cd618342e980250dca1b8c1b08369042a16ec1f0883d24a601fc42d834b078e0b6446d411586e6083c3308369022a0f842fc82bd047e049a1f0c5d30dca0dcc3718361042a16ec333801d053608b211fc23b049a323a093c667047e049c613423f87fe14dc296845320b219840e38f290919083e29683ff0cc2083a0e3c37306c2071a093cc170b8e049c11f8c2d0d9230ba11fcc2b182e174c1ff80250dca1b8c29685250a66085435184cf184213d425d84df17c6242c30785ba824f305c012904f17fe308436986c5182630b426f8f18804b009411f8ca1180e10ac6544025847e010c01292512052049c6388d24838f046414d4127847e0094814804324a2049c20f8cac824f31c4689405d84a633da012c05d00ce14b411f8537090a08fc20c837306c2049c04e81191942009420f8c9b133e0f9414d4025847e017403380250a5a1b9429b86e3042a071c656412780ba019c2968025047e1b9429b86e3042a049c1f08d25038f174c0e385ba87c3017411f806b19ba094c1f0412780ba01ac093842907c2094c67143e1847e1064292853318e2333482183cd1839083e29b848c824f0174033852d047e14dc0938cad038f17cc246412786d20dcc02e806700d60aec04380250dca1b8c10a85bb044a3c24579405d808608fc20c837306c201741ec85a9045a1c543e7829b18e2199c6998d25083a344a02ec419008602641b9853700ba1ccc3e78117015d017602184190136068c04c823f06e60d841b4836f0a66085401881270e661f3c08b83e105d24c2409b81c3244a477c14d81c707ca017467d824b19c501763fd8cdd188a31646848c6d041e01741e884bd028d1fee20e8cd9049633da399c4190086026c11f85250a661c548148bfd20851c5638a87331a42106c6964733885e107468e47159a12342c2118d0e87c30dcc1b08229045e176414d423f87c208fc64d44319ace08542ef82c101730934673400d8ff61ffc38a8733001a02e21f0c3e11af210d42184439849e303a218c2150582093c67143e19af210d421c83e1083210c46c2806d184136166c28043184136162d284710bb2105c6038d7d87b60dcc29b8361042a14e404d80af053600c422c82289af3359c6564d71841e0ba404d81a307a20dcc29b81170232317462580af00ba00c4984812718ea051c25e8d329acf08542e98caa85831b9437183db0581356626f84008df3150437c4d43809a411a655c6e50dc60f6c92e44319956343c2188d2c999b33ec2148cf8995710d421d8d0a98fb1afc27a4c7198e2107c2148d0e98e3348421a8d0898c71b94371821507b2177c2dd4c098b8a12ec1f14b9f8b86170468b4b798e1a0d2491c4af5872207a22f7c4df0bde1aca201c41b0b8e100c00083e684c3411413082551c092ab66288f5f247d27061c783ca93531e143c488ef8e9a3b8c3c087eb82e63baa2fac56707663d7226cc4d5094e0fac267851f21210fae034804109b10c762fa83eb002a132436489c107d60c7402286cd00a23a3c12882451acd0c761f589c10d9a1b1436487eb173e010402189a91e420c4c26a88ef155a31c420c842f1d963784745831d05e613045bc4aad84ae38324d4c8ef1d723aa42178ebc8fd70fac4e086c91352010c5568f210fd52ab61f589a9007e199c0218299003600744e086c9155a1fae12b87ea955b18442fa86610cce1b343648ff108e21ae415f849d08d216ec311836506ba0f1c57949a993821b244d48c0887d7184436483eb155a270457a8c099812318c7908c71086e093474e4c7184963a4a631cea9086e3af2604c9c10d9236141258f211ae12e7e5cf8d7d1b2210bc6c54b9f973e10f421b8eae973f3acc2198ec895eb10641fc89a9935236442108eb2935310742158d7c87d71b2455683eb1cbe107471f48ef91de3acc20d8ec891df0ffc21189a88fd723bc74543eb955a1b241f58e490a722bd21f5caad0d8a1b245cf8ea91d7a3b0c6d585cb085e12ec01d89a90cce198475f8ec11fde0fac3f54b9f9fae127455686c915eb397c71f842f1ca92b0624e8120955b184420c83f8835706ac2708514941317c47bd49c18d921b3471949af807630247f749a99d5e107475c499d9c0e386c1238d52930b140462149518e52160a18ecebd1fe63c84701831d1d3924a62ab895121791e5e09c84d482e305c487243eb8f2e0faa47dd14b091923ce2ab892891df3a1c20e8e8091d3)) (q (ReplayFast.packedGroup 6 0x45200ec00118c60074300848f041d007600e80fb00ba182400081158f7a40a201ec38b1dfe306200ec0fb003a00042ef85250a660f3401e40fba096000205cc6791f8e3e1c349405d803a000400184511959015e34f8310803b0074000805d2095007600e80010bbe085402b8c1b1ace03ea02bc01d0002015c21883e2803b0ffc24786e500020f6437185df035600046318115045a00742f980b8803b00741268ce719d633b40308263187a3354202903f18ca06c4671422d87fe123c11b8c24822b099c21c401d891e000463185df0a6e14b410a8115045a007461280fb090617fc21c40fb984a0b0421c401d8002267c312837306c20a6c247801d053e0004631902900a20f6429b852d06de14cc10a84850cae019c08980a701f602547a592e7202204da00ec01d053f000411fc4471e8908b6000848f18c6359c11b420f8bf620e208ac001091e412c02e8f45022a318c2ef8215041e359c2f9801c841f01f422e82c1041d0456001860900fa123c0008c630812117202ec0010bbe01442928533183d00f609384d2803b123c41c40039e8a000601e8f21000200f46b380b904aa323a000c01d091e009410a80010ba6359c41c86e50dc6000a000c0011942045411f805d19620f6c37286e3042a176416085bb0bfa08b202ec215053e34542ec82c100b90a7e01285e5003a170c30587e11e460a7c10a8cb100c2176416083e0847f04541ed801d004a1b941b986e306d2149429982151a6a309403085d918960b042dd8ce70bfa043c69b82bd05562d744b6840d0126092c6998b6313ca33fc28282b9099e2d8208ac115195a326c11f801d0c4a123c338864b202508fe00e85bf0c4a0f6c24780250dca1b8c2928533042a08b42fe85bb0bba093c6788ce3099e302425d81c70f26164c3f486770e1a18ac1698bc6838f071c604422d849e33b20e3cf230fc21f7208ac6250c6600742478670803b00040128ca3003a189408a8309038e34946898c250b8e14e411f8304838f359c60d845320b219840e3822d1a510c2608a8001061234941f386d51a550f9e00083e384c633e2184cd67022a32b2183c06920550c162378cb485731b8c182422d808618cc29b852d11f50456651801d0c4a00f408a804300da11249808117038e35f4688822c822b00f4133824f1e42303a02bc609236d00f60008ca0803b000400e8d270cd234aa00ec21507b6359c00e8d131a6a17641608ce7049a3094021806d08924c046b8822e803b0dcc1b4801d049e323a00ecf332025000608a80250dca1b8c10a83090002174c001c5f3007a16ea000c3090002015c001806118960c1c1f18c308007015c184801d00020ffc01283e71a6a312c0018c5d0572339c1268c250226115479440038b8e017c0848493099a1eb43d5800309163c8c7b98735080603742c982c70c550f9e184805700020ffc29b852d090a0f8e00083ff05720f84024824f04ce303c033811307c50f861278c3c860f0ffc29b852d1845015e184801d00020ffc01285370a5a0f9c18383e11a6a339c2e3879100ad0f8600e802507c10f9e00e8309004a197469e83e18bce170c40f403d8c2a23aa00ec00107fe0f84689801d007a345200ec01d06130ffc0008838803b0f9c31283e11a26174c37283730dc60d8410a85f30b760074116829b07c2344c2e982150dc61b942f985bb003a08bc11682b919b20c241b98525049a305c089929d1dda176a1f3c00107fe14dc7b143e1804a179c1f38c5707c21e843f1802504ca099c67b8c17079a2e7c30543e78bce00941328267049e33dc60b8cd900ce0f3479f8b9f1a36182c3ef8f730802137c68743e388aa02621f0c05f1ff90c1e15c8484846f17cc41c41ab9eee20e208ac0011945015e01d83e6807b196c41c40078c2a3f4a000cca9022a0ffc01286e30002116c0038d13184a016401e85dd209e47ac63a86a1046e06c425e8307039a1c7c67f8d3b04a2405c673403d822a001c6898001184a32a40128d39097632bc3c787951ee63d0c7e881ab1a76320c80b8ce704a233fc3658d3c800f00040038267182d001e00385e7022a32a41ff800108b61b8c01e8057060b1774827830723d61a8202bcca90002179c012805704ce30aa02bc4bb07c100f6609803d0b32340201ec025209e47ac01e8c66800f179c08a8ca907fe000422d802504d2094c60b8c0f000e413c8f58bff007b12f45ed4007982e0cc461584bb0b52300480b86da80030454000904f079a32b401e800704ca319a01ec11500020f342fc8cac800f009408a8ca900020f3465685e70f1a1e3c7b98007007a1b0c682403d9ab2340a003c025022a32a4021800120760ba4656878d0f1e3dcc3ca873d03663fb40038ffc800304546568ca90a6614942678043004a0dcc1b485e7173e000468b803d0996321402b8733049e33c202bc001060900f6012879b1e4600f463b8057060b09946804057824e0c141f185d9038e015a000c60f0002138427e86cb049e33d227ecca9004a179c1278cd519b212ec2d444e18c1e13846478253192913862f7804300d2070c80f8497013501761278cd88003183c65485330a4a133c2708001097612fc63f8c6900ba070c6a140018c1e138429683ff195214cc27a8525099e010c08a80250db61fec26f8be3000231fc250901e8003137c01287bf0f76) (ReplayFast.packedGroup 6 0x1854840809a8067086410d838f00aa00cc1ba4ca184b2090c6b747ff87f2134215cc70b057109a63ff826884c309848228e21048e384264ac3331929326e6919226992b45149204c8b893e176a381c703097931de3568c76911f0e841d1888e990f31ec65d4c85868648da641c38324d931fe27a84f70d4605d48574c7b90361e2c39e486b912a213409e886a850f0a2c1438e1298f3381c1218e1a913f4bd444f4c7785ba49fa63ac333214d31c60378077200d032e00f80150195305660a81f898db114c7a2862c98bb007c00a8c5c98d315143bd4c678a0e124428b4c6582f2142488547c381d21f0a631c3b701ce0802630d18b090e05d43198edc98bb159c5fe80e304053166284857c98af3b9c8e0899c989f15546124c4b895e064c27c4c458a12310a392c5570a7e1c9465d4c3d880e083261dc273017e03c486d4c398696072a06ec0dd0c71106e1be841b0e3d30c63a68ee3248d1fb626987ed099d30be76f8580985b0e8c615c3790a9249b2329c74d1dc6473c77a86e68c9b0e8c61442918ca619342dd428f851e0a441ba408b8122022c01843e9901e3eda01dc03b07d1011e0538047000d1d0677386a186b207ba33ec61d0bfa16ea262c67d098a1a82096c12d06321d943a08184984f1864052810909261dac3d54c258a7e15f20a3d1cf028e1f42611c56f08ca19342444007800e3ba2422c0071089308600392fa983f001c7554c1d800e457260dc00725cd305e00392aa9827001c9764c0f800e44aa604c0072611301e00391309803001c9184bff800e47925fec00720212f8e003928a976b001c8e84b9f800e3c4a5bcc00723412c0e0038cee95cf001c8b64ac3800e45d250ac0071ff5282e0038fa081db001c07649af800e382a2d6c0070b5926760038c788b9b001c2e6490b800e430231fc0070c7d23ee003912091d7001c79748db800e3cc242dc0072169207e0038cda8527001c1494807800e3e122ddc0070b7500c600380308e7315ac39c400d801a1a4a08bc11722951ffe3ff8d57083a35523ffc437085638d2042c5410aae021238ac3450f1d10562a284148a5b01141fb436f903e0dba241c333247d0dbe1b788070002120c60982571815120e000825904c6330a1b7ccad100e32f4000836106de120c367830e890732f44038cad09061f1c00383610dc614b400086e506e61494332866b0c22183414b871507d616ec3ff8ed100524c2a241ccbd0d92120a423c33b1dc1204e0208069025e06747da816e8a5b0ba436788130082149429986c9090606fc097816f0f8e133a241c5330a5a13e47f885370cbe19ac24148138002204c6618cd105ea318238acb03112a32ac38a481390260bcc17b8c66907b2a045c68f0d17c9201e40f8807195920e62a4836c8fff000441c87ff199d20e61448287189d207e12d80011915201e36a8cbc8fff0a2c61c47fd8486096460747fb823246ba196c32d09e6121a3fcc3a106fa150c0b381e28fc307c426884d3009642921aec36b06ba0c323eec0070182201a3dfca0b0f7d1f3e00c8fba8f7f2f445ea850514191eee3dd8d5d049a38823ddc267049e35423dcc51f1dd91eb60e186dc88c7186c31c84630fe11e5624792e88f270dfc3c8cc51024f1f4c3c581268f1f150c6288f5f0e3d1e3656187ca8e7b0de439e43e19dbe20742c083e121791cf61a083c08e774434156880c8e6715b411b471f86fa06aa330c3b11e1d195e1d989c08c1f031414a46018942176a2fcc3af18750f9e1f38e188be7407412b825b04863a322f7c70d0c2a1b72122c2451c61177607582be8bb7185433a45c78a8a12940a084148b871c3401245bf82de07c22cdc48f0c663d5a2ccc3ff0b69164e06a9074846f039c11b457b8162047a27ec093024513861c3828b03c5137e000837306c20a5a237c54308dd13362a088e889970ed438290c8837b478409f81bc898f3d7c1e044bd87760b0a237c57b1e3e16d222dc33d043e0b7493c44538d3e3462224c0c50241110e30a809a80af0d8c02b443987764462218ce77049a3592210c56d25e5106e77e81e0881b0dfc8c1440587664342201c6150ced0ffe78f851687cf35841238e2687c71a1c42343e182ea1a8c27d425d84ba26721edc7cb07b33b8c65d4309867248fa182c55721790b0612d82431d3503763fc873b01b90ae62b3854d0b0d0a7e28f8ed084d338e472184211ab509562ac83a7098d08de1db8ee6800f001c1ed83d9046e09541348e351c7610a471c4269800e08dc12a8269083a107c72b4269800e0f6c11b82551c8a10d4721425587b60954720866b1c91095612a841d1cbe095420e866b1c9509561ec8e3f0cd638da11bc00707b60f6411b8e35084638e211bc42f0836390a116c21104261d9a107c38d16f1001e4758495000d06c61c683ca83570e8c1e04127868a0f0208ac687027244ea082d15b183103ee30a8098817300fc835405d8fc2122c3fe862b0b361a4a02ccd8d04b6358a012c39120cd00766ad81051b7d000e72b82651c59000600e8ca3000240a400185df00a2474a001c0010006177c09385250a66134c82440038002412c0008c6320520ba401284b50006113c226844300ba304c67f8cfb1a0233e42e080590172340c301825519a901760008003089a113c631805d0c0632b41348253181d01760008003089a))) (q (q (ReplayFast.packedGroup 6 0x38923e3c071089b099c730407180e2391c2258d5f1182232a038c0711ca611343e38f451abe232e12c8e1691773d1470b407191a601c42478fbe80e322ec03380711196357a469c65f1ce123060288444917722ec70b88c11abe3f24465c24d1c4923067e48e2500a2114404d88770696092c71848bb8486389445d88c104b240146af48c188a209646af48bb81d608ea458c6d9063a1b7a350c2030402147c350419d803200540ce48af83b6216c1af48ab916216d2453c3a30aae49ca44cc13912a2206244bc1751db9224e34f91f918d9223e1be87830f0a3b7c3a6858103520782193c379064d14ae29588ca911b1c2c645428f80020a3a202c38d08091fd619b87f4860f0104183487d8ada312a0fec55f03f9131e1b284c690ef174c926487380023302436c001181521a61c5924686a70e941a9432786660c9a426c3831de121267a48f6c90630e54610482b9606307a17cc33705f11c1e1bc91248cc300048e1430380020c0a2d6c34b20f9164e1d391928437086c56144c786e626ba187c7010b590bce2538c3c85e31e0c39e42c3876a1c1416142a38c5a267c2294115898e15f207dc359186900a62c980fb00520e3c02a8219042a0a5408a80c5115e085c18783b325020a8c32e884e8547389c1548dc4822b086410a838f052a02c402a8625020a21b2014c0fb0b26086410a811500aa0a6476b8377072e237c45d80b110da42ec178839f0052074c0588217042a1f443a5875310363bac17682f30ef20a8c70242f190da0854178411581f6164c46f86250432085433082bd10da045408280b1052a0e4c17888ba822b086410a82bd02290bc615d88aa822b0e7c436837d03a6189410b8215183200f4408881906621ca408a91cf11760bac178877905460a9c73c865d1ce9198616682d91061183e1988d68861f189401a8f05042e323c65e82ab0cba1c1a07dc0fb11be164c10b866111a6137c32e8cbc81f703ec2c940298036008c016802906da150c48042bb86fa325207dc21905b20c3c07d884906fe0aec79b882a861f086410a82bd061e0df4436430f842a086415e884d061e21a407d888f228a1e14452887c861f085410c82bd0cb20aec10a830f10e644dc8a28784857b0e5c30742bb842e085415d82bd06b20cc4125825700aa17cc3328e788b27085c105889911820b344168893109a03ec43b88a706fe0af419c8896857b223489b42bb842e086415e82bb0c66164a637cc6f1821243610b8e27042a090c70c48d585ba4a62427ce231b820aac6dc40338066082a123c6a318e903ee10b8219109d032610a80fd003600a40648d97042e36640118247049234fc07d8da091a70ec401948cb8a6211dc27a48c185b20b5444c43e9880e0fa245fcf67031e446c23884fa916f1404885484f8772213a45ac13d06864172452c38b114922ce19f83c091631d343e58c4491531c0437d48a586720f02383c219043632cc65a8374822b0e4c08a430f8672235208ac21b042a0c3c08a830c8acb159438348958d463eda446c7831dbe2074429428b86660a261bf8dd30dcd0a1e1438da305160a246cb488585ba42a2438ce1904b6398a435c5591ec121962a0917890c73bbc1e0474786fa1d1c8f148539822487486e484f8c920af2426c21704320edc65448298aae1bca17bcdd11bfe0bdc6f745278c4a335a1e1c50f1849082e83c820b07860ec41da83b3073642ec2938829114e225443b8893114a0e1416e81d50abe15043738811106720743bc82a70de520a61c485272176082c1e183b1058e22a445882dd043e0cd478883ca8a4f0f0c1d88897058e22aa1e5c5410d31082e1e583c307620ed41cd870d0a4e07542ac820b1182229c46a88b3070a09bc16e87670eae42047b088648c0f1564017420b8a4e1c341e1820b21020ec445583b3004600b40cb884f02ee37b2105c3cb0a4e1564386854107860ecc1cd820b004600b430386f121ba19e42f586330c6a20cc3479081032e213442988290f523194818484d870a0b740ea8217042a0aac1538e791bf61dfc0bb881b109a0a243744851855a0aac6e448338a4e1c341e58541112a22d442882cb10652146840860110a222dc28988e88c0f149c38688250eb6181c45a9081231a2142303c8cb104a1d6c41081d507860e6c16e924321024634426452787860ecc44243cba1760f0c1d883b30736229444688d3116222fc348890d0e1a09bc16e838503aa1de43a592430ee60f2c4388c9310c605dc19b8443846a0c921e5c5490e5a420443143c58c6619ca1e1c3c306c20f2c1e284318daa10c21e2c3c306c20f12218c2170c0d0f0e21883c3042e08547b880230036110a1e1c7db0a4e0f0c84045278a4e328c10c821b06ea08541448c888a4f1f6c10c8023005a086c4358347071a213444b837503b221dc0cb852690d71f6c83d83c30722006c016908102d221ac6ee443199463284655809f07220e346568217042a10c43698260995b32bc840886b042a32b2657c687003600b410a908102d232bc7d78894995f08541448dde995b0a2470c4cab8796328610b821904360854650913306e932861e18217042a0972218cca1086132a607382ba97572eac7394ca3842a085c7b88ca3042e006c011824304ae09646a88e1b069a110a651c215042e3dc400d80231c0a384c12686651a9e) (ReplayFast.packedGroup 6 0x473c2a487a28e3723e4649885c8b0b15342c24713910e323442e46ff8fb211fc96f46cf8bfe138e2718c6a8d8f0eec143452d9c7214b46ad467d82ea1f0a332c1490799197e1eb83d50ab641a462d4475880e083483b918b095a12bc32f847505260fc4134463f8e222702305c46708aa1174022823e8bff07541eb83d50a3a1d740fc45f7880e3f848d845f1a44e07e41d088e68bdb024c0e445e78742167c2cb88210eae1e1463581f91fbe44da2efc1d507ae0f542af8c6118d203543ab8c108bb3101c63045d38ada4242181c56f0dfd0b061608baa851b0a3418145cd8d0e1a622e5cedf103a31ba2ddc01b0a9e075c20385ba8b83006c2b4854f03ae129c27a8fb70b77104c1b78f9b08ca119c014451987aa0f5c3bd44158a1e32ec20a88190a321e041e145b780e61f122d5c14908f116a62ab855915d10ffe62f850f07fd05a6018816902de02fc90f41ef872e07ba162c3630589044e08985a9136e051450945a9827a050453f411394be27cc09f8b8a80d7044c8dc4029805201aa038c02900e113de01488ae808f00a402344f380523172045c02901151366014867c852300a414844bb8052315a23cc0290fb911ae0148844889f00a4418444d805220aa222c029183510c60148c16883b00a460743eb805230221f2c029180d0f760148c00879b00a45ff436780522ff2187c02917c50afe0148bb4856f00a45cf429f80522de2149c02916050a1e0148ae684f700a450a42698052282a076c02901d9096e014830e84af00a44ce425180521732124c02912150916014863e847f00a447d4239805223aa10bc02911b50856014885a841700a41494055805216ea018c029006100ce3129152805300a410b8215047217cc486803311be0154105403386b20d8401988de80ab199402a42398862243210cc1e903d60d640e3c51f1eb900a616980288263191c33a412fa28a1f2a08bce630492389a07bc0b71b4d01ae600806a805b129c79084f68047013426a40078c9615a401180eb000d008e25382bf1e42018c848401b894e15a42088c7c800f03dc078801b000e23ac3258569005a008c08b812f03a20244475812f0396074427980450086136436186c510e1045e36386cd0d96135433a90250f7500b607b80f10036001c47584a70ad23f0427a8fb71996018c018802d038603263dd86d51ac20934713402d83a24c0402284d51ee21b3c71982571c31001e2b480230036129c003849508e202749468c7d0f76199c308827b0b75001e32581310ad2008c016800707621c347809066805b03dc79684a70ad23d140648fc1005a13da064cfbd1e72135434f903a805b104400d86b909e600b426a804d142a1c4c9289097201500b634d869f10564142003c64b02623cb42b48023013a001c7de8fc11ee21b3412e40078ad2001c011c4a71e4231f4832400780362854078809d094e15a401180071ee2097401686cd09e900b67b8825d0da6111426a40238e260d3c12e401b9e5a192c2538569042a00b401182190036085c2d585b724320afc1ac836706d203ac06481310132045c0cb8fc109ee11e4275854f245e0a5497b882d0c620a1a098c4a70ad2101c7db861508ba42442c68675060e1b0c77241178b56006c011809907f2331c91792f7108103262d5801b043208542538569092a11c4235811707f214ec2a7922f04d20a5441d889f019104be4759313006101ae2a788db1dc9018e79083dc80bf19d430e867680a3016c050871a807700ec73080511c7a017c21a8e5c80c30a7c7ae405f80c2017c6af40618076113202fc03b1cc217b402f8e6500c63894035812f1cd200ec7308cb700c2176402193251b4a08bc26482650c0a38c4723866111463d4c15b8dc2825f00ec7308267049e357c8008e2480bf00ec7308267049e096c1328d5f1c4a385c71883cd1cda00ec73080511c7a400473485e500bd01c602083eb006204c427c40638076093c730405f838e397201dc05f1c4a00ec70b8239048900ee72e80631abe09447239059042a08fc02f8e2500a238f40388ddb207e413c20e8e6d09b613ec2e584bb141201a409783070f36216c791803a80e301c411f80511c7a0f947188e6d0b963c6426d844e87cb018c6af82511c8e08fc02f8e2500a238f41e683e4807700ec6d2444f80c6357c02f8e2504a2391c11f80511c7a10746ed807107cb0f94736441d9c62017c71280631abe094472385f1047e014471e904f1cda12ec2d4852f1bd5094643b90590ba608547f885f7239620aa11fc0631abe014471e84191cba10bc20e8e531c8e08fc70b849d260108fe02f82431c49018e11f805f00c508fe11c8e3080bf017c11cc6d51ce1017e819805f1abd01c63678e7080c70944712405f84c638c202ec05d13fd01460388e610bfe385c3ce823f1c8e179c02884db1cba10a420087a10fc627fc73683cd04ca38c2028c5ff1c2e412c0388e610f3a1f1c2278e53047e391c72e84290bce017c6e185ff1c2e177c02887bd079a39b42e0860b0fbe3dcc0318deb203e070c11c88c08f8f17fc45d47bd8f7a08ba11fc79d0bfe08fc70b479d8f8e357a2ffc07104b6398202fc0711cc2017c2f6c25b1c2d017e0388e610f8e357c465806b1e42132472385ff00be39a47a284191ffa228c3ce8da50fe601842f68e64919701c473088c1849e)) (q (ReplayFast.packedGroup 6 0x1b5c1a48615117100263e285570022150c1eb83d5223e1f2c2bf848f03a63da4410800903d6215c622851311ca236446383a90bed07ae3e285570022150c1eb83d5223e1f2c2bf81d30efa206436787530f0a16842cf80050b2e16442ce837d07460f042c19157021e3bac3748173001b0bd4270800c8013068c32f86ff0e361f141eb83d50022447c41083050a86074c2ab8f6906fa111c004874503d51c6e1eb83d50f8a004488f83a30f0a0df41e0833910fd1bfe3e285570022150c1eb83d5223e1f2c2bf848f03a63da43ab8821110243742238c11244e31ac31988e501aa05d435183d28cbf1bfc3e285570022150c1eb83d5223e1f2c2bf86cf0ea61e1432f837d07460f048ab810f067220d232fc7c50aae00442a183d707aa447c3e5857f091e074c41088c7106e0ea432f849111ca17dc46c46ff8f8a155c008854307ae0f5488f87cb0afe123c3678753104215c43e180e9186a0e6c37986330912119c1b3808d186e02c406191570b5e226a367c0110f8a150c0e983d707aa155c28e46af8696224a2f8c6bf0d72015228dc4a70a350a7e149829e8ba700440e983d707aa1e6a265c37d0302157460a4257895e00c20f2c55b22c9004685d80111205058e0f2816306d2011c12b80730ba511ae63d907088730ecc1a6846b050d0046008886e87a7443c67042f188260832056c5c10b76441410640118fc602b400882f107a610e4287850912220b0c484443990ce217c161850110c10f4e17885410b3e165c1e9886710ae217c1bf850110c21af421c884b0ab200ec3578745001110e635e88a887a7143c284891111c6242435e83d3115222221e9c54107ae0f540ea855907421e942ff878307a306b499442f18a820bc41e985130a120f4421c889103aa156428c87571ec2235a21cc2c30e0a222c65c85590a3223443ab8f6087a7219c161870510c232e46f185550a32212c42a87571a3d0f463e383d285e30f4417885f110ce10e44308507099621622f8c3d10a2614241e9843911e2132e380825b07da38fa21cc57301521af425386ff09e90f4e47a80a912290bc664c854107ae0f541e9889110ce239c46181d50ab20e843d282f087a732641e9854107ae0f5426581d50ab21e9428c87830eae10e44308d1f10a9132e4258509111510e628488e5117a0d0499443d38d7a17020a9c5590a820e840a940118fc602b448385f111f2140447f85f107a614042a0859f0b2e10e435e803b0d5e20247f580110ab2221a008c37f0346221c004c01100120f5c1ea81d507421e942ff8783030a0c7c1e043d387a6241c16188e087a70f4c26589150a0224422f8cc9311c207b41bb81590a820f5c1ea85f103aa15641d085ff0f4a05d43c19305039517c625a86cf01fa43cc79a83d1120e221c3ec8f990e02012c71f40ad8a821f8c2ab80ad11fe142428085f1088e23e438d86cf1e6a238416b88a08d9f23e4443884301f703ec0f645f18a122172223c3d707aa075483483af0d9d0f4e472850111c502b605685570a820f5c1ea83d303da451c1ac83770d0e446437388110f4a075444343d3815a1f8c47c850d088e32340c79119073621dc1e984070a8222e446c88c90bcf1a4414543d38aae0f5c1e983d509f61a8c3788821193a31a22efc0a70392459c01f8030888f14340d185570a82111c0ab85df068e072c0ba8713075e17fa2efceed0a3e148444385570dda15041eb83d503aa0ebc3bd88210eae1bc435184f902ea17c2223c5570a82111c1eb83d51172220c65d81d52161111e2ab8541088e1f24408857f1976123c43d84070bbd111e1eb83d307aa20aa1aac15708b2436423c8191010e07220f5c3d707aa07543bd85e6815b155c2a087e307ae0f5442e85130a1e02b44768355111207541d787a50f9207aa1aac50f119e0ea42b6851311da155c2a083d107ae0f4c1ea887111c60ecc7ae817503d61f243d28355193a325c0da8447180507ae2ab854107ae0f542bf848f03d61dec41085f78de21bcc35186330bed07ae1e981ea86ab0f441eb83d307aa1dc43d28355193a324464b8325088e08cc06448718a1e144c47685570a820f5c1e983d5081a1e0c415c7a503d7101c64e40ad8aae15041eb83d5015a07541d7877b104207aa056c0ad075221fc05488c8815b02b44388c99094e155c43d88830ad2101c43f8337098b0b7463f40ad8aae02b43c1881d03d722bc37840ad993220ac05488b90e7a2362054c56d1932129c2a781d7015a3b9476884d103d61a6c1ac836107de13147ae80a9047d02b62b684a702a2058c1b480ad047e00c420785d286d315b4253854f03ae080c7738741047e0da47fb482b90f61cf444047e390561f8c3e248bb872e42123f1c5410aae0f5c1ea87e2915f1a8c2e048a3873a04521dac3b50e123c9a418d1bf04d120ae4158907217620c48788912906320c48788a1f1115227e3868de290ef063c0ab8c3890e315b425d485b87ae0f540ea85591ed121162578193029e3322320c6410e7120c62ac88308bdf0d342f746a18d42210607180df006120c60ea883090770ecc143483187aa0f5c2a08f68905b0edc076820090571f142aa83d707aa15043f1cca51ed11f764838c5b11991f1e2b984bb87220ecc25d47c5a176240a3dec70d08090cae11a832a8f47158c3d0c70b20c11e762208d608f37) (ReplayFast.packedGroup 6 0x46fc5ca42bf857e2e52076c163072e22f407680c703d2013445248bd8f8222e46438bea91730b444f6484b90ce058c1cb884b018e46fc0f4804d11723cb443848b9872e09fc452868a91430d3c719484b90ce03b442580ed057e21c61688b409097058c13f868b86f20e8c2ab854110e223dc5d68b61142e0ccc145846b22ca1a3c345884a90e30de41d1855710e2179c4fe48718682143c08a486782c6219c5078bd3175221ec4388b8690cf228443391bf17052296139829490cf22845c182bf8ada211441882bf114a219a454c067040522961b291c1100d03b62b683b71dce3d740c980ec914315040b1889b0f963b8c65d8bc69137155c2be8bc70a1e281a449c53f15bd22463eb82d9159d222e20984fa9113062c0184887831605240e54881a37e2202442c80706e9220e7d1819120ed22060ab845921b202fc0188191187121fe4d6898d10f626020b1c3970a9e07bc0b18ed090f70cdc442444f817e113a43bc4950bed21c642291bf057e09a40ca886f847e201c3ee48678fba08fa418c8451061218616689648faf21543a140a790aa446c0c784fb10fa3ec403985210062029c0f74743a2320d8c88d818f01de0f3433290e688eb125423a472b8ab21cac3034185818e00c2009c1850e86004a02bc05721061f5a42fc37f056a44da41ac7010dee375432386b7049219ba416c5c5106901861db8273072e2154030882d01da0d9c8ec8ee680c306240a4806090bb0ecc42dc70d219121661c181e290af1c048fc47f987461fe242ac3972541212e31b8635106b01447ed4801817e14841e68367026d1fce11a8e988b470e3c2d147098e1243aa2d1c34d1f0515963b485a283cf1d340f3429185223c92083c1570395015e50c805702ce041c2b28bef1e5a2002390c6390fe61c82400c37f175e211c57046938d2620042b147e9826e00c23d4c3a307422bb2389c3a10e2501463f48720800b00140284147800a051a3d3c00519f9004e0028012801f00140074721800a1e9a2d1c0050b4516de0028fcc8ac700143d44553800a1c82083c55300af286441a8bc902ce2a1402b871113461f1c06785630932192c44686750ce6027430881070c6216dc76647c787621c4413984990c9619d4306907280af268c2a48b6310962b8406d91e917de30443ab874d0e5a317c8e787c717222f9c09c838f0e6e0d2402b484b8e22268c1d9884b13822152425c7110ace0ecc20289c120c2033c0b6884b1b29215605b8b2c909704f409f8b96893f127c20148438d2e1a741494837874e05dc09f86b4819b3824255827a817302e40668f991d9d20d685081669057152439645538aa6268a404c34f0db51fe61cf8b708fc7144c2dc47dd88ce475a3ebc9a305b22f223e2c2dd210d059e3e28f2d02cd1f1e6868b2c8f8b2d8c16789a28f370eb4953475d80fe45fc08b47378e1a06c238dc33b1efd1c4e1ce8ac682cf268c16c81668cbf1f2476f81091821059e0b38bc88c7f00141c483af0a8215fc3f387c90f9620747718c6b0d321ba433c85eb0b8a189c3eb45ff891e14622a9c2d116c51466380851889871fe4080810f25b1059e4d18167144a2bac8d28b9b0bfe18fc3248709188e130c2a986a30b3a2eea31fcbf70c7e170c548463f95d6157c1d78a25234a2e6c09e90f50d6917fe4d18b6f0bfe47a45fb45ff95d60eac8d28b9b0bfe3f2a0b3c65f2196268c32f8ae10c7e289c0b385c31375059e1d785412496276c0b38d0c8c7f170c31f870d212518fe2ac863f16762a4c686874b1dbe3d845de463f8a8218fa37fcf0b0f95197e50c89a30cbe1c340cd8ded0d9f05dc5d7465f939a2acc03f870d1ac24a4c563463f875e1c3483c8167033637b40bb8a6b0e5a2dea2ffc7590eea28945dd90f5066e0b7422145db8e1a176a2e9c7051bc5168640e9176838f46fc77690d902ae148405f8367038e0d8c09b83cc8b3f1d5c3ac87670eea4a1a2ced2851ec1165e1a591488b230ecc31f451d8a820214019880c8a33375432386b70dee092422686110cd9111e15086471baa39ac15682ab1b8a1cdc7134321875e075476f881d06421de21ebc70d1e4d0f5681484d4861315243a5881103d7138460c40118e220092004c479253d00160048005120d00361ce88a4800b287c00280110f8a150c0e983d707aa07ac445855521da0014008800d11020df4184887e83d7001400490f1112106a62038e48801b00248f48906800b00443e2854310b6111c3e285590022150c0e983d707aa00341c5851d0efa14643a988190f963bac3748173000a47a4471400d801a1f142ac81ea801b00441c580110f8a150c2ac83d507ae074c3be8819096a306400288e1001a0e9c466400d80221f142a1855907aa0f5c0e9851d0ea607842ff8175035221741a681ca800b00440e983d507ae1f142a185590efa206477585190f9614743a981e303c21e2c3ae85a10b3e00142cb85910b3a0e840a9800d0781111e004890683d704e42e94009801207ac0d187c500220f5c1ea911f10421bb422387130fba23fa223c01107aa0f5c3e28543088e00240f5834d0d9e1d4c0f08139223e1d5c64d4447871600420f5c85d03d60ea446641eb87ae0f543e28011223e20842ab86f10d46150c0e9877d103242fc3e280110a860f5c1ea81d30aae3da428986cf0ea61cb4004870d0db2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc26245bb87461f248a787d2898b0dfc1d1855718a20454262864482c7058c04b854102d202a402687d706fe0e8c2ab819918a204543e9878b0b7619164c4872512e916ee2068333123905a604b8169134d131662a87c8896f26842868998889f252c286894e82d3013490180970a8202a4440819918a21f4c3c583a306fe113a054c097132101361cb804d03da025c2a080a9132e26b40b489810d220a2c4c6416991020132054c097015205a42a08419041209dc32283d1929e251c2f3894484ef1a8c4768557060a20943c0857f104e1e2c4108ee307460dfc4329071078209dc0ea8cbf184e1df425b897d0666262213bc94f19762512104c557129216fc1d785bb102105a602681690412055c2cb834b0a821a8c2f8830504ee2084771845902ae0e5c43290710d0e189489f829b017e163c04581cc82d301342a08097129205a43518209a2be4a6c1e841698aae32fc63580d5104a1e542ec40a98fae013604b804d240605a44cb892b13020dfc1a080a903fe254c1d08c1502ee26320b4c04d240631cc2a78097072e08247c88ed102d2103c2ab9203094e15a40568949128e25141d1833309890826054804d8832025c2a08209228205bc026932b10621a8c322c6450746155c1bf9227182a1d5c1988ee310ca1a1c8a6483183aa0e8c2ab837f197e31ac7dc8821104a209c77187810f1641c4432857f0782309c0d6877b096e249a0b7c92b0a1e26b2026c831112220c404b820922820e8c2ab837f0a820e5c35186f11042209c771878b20e221941e086250d0e218423a88c3032607a414c804d02dd218619886df24ae2182418c0970412450441888db0746155c1bf86a30de2209c3c5844f87820d1419c891e882b209c3c588211dc60e8c1bf886507821a1c19891f88413025c2a0820903fe15f43e487cb0fa63b7c771878b082a254c49588e91319105630a84150a3a16fa20ac8ed0d4610540ba9227123225242068946882b13ec475840f089e07ba104c0970a8210541048997125621fc4c691cb11b610341ce833b0d7e1e241448cd70f021a1c3128517091e0f849108d0710dd082620a80970a820e5c2ab88ed0afa1a8c3e587d31dc61e2c46d8209118616fc1d1837f20e20f043128f0310c30cfc430451d87460dfc37c848f0a3916fe4c98cbb12ed082643e856d072e082427d88eb09f20d9420781850b7e07c4026829491b723c4461839711b64a6c0f848f190fa15b41cb820909f6443c4758365081e06140f880af07c9105604b8831082a150447686a3112322447db48ed985219341d4898291cf239c66343d1872e055c22c83d091d7148481c48e7a14a451a20ac92b135a26040a0892b135a10544c0487f90fe24aa472c3a30e792126669884891c71b0c365831091c31e5441248df87460f7e1d683de86bb0a541b5933106b9236e0b0886e918702fc46148c99192280c19989f890df06540c9886e91b309a425788d79fea0832469c49117c116fe29084af0b7d23461138298919f104435f84fa919b144c2878be4919712b427c48c986760d045bf48c78282105214ec50d0a2d0006000829c9187031c11f45338a6613d2460c491178121c629180ae8b370834377859b101d1a2e34588708d0b12b434248a587464b8a44dc40723dd2256377820c9113209443b465f880e022c8f745bb903a21da0a9c81110323b7c3c0815289070de4241459d894e16ec106458f832222222c6c50d0e490f460f88185817e0612076c569041a441427a409781da163404b8bcd07a232642c785590b821a8c5ca859d1765163e168800713d90f46076858d012e156450e83d10f923b7c7b08bb287c3092422686111e8d0f461e18bea81b33d845d4409781da025c056c4a70159025e076858d0b1e22548df80d90a8215641bf8847012e197c1e18bac812f156496c857f0f921f4c06a8edf07c21e2c2c083d1012d03662a0839709b60b4406c89e5091e12441398a1119be101c30a91dd08a9225613f8891112715a41d7855900a232043c187c90e7a0f0c5c74891872e148425781ef1da2031c0b740518a82224402889f49123136c2a080d88b1f03b42c7854111221d6c41288af18d5224660880d51122123c24885d9178122462ac857f0a361f222c7c58d01da241444d87c91dbe2074608922718d6437406a86a30c66219c2c7848f0922121c2038bc090cf241444d884b0f95163e0ba858d237e13ec04b840708f9025e725801d00da025a2c6c58d0b1e1504440839703da2e545f5869105162eca2c7cbcd0b1b03b42c78397110209fc0f6854105a2068c26d80d9091e12440288b891682101c325858d23de41dc0df8ed080a304246088cbf0eae1d6c771882510ca41c465d90dd0cf21a3c30b8fdb11ee17ac02840d98ab23d5c2bf92d90f921f2c3e980d91dc61e2c007c81d18d63b7c2c0886520e24ca433c85c518aa003a2c7c0ed072e07b448283af11021564433858f0c0e489c2be8c2916aa05d43e486a3103a13ec79088528b1f22041cb81ed178e2e0c2b4850d19762f044088407190214c42c748678eae212e77182bf978e32ec5c140ed857e22440768ae51096129c64c83a30aae272455d854106fe1cf41a08783022a20742898305112a2b62425c8930746155c4e48adf06fe143c08a833b15890afe4488acf01db219c42580ed057e) (ReplayFast.packedGroup 6 0x15a4203849507d211545a980ca8353000c16c84db036a1a8c35e82271cbe05bc34f8e6f2312389c12084190c2a398c2f489ff0fbe3dcc50481a884831afc8c4809d23961134112c22507cd05be0cc816f082a0c12113c003005615b41138195115106d616c8003036a090425e8e5f0f82185436b869f02de155c20a8876848306d400186150411089e1c9809523724a74020835c8413101c01581f3892a402402841b58006472c16c81971cbe066434f81a58dae18440b44197813a00aa0c1c40720ed05a600d844c826b0e8c1ce8aca822f150c26141138a8614fc53a40038226001c253800321e2013411381b502d1044e0268d730226000c878811704a604d40c18419080e125430a845d032e09dc10441978f5a13ea0c1c003022e12dc72f4117809a000c87882d903e62f1c4338e5f0a1a2f0420384950c2a117422a809120960ff470c85a52332045a089c04d1ae6465c00190f10306044c0f98bc716aa065c0c788cf053a0eb44608bc10fce14346148ec90d4613ec20984711b9a09041588e9c832f2f1c0b68a071bba04fc0a08a5c8307000c0268135031e0a740268003026a063c46790f10fae0c8c308831d030504d60b681a51bb9044e8cb8003009a065c193818f053a063c46785571ae6465c0898135258e15fc3e4881d060a1a8c7d886dd095a1844226432784fe1a2a0cbd0f1172a2fac45e818f07b21f2c0cb829d880e125461e922123de12bc0488268832f20f4469829c800701340018197044f43c4113899121fe15042538569179a0c9c3e48c81159d0c9e2bf88c1220e2b3a113c54121e20b644d3893b12f6253428d874b0f0620442c1871f05ea45e204bc0070ad2101c24a8615012e4a3422a83ed0525065e0018101094e001c878804d02d3065c7d886a3064e05a44bb899712d2260c2ab83df05ba0cd484741698f8205a41138557217a209c3c583c10e3e11ca113c98112e6089c4c643278a820c9c4608bcd0aae107a193c541064e155c85e88250f024b1c2bf4327972a2d9c5d98227846a0c9a0cbc197132215043e0822707a210b41be846d19062492236c91d12ea144c19d8aac885b24cc48b893506820de42898aac87a3248c49c8c2d12f1089e495893f190626020cbc54105b223040cb855717820f7c2bf87c90f961f3440e874d0e921bc4351928f02ea089c8e78a07027a2e0a113ca5d14ca26d419b87e2832f2f145078b8714f6144c2cc4101880e125430a805107de1152001c04d0202000c2a090f10ad210840cb877d04a60c8c308860d089a12b4640881107a216fa0cbc36f0aea15442a090f10ad20b6487f88c1044e2f1c2868ca71c963294334866b0cc6396472b8e5b0c2e065c2f28e4308d211c429d8dbf09462d7c7b487f7014a1da2210c569080e125430a91ef08aa0244065441f8afe0f7c6064227978629c47868b8083e72f4c5c38f0d14f5040600181f3031e11d41b790f1009a15d42a88323020219a43318795119e11d40ec8569251a13ec106844d0d861bbc46c8227053241342f043238fae094c19189770b1a264a191c4b70a39094e41889ac8203000c0f9818f08ea233c8cb85410202155c12988c116aa15fc1d687c90fce207431986f10d463ec425682490ce1094e8cb92c70df107ce0c788cf0d9218440c1cfb1095a113209ac3311149044e2ab85410f121e042bf849114fa0e2c4d48bda820301342ba85510006063c23a836f119e07648788569107a234c5f5850d02024a3427d918b0492113436480ef11b23ad41139267053104060c78dfd232e07cc87881010d960b648098ba91d8e0c8c74a41018346136c75281131d8e1b240808ec482270c7c2ca87450305040675284131f2e094c74a40038ad201340018407092a18548f78455008a0144065d04b07fa18bc805829923ce1312028c495080e15a423a823f01de1e1a00ecadb0a1e271a001c04d0c8a000c2a090f104fe007423e80cb00a21a8c18786c9107a04d42ab88e1217900760b68dd90a2a044c3358e57032e390c20984711b7e007408087fb1b3d065e20f842d0a59032e0268645000643c42b4827f08fa014441e80cb119e13e42568249089a184409a848f0df104d68058420819709fc3228051022605b42b480cb08da13d409a819688db13b423640518a1a144c5118051139511b641e889315b1108623e816d08f6044c9638dd6800743c413f919708da1b2c3648421000511b68cb827f08d914560b68dd91c961244089446d83b20dbc0b685690aea15442108dd902261244725866b0cc6395c28a847108da080a28ac87d0ad213d472186ef083e10b41348e39008a356a210c47d0d1622e4289883c836b129c61e84070832006c25a84db0842064c0ca8e5f1e5a392479e8e271efa1e7c7a18515114206cc0da8ddd247a3582418c93f1e1a26023ebc93913363c344bc479588e2446a07fc1db1df1032e065806f00d203fa322c16d0c891df649689451e1a253a322c199034a3762262cf6f090906960d2893d124e04f44be40ff9b5e351407f8d9482d30cfc19c897482c7249420689868153156496b404da1e2013204bc495080e220a026c097134e05a402680970a8202a40b184c518e6239c2a784a70c8a02b44a58513123119161bf83a30aae314432681150f961a8c1988ee322f21a1c2678e850db513162a083d187a2)) (q (ReplayFast.packedGroup 6 0x40341fb8a73096e0da415f43f798be21a45e343dd8832003c24784db080e281c30a91ef0046115421685bd065a143c5e3432d9c86426472b8fc3080107ce007848f01b3101c30a91ef004603640f98455085a175c9374127875e049a192c3ab03aa46340bb82dd066e1d5c3ac8edd0ece1dd419242b1827a1ad2093c4070ad23b7c40e81fb03f203540ba9163101e18cc8ce84fe81b315b42038615090a182c9104023894e15a420384950c2a3edc946845507da17c41498ecc801f008c26d90f101b20cb42a0800f024e150415841278a822adc1d1855706fe049c2bf400f93da270c1d185571eae4b642bf87c90f961f4c76f8ee30f1607e402d800e856315642bf87d30f160ac21aec54314a50cb65aa80d9859a0362001c0030607031456040d9a1e2008c06c8543120a2b3c5e680ad14e5036601190f121fe0c0c395899101b215fc3e48edf244e05d41d687e70152035447986a30c6612741e9430380462b3a06cc02321e243fc2bf87c91dbe0c0c06c8ad686070b3450342b1868a4ca214cca071ec22e82080c49722c501960c9819508f1008e23682b10046150495789e516ce2d242ab8bfb0819008e07482b100464abc1ae8541093a13b403284b711920d3c715406581d2150424e84ed15120ffc0328bb317d6129c20f87f280cb0ffc1648b15166e10340808789065a2ca2028c3bb01d20c0a011c2b1073e03a42b68541255e0d741bf849d09da014425392b50036107c28a810100ca18f432e83dd00460a6446483c10f121e0428b8513171a320c5404051809a23241e087890f02145c466805104110d769578541056203a424e84ed14390a66015835d0135008e06180230531019600d84a719c2403423283dd099e331482a80650ce1013624e80e9239601342439163082213d2026d1cb093a190c026829307c2092430883f700a219da196c5132579008e7a2802285630ac45aa43038c8e12741968302856311b42a080e9255e281c24e851d096e30d43e183691b7a0e6c0ca848d08e61f9c1588e1c8a3b150428e8bcd0aae0eb43f3857f0c661f2c806874d1dc621a4539451d94e60ffc5e345159b960aa474c44f590920f82276cf570c660aac15684872026371a262c39303cd130e19881e688071284201448d891a2ea2230c461091112f610a812086d3153c2b6836901821d0225bc56d108a12dc06080bb108208fc10144b78ada21140b086a1047e210423e448d97a621ec5c34325855e0c920b0c39502c207a2028c407093a03a40288761044d11f6773836510e21d02019c03322c911d68e5869d00a911ce8098f3d0c86121a0f9c61503e647ba236c0c915e509de1bf81148053006c01440c98006032413b9092883f15a4809841f04190326001908304ee000c8c4809f0412032221ac7cb03cf3b8c0f3402d8ad2006c016435186a23832216c04507f9108604e87ba83cf42540f3402da25e00b2173c2e71109107e8098ffe882b1b9490b43f58dc6092426f43f18b1e30f21f4ce1f049638b21efd1d5202611721ecc36b026e201a1e8ca1d15ca23a45d9435d80d201b4848432797d62e544638a1c853b129c33a829d0bfa31f2191d25505350a7633b805f061e0f7436b41a58a6a069213bc70d0005067e0cf8d451aa606cc6ad42458eae3b7c3a68ee30f921faa120c69b0ffd08963668676841315a430a8495080e19d433b928d0c860922064c09d019101be7ce806f111502be0188185015d06d613a87dc834b12b4341915900a9066634184f509f2104c79d40cb888210d46bb404d8c860a4c1f083f11091000e0268003019606648e5801b036a05a472f83e1069618441f6809d1cc61e745e040cb809a069400191cb19be091412984950195025e1c58096819701340cc8003036a0d2c06541a5834a01340cc800304120d2c0da4209a282397a0d2c04d0332000c0da834b1cbe11f430a8495080e11548258e190eba281a065c47d1cbd0136112804c812f20844778824809b032c001804d02be165c8e58168809b000c065804d034a0d2c04b83f48197000c065801b0481065e1e18f1f18bd032e0268003032e18542b4802b092a101c1048455008a032a0cbc1970005089e22a804508b90666113805d05b2066400142538cea19cc30682488333472c66f8245000e113472f81b50c1a0d2c33a84950331089e02e82258006013466f91cb048a09cc2ba8569000e00ac2268551233e1afc20885331fc2123407f827a836b06a48e58227036906a634e86110dbd017602e800323960d2c0d482250c2a47e436e869d044f1afc22642258696472c63683f5044a1afc1f042258696472c0dac6d90dba1a74306844c8353000c02e804d0352025e30a8209012e185410484208353000c02e834b18da0fd40d2d1cb072615a41f088cf0c86104463e818f03223e8c3778669236505be1258e2680bb000c174827f036a05bc25a869f1cde06941878e671ff2171471381a90832185473185e900b906a60d28ff9239602741128168834b1a7c8e581a482df06d472f81a9009a0b642a0932b03320e840b786150dae1b741bf868706620a24431893482df1a8c35e816e836b000c0da86bf044e09068e5802b02d20f841f6809c844f06d436586bf0006472c026802b089a0f849198f79229106d600181b5094e3edc0cb41b58352000c02681970c2a) (ReplayFast.packedGroup 6 0x95e59480eb0c96040211dc177074e0ac2104c70d0412000a113c56b0e11082684981f3876203ac325849d223a06660908123007e03420c3c49d052619ca00ecf2706ca41e400e40f787161ad43e8813901620c440c3829a815b24ec4bd845b130d00a60e98751220100761c880c5057a4ab457a400f8412472c42482530c860f82001c541003a000c00791e916cd003e00e89e50006003c2b48029155e12ec5b087bd118e2d02014c0ad16c2143c4748b48801f000c386800f0192007457b896d019e03dc529401d8a82003c064801d13ae24942b4800323d228741d6870d005226e41c88199139247dc20280f5231246f40f94199875a155c3958fcb09221d6c4448a108053155c88091130e96123c248881d0bee284200ec569001e000c8f480290332269c00e82b315ca12ec3de8326833300a42b4800f0006066411385130a1e08ec12b84bb01b22f6a12bcadf00462b6211dc3ad0aae1cac7e580ad091e1d6c5ed88250bed089e3868e5e83e74a941f341998e1a0664289850f1332008c4d0419988da0e2441f83ad0aae136c07c857d101a021435187c90f9618d431b85c11dbe3b8c4d083cb118e1a24296897b10060d243598723231a2532014c00323d2003c3868029011d05a63968b04811f032406789a716622a2400e80b71b5900a6001800f075a00a4165808e81b3125406c408f8aae000c007870d1276065c4d080231332144c72f40298aae1c34064846d148a065c59580231646124428987b711e611bc34386a300522c12007c00323d230cc00789e516ce2abc2a08198801f000c61991e9001e287400e854107a10076289850f17c2008c5f5400f893a000c61985690a821c3400789c907fe07cc3a68ee3003a26e40569079142e32ec4fa401d9832473c7758625097e100c3398677142e2844319831d112e3f02007c003093a1c342a08c33011e003c2898ad9003a05a2007c70d075a12744068633001e19d2047c70d0a8212741ff874d1dc607cc289850f044e08ec1c88f27015a41e41b28bdb011e05a2113c70d093a3064113862523960d2433981a9052508ee541910714f9089e60c85b50c4a100c5c441f3875a4b2440680d50c6647cc42841998e1a2d2447481770a263b745ae86330c0105a620386150806017c972408f818a0af414d9259024900762b4870d0412007414e861102d2472c35c869503321a12026c62f1f3d00a61a486d8801f0ab41558dcd04763a72001c04d07ba43c4014800f011e15043e0800303e6144c2878ad9015a2f6a0f9c4db18a2203461487cb0fa617ac771878b22f241c420685c50cf2185c3598803091616dc7ed82c91159000e5b38be115ca144c88682c901aa000c598408f801e00a41ee90f10f8201342a089e5143a272450880ad08f61cea007c02907ba43c43e0804d001e123c2a0808f03e6155c2fb8825104e1d6c3c0878b18a20f0c39e8227094e31340568aba844f10b456f41f395ca0dfc0b1c5590e362eca047d0f10052101c007848f07ba279450e89c905a218548f785d901da2494113808901c2095a014c04d011e07cc1b780290a8201740b1402983ae153c2ce8347082a0654233802882c7003c02690f103e60cb404783dd0f8231443e9878b0e7a4b1c0b184b7081a2dda196c5e101d212dc1b48326811f0134007848f07ba150406c8a110922249407484b713fa0da44fa85e7142d01762898718809b0f741bf8541001e013487887c100ba0d1404741a7834e1e32047c3c10f061e2440e8781011e0cb45f08ae50a26156408a432d8aae31441e1851317b6146c56c408f891e136c20c84070046185422a822707fa16f419685770a1e17dc5f5405d87ba01341a2800f091e03641ee90f10f8201341bf854107821e243c0805d14fa2a242898c5080bb0f74878800f091e0364026805d01d217843c78513059a2d7202ec3dd06fe150487887c107821e143a681e1027201343a38c83001e123c06c805d0aae1e3c28984cf17b50176007848f17d62f845ca84a70a66144c8e5869f083e1354803900d05263d14209861107e6026c744404d87ba0dfc2a0800f091e27944dc839f21e2287402689c90e760ffc3aa874d0dce078434384bf0272285c26a91071e8a0b248a289d6809b15044dc805d21e228742ab83dd13ca0e7c1bf800f091e023c07489fd009a0ce4267c3c122ca1e14319900d0a650136267804d0bc901764f283dd00ba179616489d68bc3234c4d340af900e02ba265c3a70995002600c80088b8f055433245318a86223a27fc53109fd0d1e0eb9288820f0d1c08345bf8a02313a2cdc70b23f1166638086ae8b2b14142e344ed875213b209ac3a10269163606480568a6b1c04320406b80ce01aa299c38b186114b62e287a68a3b0df443145178742305228ac1bf102513fe29187e089eb0e2c4d444ed82f631da267ca1d1422285c4fa89b90aae143461281450f1912361cf839d169108fe1cf83a307422ada047c4070ad203a4242859b08ce08fc04784570096047a236c0c912b911962a08276885b4ca40d6858087ef150c1be8114806700cc66b43dd8a820f741fb8a07159e2f04289840191d22e821ffc8210eae31ac86e922718221a8c319817501aa0f4a1fbc00f07ba23042478b55140e26445e08513174201441d28bcd0a8203a42ab857d101a1f2c319874d1dc6))) (q (q (ReplayFast.packedGroup 6 0xcc0018a85255e069a0dcc003064e0dbc02b85090aaa00cc1e8832503722ddc5c1854106fe0da20dcc0570a1215540dd817b066e06e424187890f02085a0dcc0570a1215542a082bd13220e14200854f0f921f2c3e687b31dc61d2437385b903721a1c5e0813909aa134c1f684a3095213a4351829083772e842a0838503760454620848c87a30dbc01985d300060c9c02b85090066066c20187051c050dbe19380030aea059c2a084010f961d341b7854108021f343a4850907a202b45bb43d18a8210043e687490a1222ac0568a6686d306ec4514327864a4abc01943258006066c01983270a120f44201832506820dec0dd8368880705ec0bc8ac487a32ddc2668aba86d314242aa83790a8204521a0c369159d0c9e5d78ae117220e140bb83370ab2145c5e483258e0a37b215ecbc9170616545e34299943e00ca10bc5410801069e5e481a715c106c68f48032832f3b8c2e640338a82000c0cb803317de10041bf87d30f16460c5d94033832e00cc00181b1042e0c9c02b813505a62cb210bc3a30aae000c10b83a30aae2b841bf871b175d06c61d181b108021f4c3c582bc8363000c1d18557077e2e441bf834111ca04543c187850a2620747718bdd060a219430a86a30d0e20220cbc197179a00cc3868de300062fbc28483d0832f00cc0cb80030362100404787c9103a316c56287bd174106c683c8bc8832f000c0cb84010f92207462d808f1742227c562419797922e441c285c30e1a2d8c6f18baf064a2b82019c5410066000c1bf8197150a0a64544419786fe065c20087d30f16460c5d985090e29065e47e8bef0aae0e8c6168197175e0cec206828922ca00f43c185c50c2e207418286a70d561a4a019c541036210043e4881d0066100c3de846b979a116e62d8ba0878b0eb407c877f0d4a1aa41e24403836210043e5874d0f9220742018a8918b6299a201c72d172a316c5bb432d84f200c20d8c03300062fbc5e48003150a155c0d8872d0f7a2e420d8c70d0e9a1d4c3e5881b0afa144c5ee8057212a100a019c1b10a82100422d87c90f963b7c40e874d0e5a0cb40198ae518b62b12019c4010f923b7c2fc8033179a083c5b3432d865a17e45ca445b9512023c51a41b180060c045f78a851792000c570870d08b62e441c6834903622ebc1b1913510d5116e1d7813d0d9e1ad2104c2dd0411110e6ea849d0c8e15bc76682510c2219d2216cf1d1ded058610f8d96826b0e5c062816103d2327c0a7851f108204d220fc19b1bd110563ad88252521101634f86de8803155462c420b872e031410543f3893a14621f3c39b2309082e7e287d9033a082c0f44209874a08221f0cb1505922d421eec50902290f5e1db811e878b1c742b142178a12085a1c8c68710c90a662848298864f14241d18792842f0dfc10b40898a9e03141cb808885330e8c3c84217868a0452104c33d088502b60bd80ac82c71c346d341518006015a09ac2030a5e046a08fc0e7241e318a044cc7303e205440448217100e42ca044c0e50112047a047c3af18c900ce1d58c6480070c9c0198a1d011e00cc50380030192040649282d713ad000e019808f140e15044fe837f0aae000c1eb8a170e6627242dd9151184a15fc838847b091e189450886150ce218cc19c916480bb0c241bf915106420a0c60c403380063f9c08080c905320dfc09a800300660f5c2a08e7d00ba08242ab8390826b0e8c1ce8bb280670404064829906fe04d40b185570a8200cc1e2850f0413045419d83c280670a641048003240600ca1ebc0070005058e09a816315c90f2e2ac871a8067155c2a0837f03760f048b282770f061e243198513103a1e04182857f0d46123c01982cb079506ee1a081ba8797150423582ff0afe1894289848f0ce2185456c43c5975a211c56f43c3930e0b5c5874391934e0b5c598437b873a0e845624299811e0a640648b1905aa264214cc08f00060dec04782090ab22e8414c87591dbe1dd43e483c3178e480c5c188af0b250dee3998ace86d315042004209841204041b480c902d2000c1bd8f2d14690dee2ac83a10e36299a1b4c1010412000c0d38f2d044f03244a682d7153d082604781010192000c4c88b1914e6150c880874d1e5a2b3c2ac91131fce123c0d6c3ff1799069e1be85430ab20e840d6857d022a069c88540338746155c5bb8b89067600ca0ddc33b16ed00ce30a803282d30dec1be8a44815b01fc19e81ba811f000c056808f091e0824492864b0922176c50840ad815a170c00140ad8a821c34001820f011e082406480cf1b4e043c056846c811f000c1d8870d1e4e000c10782270a82023c50e89b913ea155c0e983830afe1f2c3a68ee310b208f40588c191dd6189417789fd1e360ea490089d6811f1504386820f044e0da4399808f044e083c2a083690e6603242ab857f0f961d340b4836f22262984463800715050dbe49d872d12f50da61b48ae515122e542ac91110b690da62ab857f0f921f2c76f874d065a3d845bb85b514cd0cb651a872d157505a60b48a44864f3f9c00142cb903a3b7c913885302ea458214ec64b01d60a720d9d1650c4a0f120d6c37d036614c489b874b035a30ba15ec34525c506ce2c1837d0a6206cc89b4101800603ac325849d0246048408090fd007e026a104c00307620f5c104410181d6040214ec49d21bd) (ReplayFast.packedGroup 6 0x442c0c08b48837f06fc5a641c78ae6295a0dfc34b067238ca0bec17d05462d5a0bec70102862d642df87c91dbe347c5a241378a860e842ac87c90f963b7c3a6858103f604dc2c141478c2a143a0a1c34b0a6a1d7c39c863b08e904de0a1915681f30e4c1d085590a8215f41fb84c30f95034e02d814703c100162ac8edf18aa16040fd836d083605f400240b5a2d60f3a009c3870b5e02d40f080390025001601c800481a303e406880d3026e420c59f41378f7a2d5207cca1f01a203e43de853281f30344069803313c5034607c80d101a6420c5c140f981a2034c07c80ad23d227c207cc35d01a3287c2bd80f9069604dc0748571186a12743e1841d06c60d64266922b01a2414c23381bf091200ac0d4884321a503e63de80d3179a034c2bd81c70ae20d2c2c480c90726015c14f80f91326260c3568c5b1042208c77187271dd630143438175227e080c10d8445062103e607c829f87260d2c0af909f0d3e16b48a4913f18da0d8c1718495053d03e607c85918a022f1a2c4c0d3256d071e3de8a730696055c86c81c7043600fc0e8445b8f92207422d41c7872a0d2c0e392228af7034c3de8577815a281a2b1cc5b13f503e61d68543101a03e431a86370d4a155c88a83c58aae150c2be87cb1dc620340e9838b010a1b9c116882c82570eb413783870a86074c621880d01f202143e487cb0fa618d435686290ef21d3411683c502560782299c03313bd034e06982cd168111e61cc80aa801303a42b88c350f860d640c4818d08f2002423e83cc8a471284299446f9176327c42a81490a4611ba266cc3506ca1f0c61b90b309990d7601989f481a70b3406985630ad604dc1e592af06ba295c5268a5514b61ab462d88230e4e19f4602435d879615dc5b383cb069615ec26283cb0af61d342c18139026e0d741be81e301620d2c61a849d261e30da2bdc8210f96316c4c28b4a8aef2d345b88b690aae15ce27a800c8ad702b44f2456382b6000a299c09322dd14b61c9852c883b0e4c61a841506c616c209bceed21b2030405d813682b710740ad841d031e02340e445138d5a316c3da8c0481a70b340698b410a660d2c0e383930b1a0b6449889670a2625cc62d81e7104114ce4b682d715ed14c621a85be8a5b0d2c34f85ad0dbe1b64171923a8a27096c2cb815b0d8d0f764d68c5b13110eee2808bea8677207462d8bac81a7034c05689fc81a7287c06941d98aaa0e741bf854106760f720b3c3390aae0e741bf854119ae48fc14491650b8a1e0c30b881d060a19e4355872081a702b419c837f0aea48fc3c1881d143a316c00181668157076437083bb01a61bec3ec80ab1f890a16250845e807b1524184803d050a0db2287c4a108b9142604681c50fd107d60c0921503e904ce0658508802b006400a81a0815702ac09942518e02308c1288dd48197143c06581ba8a1f10bc21d843d1af510a66c48eb5085235fa284c6b11b0d13f60f9803089d317ec02a44cf85ba1bd47c9908684eb116413a8087042909d605e84590b1e462413a8214883b446c22c8840826f0d9c290851f1eba080c1b180e31082107409b44cd811a0d9a25ec64b0bb910b62d980d1047245a20bdc55b09da1ab40bd842c897731ac41187750b2512de3cd88208953123c08e44a396e608d45df432f83020cbc68f428185021de20a1c1290286001209dc55f24bd004e09d8012891b15ec0f14401882a0234200448b8126073a23dc49d02d50f5e13983d688df031442086a1031a02ba232c0e50061018e79086ef0ad2018c44a4437892e13f220acc350f860d940c4818d06ce085485944018f8603a40c4818d042a046a165c5a105950f460438030879731b41a580930fa909d6072807a842705d48d141f384ea42ca0d9c21104261de20cac7c301d231c48068e7b200d064e38686568203192438b86bb20e503de24e87c301d2064c0ca84bc8023286c08080110f8e27942c889c923d206cc4928a1d1f9627f43ab8ee30e9a157c1d5838f0e2212642c487a31372285c2a4854713ea1cdc1a4800f06c60d9402b818101ed00460808a1b0022275c16a892480230f2c00881f2879706cc4eb89e5124a162406789b923d202dc8448a1d0eae3f2c4e487bd0f4605b44fa9261142d06ce388907e8203286c0808a0703660b64492437b86720cfc4f7436f882a347a0d9c64b093203ac86f4101943606cc08043698c2218bc33b41b3940e27940d982d1124906ce24c8a07213a26e438585190f46287450b8f0d13ea0e4c0078a190ab606cc19881e70683208462d89fc864f347c4fd43258716194a0d9c37f074606cc01e42bd8526094a14cc5cb0e95040650d90ad0202281a148c9d70592279209ac4b70269085e19984ca8417126c074812083773ab476284371b1106e679689c8828f04a40a341b186624ca2086c3a324d6437442f87570219069e19f9328833b0e143b38b5504de2c62056c19d036215d400181670a8210043e687d30e921e2c0d38509081a02b44c841a797420b644c3419d837200cc00181b1034e06ec1ca86e1077615cc1058fc523821f647ad819d183a304c1f280ab01a6238c79241bb83761554284834106f6085c19d8464842f2b142a08c6483772ebc5e48ae10e260dfc1e541a7834e15040d884010f921f4c76f878b053214241a084030b02103456241a78362)) (q (ReplayFast.packedGroup 6 0x193c15b84750b9e1b6a02ec1ad1e5a09d402e81ff146e24b4280850d147201d451941ff80ba06b47968adf04ea140428681ff21aa0a0c18082d315990c0613a90d50126103c1808aed15a61ea404b86f30c6600ac300440f80ea09d21c3c40722dd0a0e32487011fce180456e41ff8a0209d422789a30696083c21a894903fe15cc4a3405d80ba2a0c02e81ad0a1a24ec53e82750c2a1284049845f08ba0d2c8258f210be504b653b807514e101760d68e1500b901d630a8093080e143a02ec55903aa150403a812d07420c2476f858103f60174184838705d209d40d1890f01a61d343a9878510360f0460c8bb9050647b2096c20f178d0386049914d01c242fa03ac2750ab214042868097037e04b4169820f1782083c5e480930c2a143c107840f179a489c429817500e904b62ac84f5037e083c174827506960e1c0ea81a313220e841848581078207ec0ba805b025a22640e5412d870e3bac60c8689050604b20f0c591179106b62a08427083206b410781e105b229020f0c5590afa1f2c771874d0f92075408b838b0e622c6c0f086e70dd202cc34684b90f4a1864315876b0fc9106621380fd04ea06b422b8a470a0214345248a4308b2101c20c91ee88af03f408b84571fce015c28090cb1635115e08b855901fa083c58d8b210a02143404b83af00ae21dc58b41ad835a083c223c2d714e506b6213820f0a8244043a5874d0ab2444c70a87cb091e045c07e8447035a015a223cedf1a3e26145d1442781fa109a21ad1cb0d7a10d47a84427841e109a21ac613056d109e796882e883b0b4c49b44198116033c25844059dd61a6451543f9a5fe2a7a13bc559074209da1e8c1810a2d0a7e343933280eb3c841e884c8802b0054909836305c200540d0921325c201d43cc418d98c606340c480e7076e023414f43f7833637b213ac2e904363854056827501f22722109cba91fce2e9207cc0ad0006084c07c43df800603e21e8c60309f50f3e2a189b8844b1b2c112438d884e3aea1aecd8f1a9a139c6c0432d84c6099c717432b80864c1a193c9d318b62772189c563141d0a7e19691de85130e1c2a181e084eb0ba4796821ba0f2086a132c5a70b4a1b0210dc0b5059a086a113c0d11391086e05a80ad01a2271400784db0aea099428387bf140a089c30a869f138a1c044fd821b080a1b5c0c0875906621a8c3ba832a84cb0eac2a0910b030227ea113c9fb2352283a10dc3271389084e4fe91a91439003e83c800e83cf02341e8415f808e073a007c0b5001e0b345e441438e02111a07cc0ad1431003e05a80d10286000c0af8459044e079c10980f9093a086c007802b011a021c13a84fc84371504111824504360a641ff85831dc645e425f8b2b00bb01745d64245859229120f3c00306aa079c1688954844f000c0af8ae50aae050c1cf8245146a089c24e80f9158a2b7c04b85f710521bc41648ad90c6e18d4353850d07890916001835503ce2a520a1c00302be0d2c567854121fe2f341d5802f06aa29cc5d0838b093a0ffc3a68ee303c23bac09c8687062603e45e3904b012e06fc25f84c10de2050c0fc402f87562644017872b0eb62224460422387561cec10dc2c91661084e16882c908d9079e624858c838f0e4c1bf87cb0fa6183c0f3417387ee0cc40b941bf871609120becaa10a1a2a720afd1cb0e021af429a87390c7611d402a86110dad04b6096877882870c7c75040f981ba31b2070c81110323b7c39481f90426473a06ec4a70ad2101c24b809308ae0fbc1f8846701c2121205ac00d1681004e02d8012801b15ac841800c814b0e341a5815710b64a5457a400d969215ac05280b516aa050c06e80f90696057c1c981e70f0a00320afcc490696295410d815f0c5a114c20c859704460fe206ec0dd0b1a46a416c897281f315640df8c4902fa293407c84f50a1a071c994424b812618541ef41c7837e31240e38b470496098c1329189012618546b6417d837e31241bf8541069605f452d85bb04361434628417d8ab215ca0a1c0b501a215ac0528b55047e0dfc1c9854110f22adc2ab81431562057c34f85ad198a165c1b582e315524b3466b82890356459431286170b8a1e0c3198623103a015418285e30d4e1a4a0a1c55706fe250c6248a2d09ea4b340d540b581a215ac052817d016a0a7c62485990e02050c0e38b4b14aa2da419c84ca838f071c5268b4d0a0203e20e3c3a10ab215040e3850126050a7e2a0858d0b3206fc5a581810bfe09520dfc58d07421504280910b0302037616c8966816b0e4c1a580b51892293c2cc870102862d5c2988b58816b05f42c680dd0b321c0405a8b5682fb2aac1bf85990e02050c5588ab30b7e1f4c3c58aa9259a48fa0b9c393086a0bfa05acaab07ce140405a40dd83022d12052c56b054606fc2b580d102fa2d545798173014a2db45b491a91695029607e83a106fe15640ea854105a62bec57f8501094a443488580850c9a20347b4805b0c2e1aa405280dc82e70d540b98af916da295402e8b4a82e70dfc2ac82d315fe2bc451d85bb22a213d40ee886518aa1d2c0b9421b94a2024c30a90370a1d080e2a08559075e075428084a5010a30a42e48f690c52189c35286a901ae15920dfc0d125822aaa0bec2a3155e05f41bf85590e02050c0df8b691696060419c8516837f0e842a081bf0a02) (ReplayFast.packedGroup 6 0xa606883830a862f4c5ab8b1b075a09bc01482dd174502e679680d102a6074c052805d12de02e44d1415780ba055c02b4167966e0b245b640b98172257a0abc0a5001a055c0b382d7160e041c588416785ae2cda0abc0a500ba00344d6897d020e26220a9ca83014b02947968f0d01a103c61d1837d03a61f243e587d3103a1d343c5830503c61c7c18d8280814b03c40528c8d14e5029679680d100ba054c052872482a72a4c0a1c3db0b7d03c679680d1077e017499d814302a6015c29f893f126a155c24180f10f06143440e88771271054e29f85550a0203c20a1c39f0746296a078c379077e045499d83331269038653d8c5b14c9017695780f11e5a038461992b300b904ae88c8363031e446c2a1841b0272439c09581c880bb034402e8b3316d20b245e7405d83a6050c02e8bd282872fac5d6810798b63b5424140f19e5a03440708a8f14d203c49598a8a81e3316c413878b0906041a070cf2d01a203842a383830e961d3440e87850f9603c42df80d102861fe44594143a2320e6c0c7911b01a2120c1e083e10662155c85e86a310fa073c095c08d108103866198f2d25660384542405d9e5a2d5c5d1805d2359041e6198a7481e330cc07892b3179103c65e687c302ea144c5d040e18f8605d45448513147e29341648a64817326b44c484b707b902962808056812f1e6c8d6405d96361e6c5d1401585c2022a006c00d05d20054068815725b5003613a805d0a7a0ba413a805d002a0d2c00780e10a0e14040068c3f0902024c5ed400d81c202e404b80a504ea005415182e9001e003413a834b0592140428389931a5e1d5c0cb816681c3025c052812a8173025c05282e904ea017400a800d001e136c1648c3f0171025e04b82e9002a050c00640a584ea029402ec54105d200540068275001e0384078810702a6140402e82a3059229d202ec2e9002a003c2808507001a09d41a5855507160a8c1d581a300ba3bac34382c902cf215c5e14153820e0384095c2e9002a00341d5800f221606041648ba0820f09d487180f082030b244c940f185d20054007800d01c2055c080850104ea0a8c16480f082030eac885818105922ea40958a6481c30ba400a800d075609d41a5800f0aaa136c0d180970b321c048f481010a0e14040708b25148e0dfc8fc805d072104061d581d50aaa1724885815301aa060458884a50ade127432384611ed1025e1748015001e136c006827502ae025c15183ab09b60404083873b1629055e841827481e303c45d1410189b605f4080415387561554159910b03024bf4164895881a711ac5e4405d9022206476f872903f2009e76f81d503f606cc069401584ea0a8c796827500ba0e540ab834b004e0d5400a81ca804f054c0b38f2d004e0b5c4a6416782a63cb4013805d15422a640b380570b7e1f2440e8c5b1c2a2a9a0b3c275153221d40ab82a103fe059c5534153804e3cb413a805d014a2b3a05ccbc90172018e0788ba8804f09d402e802721ee3bb2013c05d04ea14f413a805d0352054c0318057004e060c1e1415380ba09d4052806300ae009c0a981a98e021ee487541a18a022eb20c1c3a123520604885850105ae26b20a9c0f1174623144c18ba90712080a078c3a72352060445b8bd2817346a422d85bf1745018e01382d304ea136c02e8157072a029429e81530172018c1d783a7042502e64c9850d131e18543258569092a101c05c92d280c709d402e853d014a116403180d501e202a432f88c080c7192c1a5839500c60b14911415384ea055c0ff80a506960e542ac857d0f923b7c5e683af101a30a49138c110c661a8c0ba80d509f623ac0e681f10a720f4a076c5591182237431f402781da015c0138e150742150408382d912b1041e8d481810202442a013c0ed1c2a009a076c54104ea01740ab834b014a07fc58c8107034225645888b1502a614348bc8b0d0c96101c0768687092a060c277914c834309d402e8157014a07fc58c82a1166222740b3410784ee0ce41e1402780ba015c7968275004e2c848d48b0a804f055c57a9229004e0684083417d8a0246a45884101966e140459d40e19636140458e409784fa2c82002c543022e0e8400282110641017679682750a8206b402e80e1154228ac4a090d51536385455385570746025c37990bd0bd60404280830102f904062ab8a2b012e1bcc1c5857d010a1f2c30b8ee3080a1a241e240e180ba06b42a082750ab20404070892f148e292c86a8a4106fe06a4628857f0b7e14342478a491486024c1c341a98b7628fa070c05d165607ac174827503460a842a081ad00ba04040d481370742156404b81bf09ea1404286858126520cc41078c6b0d460c7c0708b0c841f095c59d41eb835a017408081a90ab2257c4b18097037e13d4635858126520c7c4ac41a98ab209d40d490d516422c6c1d78097037e31ac42992270d4605d41a58b0b1a3e2c7427d910f01c245cc3d841a9841e256a080c27507720d2c38087171eb206a435d84c7020104de1d0838b0ab207542be910d22161f2c3a6822d026e034a02ecf2d04ea0adc02e90d505a628c202ec2b700ba15047968e1503d6314457242838f961d347718282856f09d415b90d505a629ca15bc05d0a8215642be81eb8f963b8c3a681ea85071384374410187721c0408041ff8696472c35e8f510caa)))) (q (q (q (ReplayFast.packedGroup 6 0x52e0ac84a703da3f8c0e581c906b602ec0438508825b056425380531fc502e62ab80b882572f8408accbb0a1a045440c404b82b2331c7f1804b0176239c2c785ec822b1e0417f41038c96033205cc3a30229017619a82fa80271c0470c400b802601742a180b90256002c06a801300ba02e40148acf020615643a58edf07ce07ea081c543020604ae0958b188207040c3a5412ba2022642081cedf18222f3205cc10300160354009805d0172156438086fd073607ec76f83091631040e005801301d604ac05cc013017102de5e98f0d170d02a62ac8543015215fc1d587cb0e9a02d42a38b5680bb29cc009c0b700ba02442ac800b01aa0e840fd8edf0f06077408b8013001a0cfc4ab40b7812201742ac800b01aa0e840fd8edf0611024601482d3153d004e02e800b0026156406a83a103f61d5c76f878301d6217c0c14013802600a454f40138052017400580eb02a6074c557839f00262b1202ec05d0122291202ec00b01aa055c2ac83a103f63b7c3c180eb034e0172048c2d70839017600681ad147900f665d8a68801700f458c8029001600f402e80cf001a2b3c2ac8991016e444c6c988c102062e0c048822902c101d641087570f9601d42be405d94e600f6014800d007a150c02e811707f2455c3a6878505ae2a5c2418a9880bb002c169895c807b00f416b8a44807b24ec005c00b00ba00f207dc2dd06ae347a01ec03d01f602e4095cbcd1632075424e800d17062d540898bc907fe1e6c5d04113a3522e8205cc029159d00f6005803d00bb1274323900d1c121c0412886110baa19b201ec0fb007a024c24e800d0c2a0a148b782310812102c79e8260807b03ec005811302d204ac2a1805d044600a4006812d007a0b245918507165a146c3c180b8807b00f45d9412d85922c1202ec0b515ee2d9c02e8b4882570914529411381f600a496140fb886e127425e864b0332121c00f84670c0a052a005c00b178e002c006811301f61d4c40d82be8227044c280850d001604b2089c00b02561564089800d0afa1f2c3a68163001604ac2ac81130afa1f2c3a6800d01f629ca095c029001a04aa0b1ca75032e2c6a07dc197035103c676f881d00eb138c913400b82c601d400580f101f62cac0a2c543028a0cfc20d40fb9e1a2cdc38090f11baa2ccc1238b1081e30034582400b80ea002c7868bad07420754009405d859200161be8483000a1e0a009c37d00b9002e03a800d171e068c00680fb0a1a140407880130592150c2ac857f091e0df42a180fd03462e2400580930e961232078c00d172243c45ca400b86fa3b7c002800a80270df42a183a10ab207543e487cb01e23b7c0d9874d0b02004c0fd40fb86fa150c2ac816680eb35cc1698a4701f614342808a4300ea292207dc00d01f628f20dfc33307a106b616480b480170e842ac8581001607ea02ec2dd00b9002e02d84930f561cd439f800a8353151c580419785122f1c0a28b8283070b3405a4167850615f20b1c02902a6055c0aecf0d15bd055e0148a3482a7003455d412b94622ae47868ad081f70e842ac8379067e045205cc2d3067e4ca40d58aa68053287c00bc0b9002e04ac07d8017017200a402b856d031e3f0462982f302a6055c24888c105ae2c8a0abc5410d46237c47941538052005c05c80570ada063c7e08c5301a21a8c07d855711be261c37888270f16120c4c840fb802e02e407d812b991a015a07dcb3102ae0b5c5e6405382b2153c79584d10d363f7200bc017005202e46498036802f02e4014800d019e054c07d8b3102c612445828b230ae2059c58c83b31076470400b815d01220fbc095805282cf041c5874163a106003405c895712b6041c4ac40fb8172033c07d8167016e445c16b874b02c620742354167a106059c05c800d12f626440bec107130d059e07d80b9019e055c05b82d702c62f320abc0b9134d03ee0a980b9019e00a40ab893b061620ec0ae809107de014c07d81d082af2a240068a6114e6041c53341538aaa054c0ab8543166215fc3e4881d18b62c3a0abca4502a7420c2aa81572226150c0e980b9001a059c2bf87cb0fa61d343c58991051216bc0a989a682cf444c4bd41578052059c1a6870d07920ddc0ab843914f9059e22380b91275055e2a085550a0e22c414f857882a70e041d18e83035502e695780b8825708e421880fb8456135205cc0b9025602e47968b4905922c3a05cc0292566054c79680fb150a2fbc59680d10172420c5e441539e5a03440a98c5b05ba0ea435688230eea1f0c0ba83350651054e0a98c331799054e01480fb1e5a0344083803d86660b741ce837f1512074c01e8b30825730cc5d040b98a860ea42ab833302560b241b680f101622d8c2bf80e7031a12a2052c78509050176199803c8053287c014885d00ba02947968b6105a22f1a02ec0a500ba2682052c05d014a3cb405c80570052040688d818f0e8600640aa85df043102e606885010e490296052802910ba2f32052c05d1e5a0efc40a932e80bb0024014ca1f014a054c0148c8d1e5a017405c855702022c6c5ab911722260eb43a5848f092220742fb8bc282030b5c59540b982ce2f4a02ecf2d00523234052805d12de04044af402982a6029402e81571e5a034405c802917d6015c1d985711eba05d40be8b1105ba316c7ca82b5104105f688b833b0e95) (ReplayFast.packedGroup 6 0x46a44c480c900ae16fc2e587c882bb032402b8541025226b44b985010756442c0c0898c82af02440a3c129143905161d7855903aa14fc28084a5185217244068f690d52035c2314137868e015a097c39d031104a60138a1f025104b6064805682573cd40054129819204a43808e151baa04ac00583171bda002c04892b91ed504ae3808dd50d6e1bdc3238249089a18443374129825247a42bb412980161c0428c86fd1baa1254397831d1069032600180c9001503ee00589d5222a26d2075c58d0015037632b800a803f03ac0a485c701ba007c0c240eb90aa0a1c1b1839703d2200476840dd8ae205540a485c704d211f2054c2af0151034e2a792a2817b075407d40b787060ba410e90290f2e01e2054c2dd074e0cba052c3350f8902861b1924e80f31d3c11e405d9a3e06040ea837906660b7402e405380a643ca02dc49d097a03ac3258487086e01e2013c01323d2009a009c00501f2004a013c0050122281c00283df000a024400982750ab227d41bc81bf13f9004e00280391866016c79680050122281c009800501220a42009c027256a004a013c02700b7001401cc0911391009e00282750122009c4fa80e7076e00140488a07097a080411981750e0e27f2013c0050122089c957802680531c041b4825a804f0e14002812d04ea000c04880e90f8630d424e847b02420e6c03480b108e6009c42786330052283c4df88c906d900a60968003012220a4410874d03c626ec4da81071365009e4f489e313da041c4f04013800a02f4001849d01d21f0c61a847b08920d64034852f07be004c2398ed1032a185495282c08027000c04885750f7e14044f382c913b100168418004801f072c0e780870471001614e8013001e024c00280a50ab2059c2a1800b0052051c8258407025e016a009c039001e029400580ad012600a40a383ef07da1024205844d047200c434a83710d46440c6db400f800a059c00580270142004c26d800f07e602da009c167014a001401380a10a86002c1f980128143009c0028167014a028426d800f0152123c42583fe815315a41d785590a8615fc05487e70f9203543198c81093a3822050c6ed004e0014052855902ce028440e80d28143150c3e4805b83c215f2013c0270073001400583f31799009e0b380a5000a31b42ac8543093a009c28d874b0ec61f24408857f0afa2f045aa8ba1170610f421d8235066a213413540278ab2150c01381970af9009e1d787c90f963b7c40e81fb21ba0354319900d1c120c92002c29d014a009c24780dd0496001400583f3074215640b3803900b602845f58b95038e143461240a1874215640ef883d17ca003c280817280b704ac5f54039800a059c2a1803900c6016c050800f0a02141c5ed40a1971e14345c4405b82ce04342e58782807302d40a28b60800b009c24780dd0496002c1f9802702ce31b40028039172a06643c28483176500e6636848f02ce150c03180391712066428383ff172100e60cc8785021900165b380b5000a2d22013c3a102ce0df42ac854303a6068c07e92d90afe1f243e587d31dbe1d34771878b0b02455c2c181dd00b604a401c80a1026e0a940af8eeb004e06cc3bc86890aa60c6416f41378f961d342c187c91dbe160477183a106fa15642a181891dd604dc25f8026826f0e842a18189026d03761d0816706fa15642a18331259643ec1b640a5853a002c2008acf014a059c005840107e603742aa85570b52003c7868abe81bb002c20083f3047e059c1be80dd012600a430a81472096102420591451e7a1e148d383c081bb057405a8abb001e05ac283850115b5029625a800b0802059c1f981570aaa155c00780dd157e06640528aca82af059c005840107e608fc0568157012600a40a383ed07de1024205844d00621a541b886a303060ba4935822f217a0aec5654157847e0df40cc8c6d0f0a0f045578ae515760df40e9819d02ae1d2c40892450b05067617582ed22750666005874d1dc645142c18eeb1e8a34c20cbcbc10a0e2f220c4c3830f9649a43e940dd95da0374574416b873e05ca0b3c00b02ce05a640f92c481c708d40714157875a20ca071c2dd066a055a06fc25b0fb23f1407180df0c5e06241b3821511a1059e8418a73053a0b345294163815a11920b0c4af07e1057e2a083a10ab207541bc92d90afe0a943e587d30ece3b8c3c5917905da44da0abc3a703e9054e3808442829715148624089892e022209dc49b02d50076386801c825b02441e741278ab204ea08ac0b5168503b613f800a817b0ba410d400f85d2003a019c1a3006502b605e81f28123068c0564063873e1cea02ec3a50b3d012e1f18eea8017420c005402f82be0742005c09100162c62014c6150509004e0318bd6801702440148acf00162e842ac89910a8223740068b830026015c8788bcd005e2d5431f80ed000e123c0938811057d004e16e83a703aa347c8d48757179a38540ce400b801a02445c18029159e002c0258bc902862f1c0ac8fe317423eb48d4821f00262f32025cba100962e0c5e382bf0d22205c3b78381043e0172048c09105a60b644ae409182a6002c169800d160a1504048814b16561a441458b0e812300341698b0501221564005812d164604545954153801a0dfc048855905a62c1459681bf161d052e0ac8cc702963f8c1f780bb0b1d)) (q (ReplayFast.packedGroup 6 0x74c00a8555054218544c883a3114e1be493586f10c66123c2f584dd0ce2189460c810510221e940518462802f0184005801300ee005c00580130252045c8cb8ae480ef0054030800b0026168c04580130252465c4a9821713190186015800b0026168c00a8507009601841c280030a8201dc16c8a7080ef18540058013002a000c8cb849520161894374881101e228d2030c00b0006004c49c80610b4624da030c61500260e8c37c848f20160cfc293404b800604a4544403d82262b3a015c027005602cc01e85570096150c2be87c90f9620743a685b5010a01dc030812918b60c9c88b891e810b155c2a1857d0f961d342da87d30f161f2440e80030252029415a878f01f60c4c2c6404b80c200ac01e85410aae15f43e4881d0166000c62d89b3011e012c517403d805602cc01e80850166000c0948091137d00f601580b3007a054409488ab1886280c0978a0e807b000c09489bf14de29ec0ec858d007902ce0598543002a310c3e5874d047a3b8c15a884d1dd61a1c17780b5816e383a059c0150aaa004c0058273000602cc05a83b1071e15042be87c9103a3d0462d909b145d02d605980150aaa000c09485410afa1f2440e8c5b01c20b6449a40b3802a15540058003002604a453785410afa1f243e9881d0f16120c2d180e0810b01dc042815080ef004c03b858c814b2484241891e810b04a42aa88ab125644544ee4077871e1bfc621403d800604a449f82d7149500ae00180c91ae6015c03b803d06f200aa01ec013000635cc06480570aaa15f43e58077014a002c3e4881d18b63b8c042838f1e1600f2052c0c900ae024406940858192015c0a18bc680ef050c0594061802a0f7a001c1290066000c009812901f206e2025cf2d0025000e001804b05b2004c00580610b462b3a02ec2d915ad012e001854103aa00542aa801301da0a8402583af235201740428f5712524b642bf80770bd61a9406b87c91dbe489c0bf84e50f4a186c31c87f10eca09c41bf8778810b017400a804b00ea3b8c8d4800b00260a8424781450c962eb48bc854f02b231cc0668ef280ef00541d7855500260a84042857e80bb002c0098015009646a42d18ba080970b640058013002f168c0454003804e005c00180170026012c00b805c80973cb448c402b867e02e200bc0130016005413980610b46005c052802b074602d44a28541128e1ab4479804b091e465403b894e816b005405f80a58026002c2d18017002a018413981291302254c4cb85410742263468f81810eb6442c12a88250a02123c8ca83dd00ef040c6264017802e004c0058061002a01dc08389470026002c00a807706f20ba400b80a50a820e5c0ac827300ea3b8c37486e70c4a1a1c1ea8296814b00540838143131101de00b80130016018400a802b8056252200bc0150aaa004c00580610252254c1c28143135a324c4cb81bf1319000e00189a2802b002c002858c802704a40198013002a04a403b80a518661634064801713d101de0098077210615aa03bc077002600540688b55020e2d2203bc01300ed02960098015014a03f42c680b4814b009c05240b58252005c4e882d713c5029600980eb1235004e0948033059e004c00a8c33124a420c009c01305a2281c00982d1002602d400a80d101fa002c2c6812908d62e8441186ad0eea0292009c0dd0252004c49240dd800a002c2c680b5002a03440be80051321034e0a18a16816b04a40198147016a022c16881290026269a05ac0150e1a0372059c12917d5022e0948bcc802b009c00a8aaf002a00e40458015016602d41d685410016163451a8ac518b61ab441088f30e9a043c3e840b5802a2532045c0150072022c00a80b505a2324c56740b58016163456f82d1210616fc3e4881d0252135a059c01502522b92045c0150252022c0198918811700540948953075a012c095894e8097002c2c6812912a615042808c290d5a251a00ac04b0ad6012c1ef80150096022c0ab86070eb620942ac83ab0de618d406d8cbf0bd61d5c0ea86a50a820acc04784dd0ef602cc4dc408b8096055c0968541011e2492025c00b0b1a022c05a800b0b1a005402581d50756181c3ab800b0b1a036c65f86a90d4a1d6c41285590de618d42a082b309ba1dec05982d10d463b7c3e48c6701a502ce771874d07161f447758c19045a02ca069ca7d0bde29ca025c6071dbe1f2463386070eae3b8c0948a8902ba012c5f040758ab201d205ac0b50016163405fd1a9130d02d609489a6802b00542b5800b0b1a022e03b91a9169102161c2855903aa1f243e5881d01e206cc77186f30de2021437386a90d4a185c347872080ef04a45b34015825a0054005812901f1018e0488924802b02d40948015192603e202ec1572352247a00ac0b5002a0b342bb4015802a05748d482d1174100562a0801500560174031850712d501761cb80d3017e05642a786150eaa0dfc37c86e700c6123c34380f109a61e0c25581ab030a022c19881cd00ee45ba015d1a9130500561cb80d3017e136c094899700ba26042d6852d00560054636405d825201744c6415d82520b445e640b3816617142b240b582ba032402b815f02ce2d840a180b482cf032402b91a90a820684159415f8a8204a40af80b502862db20afc12907760aca0aec0c900ae05740af80b5028625ba0afc0c900ae) (ReplayFast.packedGroup 6 0x25c11a8116803f007c198840106960d340b4804b00461964070811701d6034446a8090807b0c3c4658248803f007c0c881c303160854846401f807a127409180e5003e12bc27b8125018a0724106807108220fd2038c4af029a154446b403d8ad202b4049808703ce13c422c84af21ce083427c82e5082206041248224801f02b4046858f039602b40f3808d0b1e207c0078551007a12bc04384f700e2083418784df0a7611dc33986c90ce100f605681e7095e02342c7820d08d203fc1b08373007a137a0c0c119095e023404390e707b20d6c01e829a82ff0b8c1a5822082fb127485b404588a201141fd406f86ca496c037400380062a320b9c00309450046001801082d7000c4e74167800643d20afc0032469057600192b082b3000c94141578006498a0a8c00322f9052e0019022828f000c8f841458006400a0a1c003177504ce0018afc825f000c55a412d800627aa095c00317e504a60018b4e823f000c536411b80062df208bc003174d044e0018bbe821f000c5f4410d80062882083c003176d04160018bd08207000c5b540fb80062fd207cc003167103c60018aea81db000c5f640eb80062f52073c0031591038e0018abc81c3000c56a40df8006283206ec0031611036e00189f681af000c5cc40d380062e6a068c003170903360018b9c8197000c50040c9800628a205fc003137902f600189608173000c58940b780062a9205ac003165d02ce0018b1e815f000c53c40a980062a1a053c00314c502960018b648147000c52c409980062dba04bc00316b502460018bd8811f000c577408b80062dca042c003167901ee0018bde80ef000c5934075874620e2039c6e30dca0152037c359204d018e2258e2880c31534674404b8006008c0258ad5170a29e41c18bd516b60eac03083f3163e09bc05e8ba680c3000c0118a79170a2f540258ad516b62f641c18ba70d5a0eac05e80a906dd012e001802317aa3cb40018b5b0802000c5d38b8514f2074c58f809700962f6202ec00316261ab459c40238046000c38090ad07e606bc02e404b8e02037c23c4023800642b45c990ad0096008c00190ad1e1a2fa202ecb2f05922d92025c003059a0a7452c4023a15a008c166804a8047000c5f8805b00a6000c5f68a870ca22d940118ae280a7000c5c9404b80062d941db80e7046e06341eb811f023614a428f8279085900f608c925a80471d5414c810d1dd621348e787830d0e0bbc17a80f10169007e10a8124802b002c02b911b002a4462009c01f0016015c0098032803f007c005801300ad007e0058057003e129c0118052803f007c02587851dc60b5c001803c8097000c16b8b0909062c4a01ecb0919762cd2018c133019600c40dd84331d6100c621f81f6803f420c000c0010016015c00f830f10aa30ec01886cb0d9a49da018c00b00ae163c44381cf04f600c4036864b1129007e00580570002215461d8ccb0b1e222c0184001803e0002015c003005625c2000c00b00ae0004009c5610b090006005805700261af41de830f0d721afc42a839703ae113401e800100c24a5a000c6811eca000201ec00b00ae004c42a8397036a163c0258ff9007a3b440e4852105e20fc404c403d807a071403d404b800621540058057036a163c1cb81ed039604e491a902300c5004e42a800b00ae0e5c0eb80a700261a04037804b03de07a47b2852511d6070487883bd00b9004e005805710aa0e5c0da858f09f6443c4758ed10826004a031c00312fe262c0a589aa80033e7400082e680c31844365926e80bb0dd433f86db24a20a52025c19100e613ea01ec39703ae05540a480130a6e0b9a009c155029202ba005c003001643a48d28003001643a44d2400ba142000c009800b1e5a2af45be91a91c2a2e72009c00b00260ec442d40138066002c0098f2d00062b8a009c003070a15740df8bb080174284001800b002604544b8803980064692009d083002500ce0018bca8027000c0058013234a000c015c2cd1329004e001897f05a22e12005c00b0572004a00ac359205d004e0018b65002a0b44009402780062fc200bc0031761004e0018015070a002c50f89b113160b7419986ad05920d4c4b088111e6a004a00ac003001621745e54013997626aa006c0031349002e00582d92142000c00582cd12e1002e850908300062b544ca800316b6036c0718ba6800b0d647ae400380263cb40058275002a0014006801321aa0e4c0948017004e000c785882118b6135c16c89468007009c0018a34804f002c00682750026435400180050a82005c00a8393235201d4785893505b2299200bc00b04ea0014009800d21aa0e4c094804b1e161d5c00b805d12a5005e0058275002a001400990d50252347c4c681171751002e01381290066002c00b89f48017004c00585a30056002c01c801700262e0c08b9197157500e600b897a8057004c00585a3002e000c49982d914b9005e013803d002e00ac00980910192015c283806100c6284430a803913ae0b5c3d78a070c4a192c386866e807302440098039140e0e3c78583408073004c08b91970071018e00b806280c3024400189b8807b055c00bc00b0026168c030801700ee0054009800b007a041c08b9197158900f60058013002e465c01e801480ef002c00985a3005600542838999002600ac03080170a86))) (q (q (ReplayFast.packedGroup 6 0x2cc79682c7012d032609a8f2d08de4ad444f802f017b0b34027406da01e4164079905680c3036c04b82c70165017e300843708fe148a02ccc33001900f63fe803c80a300e4009404785aa0362018c2cf025d008600682cf0149007e00f84950041007e02f801f02a201647158047019d007e00f80c90041007e02f802101fa052c579870b0c2a01443d1849f02460d3c34b839305c6007c018832b00d9017e0578fa70041016607e80af00b1014630a888d0e16166c36e836900be0472023d275021201ac6dd402182fe060405e80110102354c023817f0042004405e82d9178e29cc1c5813e808f05fc1a781110302060c0b280111f1a153404092f700c23ecc02380511a8d00860bf80fd0042061402cc041069d00860c0817f0022020405e80ef0302060c0b2817f0022020405e80fd0d3e01640108d75040a042c901805680b3152c0c180fd25e201647d9805680b305fc00880810302042c6b580591e4240543668148830b05fc0088081017a06046a94183893204460bf8011010202f40c080fd008203ba067ce2b0222354a05ec17f017a0042053c0cf1f56029a0c0c0fd013a05fe0bf8fa5015d05fe24c80ae82e31b542c34157859e0b5409940afa106052c07e80af00ae0b640ab811701c246a470a8090815f0b64878815701fa010400980e1015e03440488007020a151c165874a8017002c02b416993820e3c1b2832282c3379c0848db082af42ec8418f2d0295055604886ad022d053e11a80831a9105360a682ad055237e20a6cdb3055636d20a4c10b06b905163ab8edf098a1e0c0d8413f817e020c0de40ed803603b208fc25d20be097a08ec67b09d103e6160835101f203d474882431cfd01ee21e807a8217142c03d41018a0601ea07fc42300f503e621d807a811b0524046401381fa004a022c5d1008903d6217807a805f00bc06f40db85a60b3409940bf8a2201ea04dc6b911950206040807a804302fc6a040198032008404d40318062117c03d4087810e3e02029c03900a50326325888c817f04440858da88107020c03d407581be032403a80be8147028c06d80de81e70994079406588ba019403d40c381a203ac061809081df0d3c6a9407ba17601ea053c33d16e9028e1a2834301a1000e00180a3014d000684e90e9000101b604a809d00da1152072c01b00ad036605b889f148901de03b80dc81871fd408b40b5803603aa03cc11718b60242032c0e501fe03e408e8d8080a3030c2018bae807b21cc126886c80373cb400d402f81a2041443d81168037006c028889f029500ae0158097075a0242015c3a3073e022a00dc0a900ca0e140e9801705ba00ac008805110561d2c01782c3004e0ea43bc826d01de043c00d83370ca204f403c821d0ada0364003807b014a02041379249016a05d41c7803d052d03be01580651e1a02fc43d811e809f04b4027810280cb03bc029402f81de014c015801100ca20ac3a68785005d01960158f2d01de0192051c13f01ad0196051811f069e462489e4051801a014424e806480a301440068c33006603bc0158053002230ac0544051801a30cc019805102ad019607487c300ca0482077c0ef00820a7405240ef808230cc1668032808300e4006402ba23600ac0c781cf0396010407783cd02c2111407a823902024acc0b8402b831e4acc6298c8d028a23ac45f802b191a314c0c7814511d622fc0a541458d96063c88d814520c6162c29084710419051662992b3191a052c015412386d20af206dc33f01b5047607f84251b1903fe07280f90876108c6c140f9887e10f41c640e588523ad4220842b1d6d033e1bd8fab13e1007e82583150bae007a056d1bf072603140f4814f02c602b2061c40302ee2b8205ec345067a2e82056c11d072602b464f81e907ca01b480340ab828a028c049cc2b0229023627985670a9a16ac0aa88410e8101de03b808d1f4e024c54e870b148a04f417481a3215a250406783f91b2a367c0b6850b219a2a8a049cfa70e160ba40d180930a96418486690ad0a52015c0bc80ab0f9e1fb47d48240815737a42858b2281273e9c522813d05d2068c0b68093164a2c440bb8337215a048a049c13d1f4e03fc58685111bb1023603b8a45016e04f48e7874b1dbe023404290f101f2347c05c408d827a473c3a58edf231a02e203bca450126030c0468077186602aa03bca45017a053403b80e510550536522808d027a142c04080f90ada02e4055833720ba0ecc8c840e5943e021405c874b0ee213b406c80f8818742b42b387a1029a024c07280570e063e9c5228b230a22030c58d414d8ace024c522813d05d2068c2fa870f02ea05b47d3809d033e0cc459185110247257c040905c81ff1a4416e83371e290396282850b1f4e2c92061cc2d166d02ae05982e9148a0e6461680ab0109024e522813d05d2068c6ec816d0126159c3d04093948a397c046c7010e1a021461680b280e3157c1d791c503f1016e19b82dd0d221db2027c12910f6045201fc041007e2bd2017c017081a00ca00fc04f07f9003e24e800f003e048c0178124801f02b40f381db011a105440f80870126003c841801f093a016c025839307d63074186920906220fcc0bf8843089a183433883bd051d003e00f80ad0ad201c424580c303ce116400740c3803e073c038c0ad0b1e0234061908c8047) (ReplayFast.packedGroup 6 0x5400880131e4e0e6c00780010336059c8518dfb02e60cc402f81330172017406e8127099d005e00782c70149005683c8003001a005432d861d001e428c24e8017219e18c42eb8ce501f1005e00a830f0cb61c3436b8003001a0074054838b0ca20054187838f0c5e189401a865b0e1a127434386eb10321ca40f180b1002e1364032806f1381005e34a852b0ad2154477d40158e1a000c0069083093a19dc308860d002241e400a8013071e0c8c1b583650c4206941e385f10fde015200ac70d0006003424e86770c223c9c1b1809f044a1b4c3428186802702a4007801300be021405c8c8501b9004e0548013058e0452009c001058e087c009812e801f000c14e800c8013001c8418001020e2b7c08680fb190a035a003c00b001e001c0548003001a127414e918f02a2002470d8c79049e05cc0118e2f059a04b4094824d0002354c021804f24a205148c640098002003c0038003001a127414e918f077a05441a78015016201d400c86150d9a1b5400b91cb0966002401b40199ee22fe41464015869e000c006849d053a463c1af8121024a013400a86d50da21b2c7b880430cc2058c338837105250056001800d00020d3c00b91cb0029001e00780110006003424e829d0032022400d80bd000d006e00180ad00190066001800d018a1274092839700060034062800f0032006c8dd81628037000c181800c800f000407080910abe045c0bb800f000e034401780c309760ac435185c10151005e24e81228017000c005800c801f000c006800f00170a74030400780920006001800d000e30cc000400780160d2c0034001943e009c001800d001600040548a1f1e5a00ac198838b002e007c1e087850e9a473c09c851d0d0e127401080cb0e8e03a42b8801b020e050c662915503c9008662d80ec803f045c0488c5b0169005e005800101520e2c50f8f2d00560cc4413878b078200ca005c017143e000c0068f2d000e3b64015849d000202a41c5801f004217cc8ea801b001601b426288210f0a0f0403c401f802e000c006849d1e5a007c010d0131ea6019200fc003001a001c76c8017143e05440ad91a70be6003c03640178006003479680071db2417c30a801702a2056c005801f02020fa200fc003001a001c76c8f2d20be002c0a88a1f02de1b2401d815507960b340814017803e005c716401f8006003424e8e2a802f185407f807b01ea354c00386151db2005c0318453205a202c74f40178c12000c0068f2d007a3fc407b806080173cb407582cd0131001e003800b0326000c0068f2d093a00a4015815f0022000405485490716074c00f8097022e0344048927b05ba0a9c90890c301d6005c0168104803f0b3404940178016001c0c9834f02be00440008f2d1c36008c16680aa80170004001800d1e5a420c959804a800f3cb403080590007007c841801f000603f41c7870d20ce0082001c0030072004416a80768007007c841801f01fa01140018007007e011a003c003003e1c34012889f0022002c003803102ee005a023c09d012a019c0349220800f03f40b291fd1a8d000e00f870d004a03f402291890072077c24a8003000e1082022c01f01fa227c00581670336351c01f809d012a019c24a8160801703f4022800b00fe0042022c07d2106004444d80808007000c0234041894e09242ea931700e6187c275403d9d46011474f40078cce05a2001c49d09320034057849d093200340018157092a127404e80030932003400880410102021c003808b00d604542af838f068604a411d88d5036e02a402b81390282462408184ff007a04da003c499093a0b3c0064003893a126400680110006014c0548087004e321400b40038b86127424c800d0082021c00180a3000e0b6402b8091022e235406840879c2a126424e800d23d2052a035c2d9012d017e06c80b703be1ef403b4051825204540458193190a04ba027c2cd025d01260ac815d01c100560b383f68027022c17c8128800700340298013008200540018f2d001a0b440274003802a004c00181050122045c06f817b01c90056057800c802701040068013021e014c78680a88027005406881050d220e14001800d0026037c0a0809101c2028c08b918d05ba0bf200ac2d90019000e80c8015000600340578011010202746ad403782ce107a00ad0f10006015c0068009020202bc0864009817e042c095400380060fcc3808dd50dfa00240be836306b21b3436291fe8007000c878870100be12740a980870dee105a001c003076a028c50f90f10336059c1a78de4800743c450f80150022059c0cd8002802b43c43809083035e012a004c49d0261000e0b680031b9d001609f81068003227c01b80090002159c2a68015011a201476880c101760d9c0024009806e227c0288009001900de01b82b9008203240534037913e007c01b806b016600342a685670162227c12c826304ce033c06380491b3605c470840cf84c609641a7832d24a2381a059c06b00fa00dc062813b014f3cb4059406b806e029c0628f2d016603147d68f2d113e1534035834f023d029e008889f001a033c0778345014d00de44f80db01e63b4c01b40f3913e036c00f800c81b73cb410580c90167036c059406b80d60464103901b0a2a3b42067c0cf00d20c1c8dc8804819f159c80d8f5d00ce0d648de40b3913e)) (q (ReplayFast.packedGroup 4 0x3c05282c70002051c8418011002e0754002808501ba0e1405c82dd04121dcc3bb87670eb60a940fe4005a1060044001800d093a1c34009801502ea19cc312860100020014073907901c60e1400b801d04a60c3c32880a9095a04f402d80090d2a23ac6a540178002003c09782c700bd00160ba817720f2003c001800d002a04a4089849d0e1a004c33a860d0c0219cc08d80050152007416380b8800b0e141a18003001a189401a849d105600143a584a71dbe30442b4820d01aa026c7e0900d0081005600b8013002a420c008801b02f2005c00d80190225006e00080e680331c34001800d0026180484180110106005408580710e1a49f200bc70d0006003400986012106004400a810b093a19d4007800102d6066c00b808b0d5a027c3668e00802f000c006849d0e1a004c33a800f20be0004841819b02d618040088015021608d46fb4015800600348418011093a1c3433a8601001e000404c81670336417c0a1814f029a08d419e8ff100ce37d46f88df309e2416c83c86d301fe0bdc069401380060034841800f000218cc00a801102ce1f6c1988349002600740548051028e006400b80f101a632140a140178002156c00b80e70562046a00bc235002d0066000808f019a049c1584017a3024a42009c0170e1a18cc3ed83492106) (q (ReplayFast.packedGroup 2 0x143858000800b162c0004003893200060028001000600341f98006800b002c000d1e920f21c34001800d00261804841849d0ce600540088083000a18940078001002e0074129830f015219441c580510032039c071813d00b6002405089c0803322d4066811b0abe0cf411a88372552002416d924e802f) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29032 : (runProg 6 (evenMask 217) (s29032,get4 s29032 0) p29032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R Z4997 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u39 39),Z5968,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),(R Z7381 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z159,Z4211,Z159,Z159⟩,⟨(R u24 Z1098 24),Z5156,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2023 103),Z6270,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),(R Z7530 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4602 u38 38) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1342,Z5432,Z1342,Z1342⟩,⟨Z2243,Z6524,Z2243,Z2243⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z531,Z4837,Z531,Z531⟩,⟨(R u29 Z1505 29),Z5598,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6849 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5037,Z908,Z908⟩,⟨Z1822,(R Z6004 u108 108),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4335 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R u120 Z2075 120),(R (R Z6316 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2997 u126 126),(R Z7690 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4740,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R Z6576 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨(R Z564 u91 91),(R (R Z4869 u38 38) u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1556 29),(R (R (R Z5654 u38 38) u91 91) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2504 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4014 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u91 91),Z5091,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1838,Z6062,Z1838,Z1838⟩,⟨(R u120 Z2818 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z284,Z4466,Z284,Z284⟩,⟨(R Z1198 u88 88),(R Z5247 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6352,Z2156,Z2156⟩,⟨(R Z3051 u91 91),(R Z7793 u64 64),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z475,Z4769,Z475,Z475⟩,⟨Z1425,(R (R Z5512 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6720,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3424⟩,⟨⟨Z594,Z4922,Z594,Z594⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5708 u38 38) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R (R Z5118 u38 38) u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨(R u120 Z2872 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4519 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1286 93),(R (R Z5279 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z6422 u108 108),Z2198,Z2198⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z502,Z4808,Z502,Z502⟩,⟨(R u93 Z1488 93),(R (R Z5552 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨(R Z694 u16 16),(R Z4967 u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1712,(R (R Z5760 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2574,(R (R Z7277 u64 64) u108 108),Z2574,Z2574⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z776,Z5005,Z776,Z776⟩,⟨(R u103 Z1797 103),Z5974,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z7401 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z174,Z4227,Z174,Z174⟩,⟨(R u24 Z1108 24),(R (R Z5164 u38 38) u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2027 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2952 62),(R Z7546 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u24 Z363 24),Z4651,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨Z2249,Z6536,Z2249,Z2249⟩,(R u120 Z3299 120)⟩,⟨⟨Z539,(R Z4842 u91 91),Z539,Z539⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5608 u38 38) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2485 u80 80),Z6857,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3927 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u84 84),Z5050,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨(R u62 Z2752 62),(R (R Z7435 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4370,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1154 24),(R Z5223 u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3016,(R Z7740 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z408 1),Z4745,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5472,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩,⟨⟨Z569,Z4883,Z569,Z569⟩,⟨(R u29 Z1566 29),(R Z5662 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6984,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z993 20),Z5096,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨(R u120 Z2822 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z294,(R Z4475 u91 91),Z294,Z294⟩,⟨(R u24 Z1203 24),(R Z5253 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨(R u124 Z3083 124),(R (R Z7802 u64 64) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z486,Z4773,Z486,Z486⟩,⟨(R u124 Z1452 124),(R (R (R Z5523 u38 38) u91 91) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6766,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3434⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4928 u38 38) u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5719 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7106 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R Z5131 u91 91),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2004 103),Z6196,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2880 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4553 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z506,Z4815,Z506,Z506⟩,⟨(R u93 Z1492 93),Z5566,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6809,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3559⟩,⟨⟨(R Z718 u80 80),Z4973,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,(R (R Z5797 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5012 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),Z5986,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7405 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z182,Z4251,Z182,Z182⟩,⟨Z1139,Z5178,Z1139,Z1139⟩,⟨Z2048,(R (R Z6305 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u62 Z2965 62),Z7591,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u24 Z372 24),Z4671,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1356,(R Z5447 u91 91),Z1356,Z1356⟩,⟨Z2257,Z6546,Z2257,Z2257⟩,(R u120 Z3310 120)⟩,⟨⟨Z547,(R (R Z4850 u38 38) u102 102),Z547,Z547⟩,⟨(R u93 Z1529 93),(R (R Z5619 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5062,Z934,Z934⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7442 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z247,Z4402,Z247,Z247⟩,⟨Z1167,Z5228,Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3022 u60 60),(R Z7748 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4754,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5480 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z6630 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨Z580,Z4897,Z580,Z580⟩,⟨(R u93 Z1581 93),(R (R (R Z5675 u38 38) u91 91) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z997 20),Z5105,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,⟨(R u103 Z2829 103),(R (R Z7465 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4491 u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1209 24),Z5261,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2184 u108 108),Z6392,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨Z492,Z4778,Z492,Z492⟩,⟨(R u29 Z1473 29),(R Z5531 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6780 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3456⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4952,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5733,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7181 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4170,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5138,Z1065,Z1065⟩,⟨(R u103 Z2010 103),(R Z6206 u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4567,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,(R Z5419 u91 91),Z1321,Z1321⟩,⟨Z2232,Z6440,Z2232,Z2232⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z510,Z4821,Z510,Z510⟩,⟨(R u93 Z1496 93),Z5576,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3572⟩,⟨⟨Z722,Z4980,Z722,Z722⟩,⟨Z1754,(R (R Z5810 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z7321,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5023 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u49 Z2687 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4326,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1144 u88 88),(R Z5210 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6310 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2982,(R Z7611 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z392,Z4734,Z392,Z392⟩,⟨Z1363,(R (R Z5455 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u45 Z2302 45),Z6562,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩,⟨⟨Z560,(R (R Z4859 u38 38) u102 102),Z560,Z560⟩,⟨(R Z1552 u126 126),Z5633,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2498 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z5067,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z270 u38 38),Z4431,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1193,Z5236,Z1193,Z1193⟩,⟨Z2146,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3028 124),(R Z7775 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,Z4758,Z459,Z459⟩,⟨(R u20 Z1418 20),Z5494,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2326 109),Z6664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨(R Z588 u16 16),(R (R Z4912 u38 38) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5692 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5110,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1867,Z6136,Z1867,Z1867⟩,⟨(R u103 Z2833 103),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z305,Z4515,Z305,Z305⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5268 u38 38) u102 102),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R Z2188 u108 108),Z6412,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z498,(R Z4801 u91 91),Z498,Z498⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4959,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4197,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2895 49),(R Z7500 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4595 u38 38) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1328,Z5424,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6500,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3259⟩,⟨⟨Z519,Z4828,Z519,Z519⟩,⟨(R u29 Z1501 29),(R Z5591 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),(R Z6841 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3589⟩,⟨⟨(R Z747 u16 16),Z4990,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u102 102),Z5954,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),Z7328,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3852,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),(R Z5001 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z5969 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4215,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u24 Z1099 24),(R (R Z5158 u38 38) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2024 103),Z6272,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2939 113),(R Z7532 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z357,(R (R Z4603 u38 38) u102 102),Z357,Z357⟩,⟨Z1344,Z5433,Z1344,Z1344⟩,⟨Z2244,Z6528,Z2244,Z2244⟩,(R u124 Z3296 124)⟩,⟨⟨Z535,(R Z4838 u91 91),Z535,Z535⟩,⟨(R u29 Z1506 29),(R (R Z5599 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6850,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z5041,Z926,Z926⟩,⟨Z1823,Z6006,Z1823,Z1823⟩,⟨Z2731,(R (R Z7419 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4336 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1149 24),Z5216,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2083,(R (R Z6320 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2999,Z7699,Z2999,Z2999⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4741,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1380,(R (R Z5464 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3328⟩,⟨⟨Z565,(R (R Z4870 u38 38) u102 102),Z565,Z565⟩,⟨(R u29 Z1557 29),(R Z5656 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4015 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z5092,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z285,Z4467,Z285,Z285⟩,⟨(R Z1199 u88 88),(R Z5248 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z6360,Z2159,Z2159⟩,⟨(R u124 Z3079 124),(R Z7795 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z477,Z4770,Z477,Z477⟩,⟨(R u20 Z1427 20),Z5516,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2333 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨Z599,Z4923,Z599,Z599⟩,⟨Z1645,Z5710,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5122,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6182,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z331,Z4527,Z331,Z331⟩,⟨(R u93 Z1287 93),(R (R Z5280 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z6424 u108 108),Z2199,Z2199⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z503,Z4812,Z503,Z503⟩,⟨(R u93 Z1489 93),(R (R Z5553 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6799 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3508⟩,⟨⟨(R Z695 u16 16),Z4968,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1733 u38 38),Z5768,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2575,(R (R Z7293 u16 16) u80 80),Z2575,Z2575⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z830,Z5006,Z830,Z830⟩,⟨(R u103 Z1798 103),Z5976,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7402 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z176,Z4231,Z176,Z176⟩,⟨(R u24 Z1111 24),Z5172,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2028 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2953 62),(R (R Z7551 u64 64) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u24 Z365 24),Z4652,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R Z5443 u91 91),Z1353,Z1353⟩,⟨Z2251,Z6540,Z2251,Z2251⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z542,(R Z4844 u91 91),Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5610,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z5058,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7436 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4374 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),Z5224,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2116 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3017,(R Z7741 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z414 1),Z4750,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,(R (R Z5474 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R Z6600 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨Z574,Z4884,Z574,Z574⟩,⟨(R u29 Z1567 29),(R Z5666 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z7008 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z5101,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4478 u38 38) u91 91) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1204 24),(R Z5257 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,⟨(R u124 Z3085 124),(R (R Z7831 u64 64) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z488,Z4774,Z488,Z488⟩,⟨(R u124 Z1455 124),(R Z5525 u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2356 109),Z6770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4930,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5720 u38 38) u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z7151 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1013 20),(R Z5132 u91 91),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u103 Z2007 103),Z6198,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2883 120),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4556 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1310,Z5298,Z1310,Z1310⟩,⟨Z2229,Z6432,Z2229,Z2229⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z507,Z4816,Z507,Z507⟩,⟨(R u93 Z1493 93),Z5567,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z6811 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3560⟩,⟨⟨(R Z719 u80 80),Z4974,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z5801 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2586 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5014,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),Z5988,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2668 124),(R (R Z7406 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z185,Z4314,Z185,Z185⟩,⟨Z1140,Z5182,Z1140,Z1140⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z6306 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R Z2970 u60 60),(R Z7596 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z380,Z4675,Z380,Z380⟩,⟨Z1357,(R Z5449 u91 91),Z1357,Z1357⟩,⟨Z2260,Z6548,Z2260,Z2260⟩,Z3317⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨(R u93 Z1531 93),(R (R Z5620 u38 38) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,⟨Z936,Z5063,Z936,Z936⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨Z2787,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z249,Z4418,Z249,Z249⟩,⟨Z1186,Z5229,Z1186,Z1186⟩,⟨Z2133,(R (R Z6334 u16 16) u80 80),Z2133,Z2133⟩,⟨(R Z3023 u60 60),(R (R Z7753 u64 64) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4755,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5488,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z6632 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨Z581,(R Z4909 u91 91),Z581,Z581⟩,⟨(R u93 Z1582 93),(R (R (R Z5679 u38 38) u91 91) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z7055,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨Z87,(R Z4074 u91 91),Z87,Z87⟩,⟨(R u20 Z998 20),(R (R Z5106 u38 38) u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1863,(R Z6098 u64 64),Z1863,Z1863⟩,⟨(R u103 Z2830 103),(R (R Z7466 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4494 u91 91),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5262,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2185 u108 108),Z6406,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨Z495,Z4783,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5532,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R (R Z6782 u16 16) u80 80),Z2382,Z2382⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4954 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2012 103),Z6210,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7494 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z343,Z4568,Z343,Z343⟩,⟨Z1322,Z5420,Z1322,Z1322⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z511,Z4825,Z511,Z511⟩,⟨(R u93 Z1497 93),Z5580,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6831,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3574⟩,⟨⟨Z724,Z4981,Z724,Z724⟩,⟨Z1758,Z5838,Z1758,Z1758⟩,⟨(R u113 Z2602 113),Z7323,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5024 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u49 Z2693 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4327,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1145 u88 88),Z5211,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2065 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z2986 124),(R Z7612 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4737,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1364,Z5457,Z1364,Z1364⟩,⟨(R u45 Z2305 45),Z6564,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3321⟩,⟨⟨(R Z561 u91 91),Z4861,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨(R u49 Z2499 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z5088,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1835,Z6050,Z1835,Z1835⟩,⟨(R u120 Z2815 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z275,(R (R Z4434 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1195 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3030 124),(R Z7776 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z466,(R (R Z4759 u38 38) u102 102),Z466,Z466⟩,⟨Z1419,Z5498,Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z6668,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3390⟩,⟨⟨(R Z590 u16 16),Z4915,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5693 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5114,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1868 u108 108),Z6146,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2867 120),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z308,Z4516,Z308,Z308⟩,⟨Z1254,Z5270,Z1254,Z1254⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5754 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3771⟩⟩,⟨⟨⟨Z139,Z4203,Z139,Z139⟩,⟨(R u93 Z1083 93),Z5147,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2019 103),Z6244,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2921 113),Z7522,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z347,(R (R Z4596 u38 38) u102 102),Z347,Z347⟩,⟨Z1329,Z5425,Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R Z6508 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3260⟩,⟨⟨Z522,(R (R Z4829 u38 38) u102 102),Z522,Z522⟩,⟨(R u29 Z1502 29),(R Z5592 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u16 16),Z6842,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3591⟩,⟨⟨(R Z748 u16 16),(R Z4991 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1762,Z5958,Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R Z7331 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),Z5002,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,(R (R Z5970 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z163,(R (R Z4218 u38 38) u102 102),Z163,Z163⟩,⟨Z1105,(R (R Z5159 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u103 Z2025 103),Z6284,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2942,Z7533,Z2942,Z2942⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4604 u38 38) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1347,(R (R Z5434 u38 38) u102 102),Z1347,Z1347⟩,⟨Z2246,(R Z6532 u64 64),Z2246,Z2246⟩,(R u124 Z3297 124)⟩,⟨⟨Z536,(R Z4839 u91 91),Z536,Z536⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5603,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6855 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z5042,Z927,Z927⟩,⟨Z1824,Z6008,Z1824,Z1824⟩,⟨Z2734,(R (R Z7421 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z207 1),Z4350,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1151 24),Z5217,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2084 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,(R Z7705 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4742 u38 38) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3331⟩,⟨⟨Z567,(R (R Z4871 u38 38) u102 102),Z567,Z567⟩,⟨(R u29 Z1564 29),(R Z5657 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z991 20),(R (R Z5093 u38 38) u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨(R u120 Z2820 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z287,(R Z4469 u91 91),Z287,Z287⟩,⟨Z1200,(R (R (R Z5249 u38 38) u91 91) u102 102),Z1200,Z1200⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨(R u124 Z3080 124),(R Z7797 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z478,Z4771,Z478,Z478⟩,⟨(R u20 Z1430 20),(R Z5521 u91 91),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6749 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3430⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),Z5716,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5127 u91 91),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6184,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2877 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4531,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,Z6426,Z2205,Z2205⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z504,Z4813,Z504,Z504⟩,⟨(R u93 Z1490 93),(R (R Z5554 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z6803,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3519⟩,⟨⟨Z714,(R (R Z4970 u38 38) u102 102),Z714,Z714⟩,⟨(R Z1734 u38 38),Z5773,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2576 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5007,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7403 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z178,Z4234,Z178,Z178⟩,⟨Z1127,Z5173,Z1127,Z1127⟩,⟨(R u103 Z2029 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2963 62),Z7582,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z366,Z4654,Z366,Z366⟩,⟨Z1354,(R Z5444 u91 91),Z1354,Z1354⟩,⟨Z2253,(R Z6542 u108 108),Z2253,Z2253⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z543,(R Z4848 u91 91),Z543,Z543⟩,⟨(R u93 Z1527 93),Z5616,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6863 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),Z5059,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,Z6024,Z1828,Z1828⟩,⟨(R u120 Z2764 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4385 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z5225,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z7742,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4751,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1385,(R (R Z5475 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R Z6604 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3351⟩,⟨⟨Z575,Z4888,Z575,Z575⟩,⟨(R u29 Z1568 29),(R (R (R Z5673 u38 38) u91 91) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z5103 u91 91),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1856,Z6082,Z1856,Z1856⟩,⟨(R u103 Z2827 103),(R (R Z7462 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4479 u38 38) u91 91) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5258,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2182,Z6382,Z2182,Z2182⟩,(R u124 Z3087 124)⟩,⟨⟨Z489,(R (R Z4775 u38 38) u102 102),Z489,Z489⟩,⟨(R u124 Z1458 124),(R Z5526 u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2359 109),(R Z6772 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3452⟩,⟨⟨(R Z615 u108 108),Z4931,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5724 u38 38) u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4154 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R Z5133 u91 91),Z1042,Z1042⟩,⟨(R u103 Z2008 103),Z6200,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2887 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z340,Z4563,Z340,Z340⟩,⟨Z1311,Z5302,Z1311,Z1311⟩,⟨Z2230,Z6436,Z2230,Z2230⟩,Z3211⟩,⟨⟨Z508,(R (R Z4817 u38 38) u102 102),Z508,Z508⟩,⟨(R u93 Z1494 93),Z5571,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564⟩,⟨⟨(R Z720 u80 80),Z4978,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1752,(R (R Z5802 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u49 Z2587 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5015,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),Z5990,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7408 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z188 u84 84),Z4318,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6308 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 Z2975 124),(R Z7605 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z383,Z4691,Z383,Z383⟩,⟨Z1358,(R Z5453 u91 91),Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z6552,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3318⟩,⟨⟨Z556,Z4854,Z556,Z556⟩,⟨(R u93 Z1532 93),(R (R Z5624 u38 38) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4003 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z941 20),(R (R Z5064 u38 38) u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1832,(R (R Z6042 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2802,(R (R Z7444 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z255,(R Z4422 u91 91),Z255,Z255⟩,⟨Z1190,Z5230,Z1190,Z1190⟩,⟨Z2136,(R (R Z6336 u16 16) u80 80),Z2136,Z2136⟩,⟨(R Z3024 u60 60),(R Z7769 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4756 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),Z5489,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z585,Z4910,Z585,Z585⟩,⟨(R u93 Z1583 93),(R Z5687 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z7064,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4075 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z999 20),Z5108,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1865 u108 108),(R (R Z6110 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2831,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z300,(R Z4510 u91 91),Z300,Z300⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5263,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R Z2186 u108 108),Z6408,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z496,Z4799,Z496,Z496⟩,⟨(R u29 Z1478 29),(R (R Z5533 u38 38) u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2383 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4955,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4193,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2013 103),Z6212,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7497,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4587,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z5421,Z1323,Z1323⟩,⟨(R Z2236 u108 108),(R Z6448 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3237 u61 61)⟩,⟨⟨Z512,(R Z4826 u91 91),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z5587 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6832 u108 108),Z2435,Z2435⟩,Z3575⟩,⟨⟨(R Z745 u16 16),(R (R Z4982 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1759 u102 102),Z5846,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2603 113),Z7324,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R Z5028 u38 38) u102 102),Z883,Z883⟩,⟨Z1820,Z5998,Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4333 u38 38) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1146,Z5212,Z1146,Z1146⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6313 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u124 Z2987 124),(R (R Z7617 u64 64) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4738,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),Z6572,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3323⟩,⟨⟨(R Z562 u91 91),Z4862,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1554 29),Z5646,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2500 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),Z5089,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1836,Z6052,Z1836,Z1836⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7451 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z276,Z4447,Z276,Z276⟩,⟨(R Z1196 u88 88),Z5242,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3031 124),(R (R Z7781 u64 64) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4761,Z471,Z471⟩,⟨(R u20 Z1421 20),Z5502,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2329,(R Z6672 u64 64),Z2329,Z2329⟩,Z3417⟩,⟨⟨(R Z591 u16 16),Z4916,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1604 u91 91),(R Z5697 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2522,(R (R Z7074 u16 16) u80 80),Z2522,Z2522⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4087 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),Z5116,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1869 u108 108),Z6148,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2868 120),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4517 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5271,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2192,Z6416,Z2192,Z2192⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z500,(R (R Z4804 u38 38) u102 102),Z500,Z500⟩,⟨(R u93 Z1486 93),(R (R Z5542 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4965,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5755 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4206 u91 91),Z141,Z141⟩,⟨Z1091,(R (R Z5148 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u103 Z2021 103),Z6254,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2927 113),(R Z7524 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,(R (R Z4597 u38 38) u102 102),Z353,Z353⟩,⟨Z1330,Z5426,Z1330,Z1330⟩,⟨(R Z2240 u108 108),Z6510,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3261⟩,⟨⟨Z524,Z4831,Z524,Z524⟩,⟨(R u29 Z1503 29),(R Z5593 u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z750,(R (R (R Z4993 u38 38) u91 91) u102 102),Z750,Z750⟩,⟨(R Z1763 u102 102),Z5962,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2613 113),(R Z7370 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3855,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z774 u80 80),(R (R Z5003 u38 38) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1796 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,(R (R Z7400 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z172,(R (R Z4219 u38 38) u102 102),Z172,Z172⟩,⟨(R u24 Z1107 24),(R (R Z5160 u38 38) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2026 103),Z6288,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2946,(R Z7538 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z360,(R (R Z4619 u38 38) u102 102),Z360,Z360⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,(R u120 Z3298 120)⟩,⟨⟨Z537,(R (R (R Z4840 u38 38) u91 91) u102 102),Z537,Z537⟩,⟨(R u29 Z1508 29),Z5607,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6856 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,Z5046,Z928,Z928⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R u62 Z2743 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1152 24),Z5221,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3012,(R Z7712 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z406,Z4744,Z406,Z406⟩,⟨Z1382,Z5468,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333⟩,⟨⟨Z568,(R (R Z4875 u38 38) u102 102),Z568,Z568⟩,⟨(R u29 Z1565 29),(R Z5658 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z992 20),Z5095,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z290,(R Z4471 u91 91),Z290,Z290⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5252 u91 91),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u124 Z3082 124),(R Z7801 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z483,(R Z4772 u91 91),Z483,Z483⟩,⟨Z1451,(R Z5522 u91 91),Z1451,Z1451⟩,⟨(R u45 Z2336 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3433⟩,⟨⟨(R Z612 u80 80),Z4927,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5718 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),Z7099,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z5129 u38 38) u91 91) u102 102),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6192,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2878 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z334,Z4551,Z334,Z334⟩,⟨(R Z1304 u91 91),Z5292,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2209,Z6428,Z2209,Z2209⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z505,(R Z4814 u91 91),Z505,Z505⟩,⟨(R u93 Z1491 93),(R (R Z5558 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R Z6805 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3555⟩,⟨⟨Z715,Z4972,Z715,Z715⟩,⟨(R Z1735 u38 38),(R (R Z5796 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2578 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5011,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z5980,Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z180,Z4250,Z180,Z180⟩,⟨Z1128,Z5177,Z1128,Z1128⟩,⟨Z2030,(R (R Z6300 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2964 62),(R Z7587 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u24 Z369 24),Z4669,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1355,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1355,Z1355⟩,⟨Z2255,(R Z6544 u108 108),Z2255,Z2255⟩,(R u124 Z3309 124)⟩,⟨⟨Z545,Z4849,Z545,Z545⟩,⟨(R u93 Z1528 93),(R (R Z5618 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6867 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),(R Z5061 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1829,(R Z6028 u64 64),Z1829,Z1829⟩,⟨(R u120 Z2773 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z244,(R (R Z4386 u38 38) u102 102),Z244,Z244⟩,⟨Z1161,(R (R Z5226 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3020 u60 60),(R Z7747 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4753,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,(R (R Z5476 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u109 Z2321 109),Z6606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3352⟩,⟨⟨Z579,Z4893,Z579,Z579⟩,⟨(R u29 Z1569 29),(R (R (R Z5674 u38 38) u91 91) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5104,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1857,Z6084,Z1857,Z1857⟩,⟨Z2828,(R (R Z7464 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R Z297 u102 102),(R Z4487 u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5259 u38 38) u102 102),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2183 u108 108),Z6384,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z491,Z4777,Z491,Z491⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5527 u91 91),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2362 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3454⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4932,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5732,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4155 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R Z5137 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2009 103),Z6202,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4564,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1317,Z5306,Z1317,Z1317⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z509,Z4819,Z509,Z509⟩,⟨(R u93 Z1495 93),Z5572,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6815,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3566⟩,⟨⟨(R Z721 u80 80),(R Z4979 u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1753,(R (R Z5806 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u49 Z2589 49),(R Z7313 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5022 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,(R Z4322 u91 91),Z189,Z189⟩,⟨(R Z1143 u88 88),Z5209,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2063 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z2976 124),Z7606,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z386,Z4733,Z386,Z386⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨(R Z559 u91 91),Z4858,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1534 93),Z5632,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,Z5066,Z962,Z962⟩,⟨Z1833,Z6046,Z1833,Z1833⟩,⟨Z2805,(R (R Z7445 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z261,Z4430,Z261,Z261⟩,⟨Z1191,Z5234,Z1191,Z1191⟩,⟨Z2139,(R (R Z6342 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u124 Z3026 124),Z7770,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z455,Z4757,Z455,Z455⟩,⟨Z1416,Z5493,Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6660,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3384⟩,⟨⟨(R Z586 u16 16),Z4911,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5688 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5109,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1866 u108 108),Z6132,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2832 103),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z302,(R Z4511 u91 91),Z302,Z302⟩,⟨(R u24 Z1215 24),Z5267,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2187,Z6410,Z2187,Z2187⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z497,Z4800,Z497,Z497⟩,⟨(R (R u29 Z1483 29) u61 61),Z5535,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2385 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4957 u38 38) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5142,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2015 103),Z6224,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7498,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4593 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R (R Z5422 u38 38) u102 102),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6496,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3258⟩,⟨⟨Z518,Z4827,Z518,Z518⟩,⟨Z1500,(R (R (R Z5589 u38 38) u91 91) u102 102),Z1500,Z1500⟩,⟨Z2440,Z6840,Z2440,Z2440⟩,Z3578⟩,⟨⟨(R Z746 u16 16),Z4986,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1760 u102 102),Z5856,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),(R Z7325 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z5036,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1821,(R Z6002 u108 108),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4334 u38 38) u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1147 u88 88),(R (R Z5213 u38 38) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2073 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z2988 124),Z7688,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4739 u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6574 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3324⟩,⟨⟨(R Z563 u91 91),Z4863,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1555 29),(R Z5653 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4013 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5090 u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1837,Z6058,Z1837,Z1837⟩,⟨(R u120 Z2817 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z281,Z4450,Z281,Z281⟩,⟨(R Z1197 u88 88),Z5246,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨(R u124 Z3033 124),(R Z7790 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z472,Z4767,Z472,Z472⟩,⟨(R u20 Z1424 20),Z5510,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2330 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨Z593,Z4920,Z593,Z593⟩,⟨Z1606,(R Z5701 u91 91),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),Z5117,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1870 u108 108),(R (R Z6174 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2871 120),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z328,(R (R Z4518 u38 38) u102 102),Z328,Z328⟩,⟨Z1278,(R (R Z5278 u38 38) u102 102),Z1278,Z1278⟩,⟨Z2197,Z6418,Z2197,Z2197⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z501,Z4806,Z501,Z501⟩,⟨(R u93 Z1487 93),Z5545,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3496⟩,⟨⟨Z671,Z4966,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5756 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7214 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4207 u91 91),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1095,Z5150,Z1095,Z1095⟩,⟨(R u103 Z2022 103),Z6256,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2928 113),Z7525,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,(R (R Z4599 u38 38) u102 102),Z354,Z354⟩,⟨Z1335,Z5430,Z1335,Z1335⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,Z3263⟩,⟨⟨Z525,Z4833,Z525,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5597 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6848,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3596⟩,⟨⟨Z767,(R Z4996 u91 91),Z767,Z767⟩,⟨Z1765,Z5964,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z7380 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29032 ok29032)
