import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 130855172161606) (lf 57349)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 1130481580922486792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 9076473698983914684424) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152082650513412) (lf 3178857) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333661736) (lf 139650057355316) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 9076536751577721241612) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626117) (lf 704579) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 139654620758136) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151175) (lf 1130512369127571492) (lf 5839151175) (lf 5839151175)) (node (lf 136905641205941) (lf 9076536757075279380502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 352291) (lf 954858789453594670) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 7379508371979579588652) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1071964473856475204) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054572732) (lf 134151425392676) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 13422362664) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217785703672605851654) (lf 936833943771676680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 7305703361494888349704) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308953267) (lf 12885606464) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139655) (lf 792718756500865044) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 6789140487533087719438) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 94563234840616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696393) (lf 1130517866820010022) (lf 696393) (lf 696393)) (node (lf 69826975031351) (lf 9076626829067826954262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026915284114751620) (lf 864791194952532022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559197) (lf 95663283617838) (lf 12953559197) (lf 12953559197)) (node (lf 827427) (lf 1107994370387132486) (lf 827427) (lf 827427)) (node (lf 3227907) (lf 8560226090190170095654) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 11543363628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120453641) (lf 1130484879725854732) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 7674737322161552801800) (lf 1958123) (lf 1958123))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 13690912844) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 1107970730417373204) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 127552879132686) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825377289) (lf 95668450738216) (lf 3825377289) (lf 3825377289)) (node (lf 4362543145) (lf 1135006070465789992) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 1130512369932877872) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 6494001601647080685604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035923583015338118) (lf 954873085252239432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 516143) (lf 1116992771199778870) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1108013062084804712) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 8781695110963702595632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 123156980039726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 1071941932861472780) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174915757) (lf 6051198665889813790732) (lf 16174915757) (lf 16174915757))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1044920335768289302) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 90169885884436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414155484147122316) (lf 810742501865848876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 136347495546920) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 936849887965347896) (lf 8389369933) (lf 8389369933)) (node (lf 136905574121656) (lf 9002839860469435924516) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 31338833158153) (lf 116554004594755) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187618913452080) (lf 136347495612494) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 5534653800828964536328) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9003056044246666379320) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 135253889826896) (lf 1106053)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 1130485978969063432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3342697) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607917) (lf 12214452278) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 96766418878476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 918820090991149084) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1107975678689460260) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 7305658333195195957270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 918828887755554860) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 1107993270875504708) (lf 778327) (lf 778327)) (node (lf 14093884496544365527102) (lf 8560081975002093977638) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 11611185293) (lf 704552) (lf 11611185293) (lf 11611185293)) (node (lf 126457260597442) (lf 1071941932593037320) (lf 126457260597442) (lf 126457260597442)) (node (lf 136905372803301) (lf 96766150443016) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 139650862661696) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197523471) (lf 882790749048438804) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129454063665) (lf 8781388847497343172622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100065692762246) (lf 918820090991370268) (lf 100065692762246) (lf 100065692762246)) (node (lf 66524279136309) (lf 864786790262095912) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449786155080) (lf 1130534359494672422) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204444672231) (lf 107762206408726) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30239724216359) (lf 954863182198366262) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 9150666020136072118318) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1044949473161969744) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 134151559610406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221931) (lf 131952938975276) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436416069) (lf 747682759690207244) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 747682760361295894) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986913395) (lf 6493929535256949604372) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683465875464) (lf 105564055535656) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115288719541) (lf 900825483422728232) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130531061630828592) (lf 1728667) (lf 1728667)) (node (lf 8121147449) (lf 8560036937906308562980) (lf 8121147449) (lf 8121147449))) (node (node (lf 31338833174565) (lf 954875282128011340) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 9372062987713613070400) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1099009161364930670) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 135251742343216) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 139649654702126) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035269) (lf 1107970729880502284) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980222125) (lf 6051207673089068548108) (lf 16980222125) (lf 16980222125))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 16107044950) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852433429) (lf 1130537656955863062) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389300) (lf 7674674278363839266836) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 157236471513110) (lf 107213927137324) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564861) (lf 1135023662652096552) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1071957876786708536) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 9002893903664964468772) (lf 1007731) (lf 1007731))) (node (node (lf 57728186064937) (lf 139646433148995) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953559217) (lf 1080980466318360660) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 78074452492296) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 134152767569976) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 136349911810076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 6494001586253917896712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 131954281685166) (lf 131953610063926) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027432139) (lf 1130538755930636302) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 6789068429939049660430) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 16644333688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 7527172387765978988572) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885333) (lf 1130500274633703462) (lf 8120885333) (lf 8120885333)) (node (lf 9298276040563618382004) (lf 91269531746326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88253503491431971867082756) (lf 918833290969448500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 1116987273641574444) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 936857584546742342) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678910) (lf 7674674288259443916838) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 16912449576) (lf 26941189316623) (lf 26941189316623)) (node (lf 126457193447558) (lf 1107970729612066824) (lf 126457193447558) (lf 126457193447558)) (node (lf 9150666052579048063176) (lf 8781478916191355863048) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 13422477384) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 936833944576983060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194345) (lf 91268994875406) (lf 16175194345) (lf 16175194345))) (node (node (lf 12215050374) (lf 85767678877724) (lf 12215050374) (lf 12215050374)) (node (lf 3825655849) (lf 954858784151683112) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770111562) (lf 1130538757541249062) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310323383) (lf 108861718052886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811084653856798556166) (lf 1144014371850010678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 9150449850652492824628) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 8560118009296671146032) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899512329) (lf 828747552983023628) (lf 4899512329) (lf 4899512329)) (node (lf 16980467917) (lf 9076842994153359736840) (lf 16980467917) (lf 16980467917))) (node (node (lf 5301985295) (lf 11543273516) (lf 5301985295) (lf 5301985295)) (node (lf 103915996881045) (lf 15033172046) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 828747553654112278) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 8559964871516177481748) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 116561319460904) (lf 1286173) (lf 1286173)) (node (lf 105565532897460) (lf 109956934729768) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 1107982275759226928) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 7231916400593078714404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26940786663433) (lf 1117004868713644108) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325167) (lf 1117002666804428872) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 15973179502) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 8560181064089500958776) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 112162266251316) (lf 62125695688745) (lf 62125695688745)) (node (lf 1044949476249747652) (lf 698139315632504846) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135039063197843628) (lf 82472767504396) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 46731190509587) (lf 1335374) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 131956428636256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 10067337238) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 6125057705276382412822) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1573020) (lf 1144008874291871788) (lf 1573020) (lf 1573020)) (node (lf 2056381) (lf 1117024657037197352) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 1130538758749208632) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 8781541981979301953572) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 1135043456478969976) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 9372062998708729348180) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 8559955857719852957704) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 9076689904751377694788) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 11677319208) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 882790748243132424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 8560036922513145774088) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 14027432077) (lf 1130485979774369812) (lf 14027432077) (lf 14027432077)) (node (lf 1080995317913796782) (lf 8781325797102559870990) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838659603) (lf 16913031292) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 783720896249823272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712777) (lf 1130511269750145062) (lf 712777) (lf 712777)) (node (lf 2023543) (lf 7305739397988488773654) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 900815588757667886) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1071965573368102982) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 100067101294636) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465800) (lf 7674728314962298044424) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 138551887888456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434573) (lf 1071941933398343700) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 8560117990604973473806) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 188437) (lf 1144000075715338268) (lf 188437) (lf 188437)) (node (lf 66524816023605) (lf 900818886352863272) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 1130504673351368752) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142774) (lf 130851950936086) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 127005875364007) (lf 1144019866924638272) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 9150449851752004452406) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1071984265065775208) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 8560181059691454447664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 112161863598126) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 1130512367516958732) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175112397) (lf 6051171644292049518604) (lf 16175112397) (lf 16175112397))) (node (node (lf 11678113930) (lf 12080930868) (lf 11678113930) (lf 11678113930)) (node (lf 9002857885867424759956) (lf 17046683726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 891797948437413910) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 7231862348601457147924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038557708) (lf 136352529055784) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 136352328261812) (lf 1144024264971190312) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437736) (lf 7231952429390097743908) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 57727112241161) (lf 10939449422) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806208975238779568176) (lf 116554004594766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 16846323828) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 8560226100085774745656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446957) (lf 123157382692916) (lf 62126769446957) (lf 62126769446957)) (node (lf 1044949476249747592) (lf 792718756098211854) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574827) (lf 7231862344203410636812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 136355548954736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 1130500274499485732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 7305649325995941199894) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1835200) (lf 900815593925050414) (lf 1835200) (lf 1835200)) (node (lf 2056383) (lf 7379481350381815316524) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1130512371275055172) (lf 16980353181) (lf 16980353181)) (node (lf 1711436586065756220) (lf 114360215797796) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 96767426125872) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 6789077433839769534472) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 9076734941847163109446) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 9076897071433748742214) (lf 90117)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 698139315229851656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 82472499068936) (lf 15638257831) (lf 15638257831))) (node (node (lf 9195012228) (lf 3211625) (lf 9195012228) (lf 9195012228)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 1130512367651176462) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 90169349013516) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108525670533) (lf 1597526) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 139654889193596) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667591) (lf 1044925283906158628) (lf 7986667591) (lf 7986667591)) (node (lf 136905641074869) (lf 90170020102166) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 417827) (lf 954870335063883822) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1130534361507938372) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686309) (lf 13690830888) (lf 11879686309) (lf 11879686309)) (node (lf 98531217821732469624815622) (lf 1130517864806744072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 7674638242969750470664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929043885775664726162) (lf 131954281152576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 1130500273425743892) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 7231862345302922264590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691175955) (lf 810737553593761820) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 954857684640038952) (lf 1515577) (lf 1515577)) (node (lf 991317) (lf 1044926383417786406) (lf 991317) (lf 991317)) (node (lf 113038991888536552793096246) (lf 101165136543766) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1026919682161262724) (lf 918834390481076278) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16980123837) (lf 1080959575597367342) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 1130538759688732742) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 114360350015526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 116559775957036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047028807) (lf 698140415009931276) (lf 7047028807) (lf 7047028807)) (node (lf 1925323) (lf 8560181037701221892104) (lf 1925323) (lf 1925323))) (node (node (lf 918828892453707914) (lf 100066497421366) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 123158993305676) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292552) (lf 1130538756333289492) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132506789224625) (lf 130851414065166) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 172041) (lf 107214061027368) (lf 172041) (lf 172041)) (node (lf 66524816023593) (lf 864791188308672552) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 936845489918836784) (lf 1826971) (lf 1826971)) (node (lf 8121147509) (lf 6789149506826970382372) (lf 8121147509) (lf 8121147509))) (node (node (lf 1035927981061849222) (lf 109962102227016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 1116998268757852224) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 127555160834096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 131953073193006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 1130534357749841932) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980418765) (lf 6493920523659648335884) (lf 16980418765) (lf 16980418765))) (node (node (lf 5570224147) (lf 13422362659) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820693) (lf 1130531059885998102) (lf 6241820693) (lf 6241820693)) (node (lf 66528305913909) (lf 6789194534027151147028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6375530511) (lf 819749701120606252) (lf 6375530511) (lf 6375530511)) (node (lf 417835) (lf 116554004594728) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1130517868027969592) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999397) (lf 1117009263874179139) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575609) (lf 1117024657037197390) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 6493884492663606050824) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 135255500439656) (lf 1138821)) (node (lf 26941055082509) (lf 10469687324) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 738675560167014408) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959))) (node (node (lf 13422895238) (lf 3457387) (lf 13422895238) (lf 13422895238)) (node (lf 105564995961004) (lf 116560447045686) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249052440094493458500) (lf 1130534357884059662) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203907735783) (lf 101164465455116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954848892909928580) (lf 16107462768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 954848888546983964) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907527) (lf 11007123492) (lf 65427317907527) (lf 65427317907527)) (node (lf 134705544077493) (lf 8560036930209727168534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 954857684640317484) (lf 4362575917) (lf 4362575917)) (node (lf 8523604047) (lf 1130538759554515012) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 8781442903887011250214) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 15033172008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 109964519030918) (lf 1130534357481406472) (lf 109964519030918) (lf 109964519030918)) (node (lf 132506789388489) (lf 7305739390291907379208) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 1130511268542185492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662138960) (lf 9002749776382260445198) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134634630) (lf 85767142006812) (lf 10134634630) (lf 10134634630)) (node (lf 35737953558569) (lf 900815587817930792) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 1098969578946330662) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 7674737329858134196246) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25841275035655) (lf 1008906383028650038) (lf 25841275035655) (lf 25841275035655)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1130531063778312272) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 135251071254566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155303) (lf 136350985551916) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980517099) (lf 8560226073697495678984) (lf 16980517099) (lf 16980517099))) (node (node (lf 3154239499) (lf 1335336) (lf 3154239499) (lf 3154239499)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1130494776001740822) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679251) (lf 6789077440436839301140) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286299) (lf 109962102112296) (lf 1286299) (lf 1286299)) (node (lf 136901614297269) (lf 1116998268757737512) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 1071953478740197424) (lf 2056395) (lf 2056395)) (node (lf 8121131113) (lf 8781397866791225835556) (lf 8121131113) (lf 8121131113))) (node (node (lf 22542605918217) (lf 112155958018115) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114341567) (lf 918844280381472840) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1130537662861443182) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 9002893914660080746552) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 100067638165556) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 1130538755796418572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063198040268) (lf 6124994649384040972300) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 14161436819) (lf 13690830883) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 16643981398) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 1107970730551590934) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 101165002326036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 157236471513102) (lf 1008900885470511148) (lf 157236471513102) (lf 157236471513102)) (node (lf 1548467) (lf 131948912230440) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1130534360702631992) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 9076680879959936892964) (lf 1007723) (lf 1007723))) (node (node (lf 57727649128457) (lf 1117015863829921888) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953526449) (lf 1117009263874195540) (lf 12953526449) (lf 12953526449)) (node (lf 7986815079) (lf 5534689829625983565832) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 135252279214136) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 11068316686594672508940) (lf 138548935098396) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 117111478853765) (lf 1130500272620437512) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 131954281685164) (lf 136351656640566) (lf 131954281685164) (lf 131954281685164)) (node (lf 13758980293) (lf 10403037198) (lf 13758980293) (lf 13758980293)) (node (lf 140203773452463) (lf 6051207674188580175886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248516) (lf 16643981379) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322647) (lf 7822320292945868685340) (lf 135802505322647) (lf 135802505322647)) (node (lf 712789) (lf 828753601303609382) (lf 712789) (lf 712789)) (node (lf 9150688575524852891828) (lf 6789194535126662774806) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274378863047984037892) (lf 918833285130903604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 819750794927980590) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 8560118003799113007142) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 17046683688) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 1130538755527983112) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465828) (lf 9002839845076273135624) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 123158724870216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1130517865612050452) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 96766553096206) (lf 16175194321) (lf 16175194321))) (node (node (lf 100065692762246) (lf 1080949679992627228) (lf 100065692762246) (lf 100065692762246)) (node (lf 8120639543) (lf 1080959575597105192) (lf 8120639543) (lf 8120639543)) (node (lf 1827037) (lf 11141341222) (lf 1827037) (lf 1827037)) (node (lf 1144050661371822310) (lf 9076734915458884042774) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 88859811120682653817520134) (lf 918839882200670272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 7527172400960118521908) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 8781478938181588418608) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221903) (lf 100067235512366) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 1130504670935449612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980467885) (lf 127552476479496) (lf 16980467885) (lf 16980467885))) (node (node (lf 9961593105863866925062) (lf 11678277678) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 16107044942) (lf 134702322458773) (lf 134702322458773)) (node (lf 131955422757064) (lf 1130504671606538262) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279055281468375052) (lf 123156241842216) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1116998273120780468) (lf 1080973869248479272) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321749) (lf 1130538758212337712) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554745) (lf 8560081973902582349860) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727649128487) (lf 1117004865827602499) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 1080976068271784012) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 16846274670) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 8781541992974418231352) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 12080234548) (lf 62126769446959) (lf 62126769446959)) (node (lf 936859236700815496) (lf 698140415144149006) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135035764260307116) (lf 6125057699778824273932) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 3557007381) (lf 639043) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 16845553686) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 6493992586751244533782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1835164) (lf 810743601377476654) (lf 1835164) (lf 1835164)) (node (lf 1564851) (lf 1135039055815114792) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 12349300792) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 9002902910864219226148) (lf 2056427) (lf 2056427))) (node (node (lf 3154468875) (lf 1144050655733727352) (lf 3154468875) (lf 3154468875)) (node (lf 614467) (lf 9372081013107238862932) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 108864805060676) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 11879686315) (lf 12080021544) (lf 11879686315) (lf 11879686315)) (node (lf 8412670172895966150788) (lf 1130511267736879112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 8781397851398063046664) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 112163071557696) (lf 12148170899) (lf 12148170899)) (node (lf 14832738501) (lf 738675560972320788) (lf 14832738501) (lf 14832738501)) (node (lf 1144046262788374702) (lf 9076473702282449567758) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 188423) (lf 17046986878) (lf 188423) (lf 188423)) (node (lf 9076653869361651925142) (lf 864785690750451752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991319) (lf 891803996086911014) (lf 991319) (lf 991319)) (node (lf 69827109511255) (lf 7674674279463350894614) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229502117) (lf 1116991674574110772) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 7822338317239982850094) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095056) (lf 1130534361642156102) (lf 123709958095056) (lf 123709958095056)) (node (lf 3187075) (lf 8560181054193896308774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 1130481581190922252) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449416) (lf 8560172030501967134728) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 139651399532616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843434569) (lf 1130534358286712852) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 8781478919489890746382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825393673) (lf 94568939094056) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 918833285130780712) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 882802294390292528) (lf 1810587) (lf 1810587)) (node (lf 1144050661371723958) (lf 9076897045045469675542) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 127005338427527) (lf 918844280247222307) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 900819986804178998) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 108863462883376) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 11677581358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7047028745) (lf 936833944040112140) (lf 7047028745) (lf 7047028745)) (node (lf 16175112365) (lf 6493893502061884063756) (lf 16175112365) (lf 16175112365))) (node (node (lf 11678113926) (lf 12214255651) (lf 11678113926) (lf 11678113926)) (node (lf 9002839869819446395028) (lf 14227783764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1130512368188047382) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 138549404860456) (lf 10537312397) (lf 10537312397)) (node (lf 516157) (lf 954875276826345512) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1130511270958104632) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437688) (lf 7305739405685070168100) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 31339370061861) (lf 5772001347) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047702584) (lf 1080980466318344270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2007269) (lf 16510050422) (lf 2007269) (lf 2007269)) (node (lf 3408159) (lf 8781587028970692018232) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (node (lf 1044949476249731208) (lf 828747553117241358) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574799) (lf 7305649320498383061004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626131) (lf 14228676692) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 138554572243056) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 828752501791981604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028053) (lf 8560027923010472411158) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1335331) (lf 900815587818102830) (lf 1335331) (lf 1335331)) (node (lf 1466539) (lf 783720898397323308) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 936856485035114564) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 8781695104366632828964) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 130852286586990) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 7305586267904576503816) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 114362497499206) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 127557308317776) (lf 90119)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 1130484879457419272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3228009) (lf 109960357789828) (lf 109960357789828)) (node (lf 132503030849709) (lf 109963377180726) (lf 132503030849709) (lf 132503030849709)) (node (lf 1053954476615417994) (lf 936833944174329870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438094895) (lf 6494001588452941152268) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 774704900767809564) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 1071946881670430756) (lf 5839052823) (lf 5839052823)) (node (lf 139104664461525) (lf 6494001593950499291158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 900814488709169196) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 1098986071620747332) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529086) (lf 7305703377987562766374) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 12685025453) (lf 639016) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768159698950) (lf 1044920334828765192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404873) (lf 8560081958509419560968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 828747553519894548) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 7305649321597894688782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838659591) (lf 819744752848519196) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558581) (lf 810743593928343592) (lf 35737953558581) (lf 35737953558581)) (node (lf 991329) (lf 1130531060959739942) (lf 991329) (lf 991329)) (node (lf 140204444672243) (lf 7305793441184017317910) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 918834384642531382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 1116988373153202222) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 13288824902) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510375) (lf 11543429164) (lf 97318524510375) (lf 97318524510375)) (node (lf 4899528713) (lf 738675560435449868) (lf 4899528713) (lf 4899528713)) (node (lf 1925291) (lf 8781541966586139164680) (lf 1925291) (lf 1925291))) (node (node (lf 7527046286980775231620) (lf 10940022812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 131955086458956) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226540220488) (lf 16845537300) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1085498367650955440) (lf 6051207677487115059220) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 466965) (lf 98966985670696) (lf 466965) (lf 466965)) (node (lf 8120705081) (lf 1080963973643681832) (lf 8120705081) (lf 8120705081)) (node (lf 1728715) (lf 1130517867491098672) (lf 1728715) (lf 1728715)) (node (lf 8121147497) (lf 7231871364596804927524) (lf 8121147497) (lf 8121147497))) (node (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1040447) (lf 8855392024062220468288) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 15570526312) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 130853695766576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 136351119769646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 1098963530625744908) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980418733) (lf 7305577262904345001996) (lf 16980418733) (lf 16980418733))) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 1071941933532561430) (lf 7852433477) (lf 7852433477)) (node (lf 68727329300533) (lf 96766955749396) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 157234323701774) (lf 94568939372588) (lf 157234323701774) (lf 157234323701774)) (node (lf 1007667) (lf 1080980466318344232) (lf 1007667) (lf 1007667)) (node (lf 8389369885) (lf 1044936279022436408) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 7305793448880598712356) (lf 1024123) (lf 1024123))) (node (node (lf 57727112224777) (lf 1144030864524427348) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 1135039055815114830) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 6789032397843495747592) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 9076870042139403075640) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 123155772080156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125907840344261) (lf 1130493675550572552) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 8781388844198808289288) (lf 16577781927) (lf 16577781927))) (node (node (lf 13422895236) (lf 3244399) (lf 13422895236) (lf 13422895236)) (node (lf 1080969475564880044) (lf 12214517814) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12249052440094493458444) (lf 1098963530759962638) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192058031) (lf 5534689832924518449166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248530) (lf 16107044931) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418983) (lf 783712102304301084) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 16845668388) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 8781397859094644441110) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 1008900880974069804) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 13154607172) (lf 778319) (lf 778319)) (node (lf 140204310388927) (lf 96768163708966) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 16107044904) (lf 1433647) (lf 1433647)) (node (lf 1035937878814244998) (lf 1098963530357309448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 7674674271766769500168) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121271134789636) (lf 3441021) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864357) (lf 13422411848) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 891797948303196180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657386792662138928) (lf 90169483231246) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12215050386) (lf 954852741669879836) (lf 12215050386) (lf 12215050386)) (node (lf 4362543159) (lf 918829986595848232) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 136905775440055) (lf 8781541974282720559126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 56628003282983) (lf 1116992774085738550) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091053) (lf 7084369478396991160372) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1071971070926241872) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 7305739412282139934768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 792718755963994124) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175161549) (lf 114358336749576) (lf 16175161549) (lf 16175161549))) (node (node (lf 5301723147) (lf 1597480) (lf 5301723147) (lf 5301723147)) (node (lf 134702591025317) (lf 14227767374) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 792718756635082774) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 7305586274501646270484) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 109964249595944) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 109956397858856) (lf 136902151184567) (lf 136902151184567)) (node (lf 1663131) (lf 1130534360165761072) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 91270471270436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112241189) (lf 1008918477656555596) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 1144024264971239496) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1108016360619688046) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 107764488110136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 105565196386356) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595131529) (lf 10403020812) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063198040236) (lf 6493929530858903093260) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 16912449622) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 114359142055956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1288081174635397134) (lf 1116987276527599660) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1548459) (lf 136347495612456) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1098979474550980664) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 107763145932836) (lf 2072827) (lf 2072827))) (node (node (lf 57728185999369) (lf 1135030262339436640) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118384) (lf 9150666041026793046100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274567) (lf 6493920521460625080328) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 7674737355146901635140) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672459788) (lf 139648446742556) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8412670172896167502018) (lf 828747552714588168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 7305658325498614562824) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 14027432133) (lf 16845488142) (lf 14027432133) (lf 14027432133)) (node (lf 1144046262788374758) (lf 6789077437138304417806) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1080949679992717340) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967255) (lf 1130504672680280102) (lf 8120967255) (lf 8120967255)) (node (lf 9298262528114529304756) (lf 9076590800270807924758) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414891845003001860) (lf 954862087988478004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 9150449847353957941294) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1044943975603830854) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555359906676926) (lf 8781478932684030279718) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 95669054717996) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453701) (lf 10402988040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 101164197019656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523156041) (lf 1044920335634071572) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194289) (lf 7305739393590442262542) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675913) (lf 1116978477548462108) (lf 1543675913) (lf 1543675913)) (node (lf 35737953542185) (lf 1144009971319816232) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 16845684774) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 114359276273686) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7822320306140008218676) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 13959913552) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 101166881374256) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 7047094345) (lf 882790748511567884) (lf 7047094345) (lf 7047094345)) (node (lf 15772262573) (lf 135249057988616) (lf 15772262573) (lf 15772262573))) (node (node (lf 95667109314694) (lf 11677491246) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 16643981390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 882790749182656534) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734867988) (lf 131954482479144) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 136351858475188) (lf 1117002666804314152) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510321741) (lf 11812429872) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456441) (lf 8781442902787499622436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31338833174537) (lf 1144026466477916236) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738222010417) (lf 954875276960628812) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 1130538762775740532) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 9076689898154307928120) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560226109437932765320) (lf 738675560569667598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135039062795190444) (lf 6493992581253686394892) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 5704491029) (lf 1597518) (lf 5704491029) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 138553498501216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 747687708499165220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 6789140491931134230550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958556) (lf 819750800632234030) (lf 15033958556) (lf 15033958556)) (node (lf 1564843) (lf 1144046255204073512) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 16845832248) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 9076689887159191650340) (lf 2072701) (lf 2072701))) (node (node (lf 7181033515) (lf 1144052854756982908) (lf 7181033515) (lf 7181033515)) (node (lf 680003) (lf 9372063014101892137072) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 6124994647185017716744) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 12214255656) (lf 11611234445) (lf 11611234445)) (node (lf 1630279) (lf 891797947497889800) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 91268592222216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 12885540928) (lf 16308936883) (lf 16308936883)) (node (lf 13758931085) (lf 747682760227078164) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788341934) (lf 82472901722126) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 450583) (lf 17046683715) (lf 450583) (lf 450583)) (node (lf 9076626847213796245654) (lf 900814488306286632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967253) (lf 1130512369261789222) (lf 8120967253) (lf 8120967253)) (node (lf 69827109511223) (lf 8560117995003019984918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 810742502000967812) (lf 1135006073083625524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559221) (lf 918829987267182638) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1098987171132375110) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9076689888258703278118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 109962706092076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416071) (lf 698139315498287116) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 9076680864566774104072) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3473791) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740197) (lf 13690847308) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 1098963531162615828) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 101164599672846) (lf 16175145169) (lf 16175145169))) (node (node (lf 188425) (lf 107213926793256) (lf 188425) (lf 188425)) (node (lf 66524279119913) (lf 954862082686615592) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827027) (lf 1130511270421233712) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 134150485868566) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 819750800901554310) (lf 918844288233209928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 516151) (lf 918834385313693750) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1099005862830047336) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 8560226095687728234544) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 116559910174766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 1044920335097200652) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517069) (lf 6789041407241773760524) (lf 16980517069) (lf 16980517069))) (node (node (lf 95667109314694) (lf 12215148598) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089987672217763986) (lf 936833944711200790) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 68727597867123) (lf 8560027921910960783380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12684861589) (lf 139648916504616) (lf 12684861589) (lf 12684861589)) (node (lf 499755) (lf 1117004865827602472) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 891813891691561016) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 8560118002699601379364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26940786647049) (lf 13086933070) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047702576) (lf 1117009263874179150) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876165) (lf 16846340214) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 114361557975096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751537159) (lf 3260771) (lf 2751537159) (lf 2751537159)) (node (lf 11216124826914795126824) (lf 136351522422836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302231115) (lf 1130504671069667342) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574767) (lf 8560027917512914272268) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670547) (lf 704547) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 139654083887216) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 882795697320525860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028021) (lf 8781388851895389683734) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 8855220876281263800364) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1044942876092203076) (lf 6510338135) (lf 6510338135)) (node (lf 1711436586065559612) (lf 127554355527716) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 7674521149379438624776) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 127556637229126) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 10469621788) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 698140414741495816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607919) (lf 112162400469046) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679437) (lf 1044920335231418382) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 6789149493632830849036) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 783712100156768284) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 1098968479434702884) (lf 7986667543) (lf 7986667543)) (node (lf 139104664461493) (lf 6789149499130388987926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 1116988376039227438) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 9298059827641410191404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130537660042870852) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 7674638259462424887334) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 14227767336) (lf 11879686285) (lf 11879686285)) (node (lf 127007083520135) (lf 1130531058946473992) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 8781442887394336833544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 138551351017536) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 1130504671472320532) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 8560027918612425900046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838921751) (lf 819740898585133084) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 819750793317302312) (lf 3825655861) (lf 3825655861)) (node (lf 991305) (lf 1071947981182058534) (lf 991305) (lf 991305)) (node (lf 136905775538359) (lf 9076680872263355498518) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 8855392014166615818286) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 16845946950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259986953) (lf 1130493675819008012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 9076689871766028861448) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447589) (lf 136353133035596) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078771784) (lf 738675561106538518) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1990771) (lf 6124994653782087483412) (lf 1990771) (lf 1990771))) (node (node (lf 466953) (lf 100066497314856) (lf 466953) (lf 466953)) (node (lf 8120639529) (lf 1116992771199516712) (lf 8120639529) (lf 8120639529)) (node (lf 2056403) (lf 1044931880975925296) (lf 2056403) (lf 2056403)) (node (lf 66528440295481) (lf 7305658340891777351716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26940786663461) (lf 112163272900684) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575607) (lf 9150666030031676768320) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 16846225512) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 134152230699056) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 138550143057966) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 1130537656284774412) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369609389) (lf 8559955859918876213260) (lf 15369609389) (lf 15369609389))) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 15033172054) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 1098963531296833558) (lf 5704818709) (lf 5704818709)) (node (lf 68727329169461) (lf 7305739396888977145876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 157236471185422) (lf 954857689941966892) (lf 157236471185422) (lf 157236471185422)) (node (lf 11585104751533025017898) (lf 1117009263874179112) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 8560172045895129923620) (lf 1040507) (lf 1040507))) (node (node (lf 31339370061833) (lf 1144030862041055299) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 1144050653250650190) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 9076428662987640897544) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 130854232637496) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672508964) (lf 131951865233436) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 112713432342661) (lf 747682759421771784) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 131953275027628) (lf 123157516910646) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724082885) (lf 1107970730014720014) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 6051198666989325418510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087049461892) (lf 16107724912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968418967) (lf 7379508363183486566428) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 792724804284579878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513076) (lf 9076545764274534137878) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29140078370853) (lf 864790095440904244) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 1080958476085739564) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 16845930564) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678942) (lf 7305739406784581795878) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 16643981352) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035937878814244998) (lf 1130537656016338952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803273) (lf 8560117987306438590472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 116561655005256) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 1130512368053829652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792661942320) (lf 6789149494732342476814) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100065692762246) (lf 954848888547205148) (lf 100065692762246) (lf 100065692762246)) (node (lf 66524816023607) (lf 95662746484776) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007711) (lf 1107976778201088038) (lf 1007711) (lf 1007711)) (node (lf 140204310421687) (lf 9002902903167637831702) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88858040197222780681601030) (lf 1135007172595253302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 9150404814656219037748) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 1130534362313244752) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 7674674293757002055728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028805) (lf 1130500272888872972) (lf 7047028805) (lf 7047028805)) (node (lf 16175161517) (lf 8781695088973470040072) (lf 16175161517) (lf 16175161517))) (node (node (lf 5301723143) (lf 11544059948) (lf 5301723143) (lf 5301723143)) (node (lf 134702591025301) (lf 704590) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 1130500273559961622) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 7674521155976508391444) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 112163272884264) (lf 1269899) (lf 1269899)) (node (lf 136902151184565) (lf 954873077803057192) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956932425629850) (lf 1130537658700693552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121032761) (lf 6789194542823244169252) (lf 8121032761) (lf 8121032761))) (node (node (lf 31339370061863) (lf 1008918479804039244) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325175) (lf 954873077937373256) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1130538762373087342) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 7674737348549831868472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035209) (lf 16845471756) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992568731861164) (lf 8559964867118130970636) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1220629) (lf 13690830915) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 17046683734) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 10403102742) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320661) (lf 134150351650836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15101075613) (lf 1135001675037114412) (lf 15101075613) (lf 15101075613)) (node (lf 1548443) (lf 1117015860944044072) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1130537659237564472) (lf 14832804045) (lf 14832804045)) (node (lf 2089211) (lf 8560181053094384680996) (lf 2089211) (lf 2089211))) (node (node (lf 1400875) (lf 1144037461594194016) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9298239993616737894484) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 11543085096) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 1130504670667014152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 7674593206973476683784) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 698140415546802196) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 7305586271203111387150) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 188435) (lf 16912449603) (lf 188435) (lf 188435)) (node (lf 7010591510958326464662) (lf 8855392004271011168284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794711) (lf 882796796832153638) (lf 794711) (lf 794711)) (node (lf 9298276040562678857908) (lf 96767089967126) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 900815588220796974) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 1130531063107223622) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 9002839861568947552294) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899528773) (lf 16845438984) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 7305793433487435923464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 136352864600136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 1130531059751780372) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 7674674275065304383502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825393685) (lf 1144003926019784732) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 864790088797028392) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 828759098861748272) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822262) (lf 127553416003606) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 532543) (lf 98961818501172) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 16846028880) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 107763951239216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 109962840309806) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416009) (lf 891797947766325260) (lf 5436416009) (lf 5436416009)) (node (lf 16980517093) (lf 5534662810227242549260) (lf 16980517093) (lf 16980517093))) (node (node (lf 9597698182) (lf 13087653934) (lf 9597698182) (lf 9597698182)) (node (lf 9002857885867424759972) (lf 16912449614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1130511268676403222) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 6493992585651732906004) (lf 16309182643) (lf 16309182643))) (node (node (lf 1279072875734867980) (lf 136350381572136) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 136352328261814) (lf 1135017065582231592) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389402717) (lf 16845766704) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 96768029491236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57728185999399) (lf 116561319460942) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568176) (lf 9150539935839179931724) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 16375832692) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 108863999754296) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672361) (lf 12080300084) (lf 62125695672361) (lf 62125695672361)) (node (lf 1044945627757707400) (lf 747682759824424974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 6789140486433576091660) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 14228414548) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 139653010145376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 792723704772952100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134706483601589) (lf 7231862349700968775702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15033958556) (lf 900815587817930787) (lf 15033958556) (lf 15033958556)) (node (lf 1564827) (lf 1135043453861691432) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 891820488761327684) (lf 14832738461) (lf 14832738461)) (node (lf 1711436586065756252) (lf 108862657576996) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 90068884478223274941366282) (lf 10469310492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 90170356359204) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 6493929528659879837704) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 127556503011396) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 12885426216) (lf 103915728511141) (lf 103915728511141)) (node (lf 98530627489893313900199942) (lf 1130512367248523272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 6789194527430081380360) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740957888523) (lf 3277175) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 1130494775867523092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 6125057700878335901710) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 712727) (lf 774708756574732316) (lf 712727) (lf 712727)) (node (lf 9076653869361651826838) (lf 918828887084204072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794709) (lf 936839992360697894) (lf 794709) (lf 794709)) (node (lf 66528440148023) (lf 8781478923887937257494) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1026919682631049378) (lf 1144013272338382900) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559213) (lf 954858784151945262) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130537660177088582) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 91277957880799342247591950) (lf 112161729380396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874311) (lf 666609718919331852) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355992209000575352874) (lf 107761266884616) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 918820095354028164) (lf 3506559) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 116561923440716) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 1130537656821645332) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145137) (lf 8781541969884674048014) (lf 16175145137) (lf 16175145137))) (node (node (lf 466967) (lf 95660598951971) (lf 466967) (lf 466967)) (node (lf 8120639541) (lf 1116991671687872552) (lf 8120639541) (lf 8120639541)) (node (lf 1827019) (lf 891809493645049904) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 135249997512726) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981531652258) (lf 109964249645128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 8855392018564662329398) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 114361021104176) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 11677646894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 1130531059214909452) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517037) (lf 5534689831825006821388) (lf 16980517037) (lf 16980517037))) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 131955623329876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 9076536755975767752724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832345229) (lf 783720904101576748) (lf 14832345229) (lf 14832345229)) (node (lf 516147) (lf 131948912164904) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 136905708339384) (lf 8781478931584518651940) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 57727649128485) (lf 136350381572174) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047669808) (lf 131948912230478) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876133) (lf 5460866824533992112136) (lf 1876133) (lf 1876133)) (node (lf 3473695) (lf 8781695115361749106744) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 11216124835161333678120) (lf 138550545711156) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15772262603) (lf 882790748645785614) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 9002749775282748817420) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283283) (lf 1335382) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 138555109113976) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 891802896575283236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205973) (lf 9002749780780306956310) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 319523) (lf 107214061289518) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 9371729710346070769708) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1130531062973005892) (lf 6510338127) (lf 6510338127)) (node (lf 16980549821) (lf 9076870031144286797860) (lf 16980549821) (lf 16980549821))) (node (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 8559964864919107715080) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 9076870049835984470086) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p32378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ca8c1c6032169460611881b0a2ff08b406e517d909645bc0d8517b8086031a8bcc3f10bee140c2115177849e42c28bad065108d45ce167810ea2e31cdc39c8605219145be43787f4a2db089c24e80c0a2d7181439e91698b761a7a8b3d0e91101459611981b0a2c70fbc2e684e50811458656a8af90cf62c02879c3f908c243ca83ac07720e9457e36685e10b8545762738408906b0fdc41a514b85de452a8adc3eb02e145662fb850d08450c7e43787b6863b0c741b9831ea2af17543ab8636a1bb05f486e514b82fe452a8aac22d01b5454e0bf82e703ae06cc87e861ea2a31fcc3e2c89d0f89453e006800902514536004812aa29717bc02f81b2a2931b343a9873888530fe4214514780e210b216fc72b02590b6e16f836b05b545163b38581078a1e1c8a1d01902d1418e03b9062a28311a42eb8630826300ec0418013018104b60988015025944fe39590b2a27b0614022819c8e2f0d1c1a08bb08e23039408446758e2e16b438846718cea16ac33847ff912a1ffa89dc5ed0c3944e62f281a4a26f13b42a7513586060bf41c35133879a0c5a898c0e5025522264148888a25f0394087512d812a0352895c09501811cee36687128e6f1cdc2da873a838b061c30681c4a18f0f2486351299182209e1b38837104d449e17988bb103b228440e5125829e052c05f44d989b21b62891c847112f229444b5121812a035a88fc18903f6008a87cc05721f1447617381b2a23708b434c5119802e170a88bc5fb08430fc4210511587e2018c2114899911e2262889c299070d44461b783810455443e0c386090b85443602a80571f35442e34e87b0a1df110487751098c1201a40e05107a20e29fc36f8a74a20f1b843718ae28fcf02043f39105914a1eca881c885101b227440651018c3643fe0d890fd8d3a220287bc8a3101143be87790f7010143ee874885aa1f30fc421088458102211487bc8a30f6143d60fc825aa1e7010420c50f18b861dc4369854ea1df0fc40bf87ef108a06cc38f8422a1db17f431943d9876a0f62875c38f0ef1101e1f78406a1d3228c42250e78a76153424f419382fa064a3bcc7650ef143960338084a1c7096c34c50e18eca0e543bc50df87de172422584068437086c1c350dd8556172c01a8194a1b71724227861ca1b31c243c040c781ca042a061c0c30016031a86bc56f0816127a86ac3bd023a05a2869c3c101a205aa868c76f0e4a1e4a850c3b521411c1638286f30b85433e1cc877ca19b16541ee887510ee20ca865c76f079616443c98605074615ac3208112a193164486250c783f20a0c13050c58ede0f2c3ca41138eda1e0436685db0b850436086800d022502360c2803f0bc60b340d1408b811a0024045479f8036005406b479d800e1e7c3ce46478c8e1212861c07520d943063b787250f2614f436c50bfa02e21c23e5c8a10f9542f62eb8414a177176431a50b98d4a17a430f50b78b96064a85ac187060a070a859c3cf0f211aee35d80daa163061c30181c0a15f175431950ad8256006c06b50ab82f215b40b850a985420e1a853c7030eb9429614c8318a147012c08750a1871e0f7284fc8a311011e5e3b78796a13b0fdc0c2804d0045426e22f908c8937177424d841a8f4b1e9444d4c8b991632242a75099a122220a84bc5e5009a105a84ac86f1081424e00d80d4a12322943f34353854a0d4a847c463211b180484347ed81ce0e1a3d3c7a70fd9026e0a7809aa117092c122838688570fe42155089886211da843c3f908594216303907d8c1e097283ac3f920f91f6683a87d8a10719dc13050818f561f7a3bbc7650eed41fe3208694a0fb183c216507b8c1a070a83cc187038941de0728128a0eb22dc4385073820603f4011507183f20982837c56f09ed41b6305843187f210c2430c8610b2941ae1fc860f086141a62b484cb093d1efe44e87bea0cf15a424f5065914a20ea831c60f0385215e3e788728f571eac42b47fd91561ff2430c8a910e51ea63d48860a0c3210443787ea90c720ec45288628f231dbc3c8505f90762294441505d829e035a82dc27314ad416637083950ef5415e320866c9123224435748ad902a228445650558f52207417950538c0a1a5231dc1f904b918e631c85a90c7541462da85bb0d29413e3d688b0916b181439a4891916a22dc448504da06a22bc35788938f56224a81ac3972069412e80b88a6a07f0e4c81f50498642411e1bd8264a08b06240c58386a02b1d9c33d9014a05b40b455a48798eca21e2821c00b01ad410603680d6a07f1d942b286e10ef5409e1d99026a07b40ac1ed503b905a1f3e45587cea07340ac1ec4b87871e0e2c5c348139156204a81bc3fb07fa153a81ac5650ef940ce14c903183f20e941c3502f8aca0552816c279147940ae454882ca05303445565027852e0bca43cc5650ef520d62f084188fcb1f9434ec8a30fdd1a6e809835a81b71a6c2d9869c81b3036400980da8f5f1ebc41a48078f5e201a3cdc79b10f2169a401c8951005200645b8800915322ac454502580ca035a811c3dd204305ac80fc82b203b22dc3ec501b82d6406645f87e190ee1f8280bc8b7116940561dc858b0f120f74809c8b5116e20aa3d6c7ad0fa90f8652580a5158d0f7e25e857f0b290d6e1f0835b07bd40462ac838d02a9403e2c183b702d1403619683b307bd) (ReplayFast.packedGroup 6 0x494e240809a9a0333fc680854ea0930f3482452518912101a927c7c30f8a4194424924d880e1674210524b80ce4394924c00d0255491e73984891e89491682f923ca48740740b452418bda108291fc05b046217bc0d8523d8b92186a91dc5ed0d521084917d0fb098d481635486a71ef545be8b79184a3ff122486f51b18ec21b343af5181805e139c2448404a203440488b517d8bba105a8afc02f0f39457691b85fb046244028acd0510e65454e25284a31d51454606991510361440642687f7036143fe87f8f53039e3d2287fc1d703d23d02877c24f21b318240e050cf85c204b2865c5f921dd42de3068732a0b317bc8a9504d8eca413281ac5ef2201409e2f790fe916f17cc8be48ab87ee48ba452c0650105228e2219204914301448ff489f8bfa47c244ec05523010c462e98310912b0fdc8af488f80c646c2445c3f122b121fe0be90b690fb1d9486748778eda436243ad0cb2191065e0be8196832305f40c8419582fa0652201c3ef080510161f7840490df0c9481341b582fe06d20d7c17f035d108e1f88422836305fc0d847858ece1e123c5c7670f151e1e3b3878690db1d9481a486b8eca41623bdc7650ef5107e1f8841e884b0fc4212477d8eca1df23c4c7670f1120de227915c8fc720dc3f147d7906e1f5a410c877104120a643b88748f7320a43dc47a390de1e8a425c86f10951f1e43787c68c7f225431f4853912a214a40ac8a110291fe645587f88f4322ac3d0484f9156213a411c8b71045206645b881890d3223c44f485f913a217a3dec8a50f791e6645187988c7f222c31f45a790fe169a433c87d0b4d14c6436853090cb21a4298482390ca14c2410c86b0a611fe6433853086cf208c1b347a190420d9a0fbc7f903ed001e3d080068f331e6400347a38f46001a91cc5bb0cd948de2fd8063094a108291ac6070851476e02e91daa467019c8e3518580c646128d3c445234d451e1fc9146a273061489c44d98ee2136288bc063222d191e1fd8646a1a7163486950dd83c6437224dc3f7093542f61fb90bca16b01cc85a50bb8c0642ea076c14d01d91b663b886d884070624101478f8ede1e3a3c9c76f0f251e563b787948383061c0e041bf830e06fa242c3fb090905860a58160834b06140d241a3830a068a0cfc185033d06860c281a0837b061c0de441b87ee106a3c0c76d0f010a8e0c582a289bb0ff426e419d830a067243cc39b10f1105e1fb8416882b0fdc20a507b80e641ea217c60b085d460e0399182a36b01bc8da509787ee425a918c05d00c63a7a917c497082d48b61bd8375063148ae3e08838a42f113c90b52158d9a1cf28a4c60b061245228b9c4df22e506ce2f7817f242a06ca914c06b210d489e04880d2a2bb00dc8ae510183a64402912c607210d488e320866aa44301a4041509f8106010423847ef8bda1fbc84f913aa35b17748d6510986b240ce14890310525209603380828fab0f3481942578faa0d9c43b8824838701a40c391090c12095412b81c2a43f1a9430b521d80d246523fbc8290fed1fbe0bf87ef231e06ca0e1c1c324370be41c350ff83a605fc85c823321fd48660328084a20305fc11986a52201485e01b90db20be457290ad0fd0c3941ee0c3831520f542b603390aca087410c0415167a2ce186a909c79d108d48460c383070c1a06fa907c1870386070417c908aa32b061c8ca519b8ea6466a8aec3ef0b924572901c3f1240548363068307229144de113829289e313c489b520b82fe08ec0d8440987de1022904c17f036545f60bf91db047645f2903c15b021148162e3874b227548060c39200a4071414211516582fe4592831c187060e418a900c30520c547fe2f79180a3fb01c421851fb8b9217a4352861aa3371b342f0919aa32b18348ca51f98c86153a8fbc07720d522263dc88890c3547d644487b88f6f1edc13e886f101d47ce300842d87f210b2217c3f900ea10ba216c433085947c635c8634a3df05448f6c3d302e147ae2e684eb0dd51f0645187c0911b227444650f7a1ee09f28f4c0dd045a09f28e2c17f2389479e0208084903f22dc40f8366a3cb0fac14951978c02465a8f1c3a505b946060bf81d1230147863668732a3bf12a48e691daa3bb174c32086b10cdd476e2f984a9084147662dd8698a3a70fe48e951d7807a02128eac3f90c02474e233842c89ff061c83144fb89f614d427f511d80c644728e8c39f045510661fb8418a39f00f404151cd81a6472e3e288488b5716ac34c51c98bfe18ca8e3c03b010547160d8827f21ef43dc3f7519d88da46728e1c309025d46b61fb804723594706184812ca37f0fac8db51bd85920afc1c3511da2f245bc0bf911ca3770b3c08651b982b602fa8dbc15b02e146d612690b0a36716dc2dc8022a3630fc41779159230a45be8b7884aa35f0fe42e9804708be46b624e8416a32f175c8cb51ab82b6010c05f51a98e4a170a8d3c05722f10c4635f8632861b0c341888386a34b1ac48c951a388be18d28d0c2fb06020e1a8cfc3eb052121ee452887b0b4d21060c381c28f4b1e94420519d8bae18da8cdc4f3059e1c4a88ec5f922394666320866ea32f117c3185195860e070a8c9c6410d31464635885fd0d31463e170812ea31b1ac483f518b8d621a628c4c7cf0fb5441610083869077441441d5187805a458a8c2c17f0bf6)) (q (ReplayFast.packedGroup 6 0x22c2198f790f823d047a3846700d611847a58f49238e3d1435492471ce6131492e91fe8f833de404580a91eee10cc233806b08c2471c035805b1d261f042f7812f03a61aa472c923f22a21a740488881247a39e23e0c23100b63dec7b38e7d012200cc24480d30f861f0483287bd10b6101c05584c50b3a09dc8a84e9380d63d4c7a88e750bde47fc244883d10be3a4c72c914909893a4e7a991ff20ca220c2e486170d464a5c7aa4e81a19e06d273dc5fd0ba61ac431946218ba618ca097c1d30c4102a6756808b08663de4097846708da02a475441198a0a3bc2054c12f02323a3c7bc84a5011610cc91b884720ca212442f87bd1cf602a47b885251daa121c7b2803b238e3a0400991b89d03022c219873f1ef23a0426386a1159e14149378ec50bfe3bfc3194e8f8116119c7bb4e838ba64722740c515159d04be08c812f01163de4252841d08e2010441292790e7e1d2c74983eb06b23c0c09c8ee1059e3e02097cf4d0232016c0bf808b08663de40978f6f00d611848e380831ece39f494d8025007a02442448efb253a3b72097cf79025e3ddc72cc06b1d1d04be7bc808b025e1d2c3a28e931cb23be42388f731ee93966219806b08c2471c041803d1db24a4441e87bf10be3a0a097c74500b605fc0339233104a3964006812f1d260c2494a8e809d271d3c7b14e8f894e3dec21887450c16181c7bf4e59822a3ddc2308f670e9e1d143a58f691eb1046604584331ef23a9c233846d02323a7c7528ea3246217ec76d8e930a0a108c423906502723a3c01e8083002a04fc7508eab237e3962755c0330912458c20291731d553b6e2fd80672466209472c800d004a00f4244812f1d1e0b84273840510721a7487481b5222e08b48a985fd0d72464a76ad11721f6130a08cc08b1d4e11b423384331ef20464754cf471e8a129402e92491de2141420f884710921ef442f80a91ce604fc09c8f43237e3b5208ccea702323de404584331db648dc424885f108e1ef483284a5250a3de4252808b086602a4754803d0106004c7b2815b044e02f27b2d259159d3aa604584331ef23d947548ec5006e139c202848702613d969528f64a50b212442f88470f7a3dc69198e8381523a0a7b2ce6923023b1276dc08b08da3db273dc08b08da3de425292491d523bda098c227026104660458ea708ce04649198ef9027e3d6c1f58139236e3b6a08cc08b1d4e119c2368f6507de016c0bf84331ef239ec04880330912492477c928f07d604647b886b90526081405592850f75046677c8f79159e4a4c261885d02321e72924c06724914a2e1168205051d49de1e783868153024401984890152130c0a8916d8b2605ca753cea71d594146828873c9d4f022c753847100823de48b68f47094a20947788ea91e8d45b60458ea708e249dc8b6928aa4f33aa477d516d8082022c7bc80830026019c93c83eb00b610cc7bc9299246e212442687c510be1fdc95084c70d420a4411680d3036a024408e916d1cd14a862c98178a5333be408f8acea527145c567528b9d4e022c238804125163d74041806725254a2e0458ea708e201047bc808300ce4a2c252928f9eb604fc77c528b81163a9c23880410106019c7bc928b1eb63aa477a528ba4ee10cc0eb8f0305ca4a2a754c505159d3a9e7a6808b08c201ac2198f79251e3a9c75185ef0b92471c72c91ff20ca220c30b86a31d524a5e3038430a51f4a64045806b08663de494b928f239e01ac8e3805b02fe4a8477d8edd254639f2950c5ef25414a9609c8e60a5434a442e483eb25414a4641b9290a543419444186170d420a4c0b890ab0756058294fc2cf09e94a6e94d8e7ca52b0fbc04891ff00664a5441c529781161184035928f252d4a6694c805b02fe022c230806b08663de495092a5238e39f494d929f1df54a6e244803301220fbc94d929509be139c3dd8edd015200f40a880c6a5370fbc0488489252a4a6a952c1d71ec54a8e01b809109124a72950cf6703ae3d6294cc08b08c210cc7bc806b238e016c0bf928f252e4a6477d8e7d253f02440198489253a473c76e529d87de03842738799253720e4202529980d617bc86d9217110641948ff91cf1cc14a5e8e78ed8a52b1e6406f812a9db33b6477b5293827e3bea948d1ff1cc14a3e0359249a492020a946c56709ed457602d915c9ee73dcc8cd81391db545263548f569ed33bdc7b591491ed1188691f86a90d3a1882945c05b24121fd442592371eed3d2e25384310c0e3d2a7bdc4a70862181c7bd522b81a648ac202524f9df23bdc73484a500ba0244244924f01a53b6609c8ed8a51303fc076474d8b8e1d3430e51ff806647fa943c5cd08114a1608b8798a507047c08e8bbaa503047c558527f846206c293ec3690641001e00380d2a4f701042eb8416a4f312947bb52778bde17ec7b751518462454293ac5ff0eaa18da212c84b023e1092939c04100d6021277fc5d70baa3bdc77f9271806e458a937c5031e012e4e5d08127172549b60348086a4d717fc3a891e0a4d32a440938ae8a4cf0a7c07650ffa1fe3d747a181d31e9d49962ce8406800f1f140035263a2ea108a930c4f70a8a127a92fc5050a0e3dd292ec85f1079496e13c90148c43220430fc6210b3a187a92cc5051cd13dc625384a51ee120d62798834a4af01ac21550598e8e416292ac06b2119) (ReplayFast.packedGroup 6 0x682257c241259e12ba975c0ef25d54cd63eb88b3263d4cce2b0877ca2531d9c38e829722521e1a998c6d309b94cbe182807320ed4afe36a92bea65b049c995c78b265340640b650838192420a993d32104814c962ef819ea6471cac3c953218fc2201296bc58125ad4c7e2b0877a90fb158443e42b586c6081c15a531d88fa123298dc6fd0f014c662ed9198a62f196c32785c2a62b0ee4979c58725e54c4e1dc8786a5ef162c97b52df91664b7a988c3950dce1dea987c58d078a4bda986c67d0f114c2e14c82d8a613177420c53078b1e4b62982d02b0ef9224633d8890a60715ac3c0530188fa122a97fc4d509e90ade1ca82b70ef54bf640e87dca5f718240df52f983963e2297bc67b0f114bd6454877aa5e71c6c3c352f18b1a03440b652ef8456177c0d152ed873615943be52eb8db60b62974c47d095d22464488788a0a3181482852e7878a406c3c352e58c1610a2971c6850f1122b60798154856f22b415b52e18aba1b7c3bd52df8dbe21e2410c821117d4b763908786a5b7048417952d9877e4b5e38e8786a5ab0aa440f52d3902a0ada923d247091505661c8855b014a03e40ac52d18bfa18d2967c80710b1214e42987d2a59b178c0cf52cb89f213d48bec04b22f94ade02492b6a59301240ce4e15822a1c6418d4b8f8bb2067a58acb8f17a6029458a4df580ea10aa02fd2c900be018c0308df480bf4b2470a805f1bf54b26029805500ae3c22963c5d122054b162ec803f0341468e2eb91a281d303a401152c38bf606c2960c7e722054afe07382a2a57b01bc73c509385c208b4099c06d212604ca95dc06d02554ae60909184a56f03a408452b580561f9c94d52b384b203721b3c5ef00aa3a3c9048297077609044018366a56317bc2e586a90c354abe2c88792a50f13ac9434e6980de39a2956c091035e1fee091879c8473172c01585ef00a21ecc3d890910d3a21fc0ca88a11d1e482414b8391046e08e440f87fb042547662da91d8a55700a42288f74a55301140d0526f8bca49ba953c7f508660c7c040524580924912952c6d105453d662f2804d1eb14a8e0e087d510814a7602485e305a6068a94dc5cb22054a662f2804d08354a561058a16a527203413e52918bda111c01588898b962222947c0e909b93dee2e585e90d4a3dec8815285804e01440405279859a068a937c04d083122264448080a4bf121c20348ab88ba22aa92cc2cb021144b62f486a3094644b2928c5d708d222aa41ac04b106922ae02388aaa49f1024203855b09ae4936246924790a621928b2c5f522c949162ec923b8596068a918c5f5113948ae03a908ca44f121c909c5d1080d45ce3009172a37317d401391b8a407174492851cd8be647328eac6c308d218d28e6c027094643e28e5c6010c69471614c831aa37f10cc7b351b9847602048c7d10b036145ce2319146a2cf459c90785a90346068415e821721160e1c17f81bca2cf087c163819ca2bf117c20b51598c1e07028a9c11d15114546354843f0c351eee3cc87bb0155452621a915ca25b459c21051038062082c0c950fd85320f3418d50d984fa440c30f509f807e02227b2c03f00d23d9283cc5d903413dfe0e9927f21fa436a7bdd0911106186a7bbc4a524753dd627384089ee700fc4124f7180b608c42f791c49ed7412c3c44f698a0a10f42114f678ba2064c83084089ecb180c2ec8f59908207040d187d503413d562f281a28f0b44a43c24f518d8618d27a5c069238d3d162f281a09dff01ac8ea4efd81c2024401783f124261f1277bc03f03393b7e01f80829d5b08141494eab8036043a752c25322593a3e2f781d90361206e40d82f29cff1a7473f91850036463a740c5fb00c608cc25191009cff17ec031869d22fe06c273cc2590c1241e2734c25921b1311e282926e909349148ff47c580c2480a20fc6ed0b85070e36491630e4621a441f40a99d5a02a4740808b08da119c2198f791d1e39e475280690c06070411691c7094a3aac02e8edf24b239a46228c47083e211c42490650f8a034c09c80031cc2458c73f813f1cee1d5c16781c307ce0d6276fc05d094a024401980d3249e1f142828849083d3aae02e8ef71d56472c20f4ea59cf23a3c7bc80a91d0201a48e38603038208b40458433094a017475288490f8a034c0488f649cf33a3c7bc80a91d0201a48e38603038208b4045846d0866460c83d84a51cf244c477e805d094a024401980d31de61f14273884922f23b7a73cc05d1cf23dac04891cd22f13bf673b81451cc13a3e7478e809df3141477a4ef78a0a3bda10ec3eb02f1025e10e8645012d3bce048848924553bc61e383ec9dc300cc2448edd898a217442d906521d2493276dc05d23b608d48e64ed98d521a8c7aa4ed785320b5276ac51715d53aae77b8e7900b2489a754c2010b853a06054806901163a0484f4ea7860a04b2752c05d23b6107c2828efc9d4713cc20d4e9f846a296a749c5b30cd53a06054806920d5025e04b82029cfb497c77c40a981523ab2739c7571cf539660e7911c8f8718148ac40a981523d323e0c70309e902a63e0805d011610cc7bc9237109a1fdc2fd80a9046206d474080df823a3c0a054c7c101523de4045843301be3bcc28284a5159d045e08b879c81bf48dc423817f00ba0fc403392331cea0244898812b1dae037c8af47c18152))) (q (q (ReplayFast.packedGroup 6 0x1af42e9853b0a921254234917d082a19bc33885b3274a45029b2c36f06fa2e3c9b7804905b148961a582d89baf19043598dd70ba648949b252bd8056009c62252258bfa150c1bb863310824c8c34a510d83ba4b1a6ebd3851bae301c6aa8c5d184a35f40139393221a340c96385d10fd60c7c91292c1250a015464393951a454896219843b244a3652886cc2527264af49e085e70c0e18248868d2301021ec482e93c2a783190435985df278219b29e2c04905714f0e34e889d190d4f060c2836f0a764dbc0cf80110dea1e029c9c64103a207740f38d231a0635940c386090bbe4dbc9c980110b854e1660393851b89211602b8845234d4e169c286b30c82150c1bb93bd8f2617f434a53858bfa1acc1b783810456177c9c28632a6cb17f41c0837726c94e162fe86410d660dbc1c0822b0bbe053c0a6909d0a9a052c1bb853b0eaa1d441f687810cd618d48348176a6ff1c9434a532f82560c6a4a8c4e512a14af60a7814d213a10cc9128c352537363421d8da4980f301c22d8c34a523029451a514788a6363283ec38106ee053c06e907d228d375e2ee8dd6a37708b49ba5199a0ba31d284ccd771db633f26b6c4a51ad93dee09a8cd48b7716ec3394edb80ae4a4273cc063206937460488c8d89523b6a616c1df2535301e6038c35185a32346c64d6da0ba31fa646cd5503d60e040a6836f0296053c84e822b191a31142e5802b1ada220c8488195054a04f40a18c43187a012c3884d6d829e053484e8c450b96187c85c913b0d52318462b8c5b08ba4892646c5dd03d637446b68c8c9ba3053c0a6909d0bba07ac6e8831f110e187c85c86a91a0a3de46ebc49523313746013814d0102051c09e805519f6331c9c28cf49adb172c94d90992769323601381eb04164a6c95a8f7b0fd21fac848800500ae01543df831f110602ac30f84870d4219bc8dd86411b3130b66aa81eb029a053c3a7874b0e8a363484e8dd1185a31946b68d07256a3dec02a80511b9234ac64683071cf137460f58c691a124ad47bd805500a237346979395191d30b60a7814d213a0fdc0f58c6d1a164ad47bd80551ba1301e6aa8c3503d6355460387450e9e00b46eb8c2d10724194874888323f64af499791bb1b4a146c959532f80aa020295ecd55180e1d3c6eb8c2d20ca220c8fd87450bda17bc8dd8da49baf00b43a285c90f660c7c8328887081247ec28892bd0bda17bc6d283f91bad4af63d890e9256636941fc831f110e47ec3d8869d0f6641946eb88a100aa06c4116937ea567015c2114c07980e07ac95987b3063e419444393bd21b54ace60381eb278217246169065110647ec86d93b5227617bc6b991bb18ae36646d08d1b250a0c1c95e8c80a377053c8dd8d2f1b9a31a49599285191d46ee8618c31827a33ba616c1eb005a17240a788370812458c26f8c2d18a24a1406b8c7a985b02046168055029634ac8dd8c9c985b052c040813d00ae30b4997810d059e339a616ccad2402325a60ec14d029601240854c07a78217245fe8c1500664f0c0ef81d31816303c603883722c6300c94e8c2c980f465461885eb1072419487488830c2e1a946148609216a301c3e2843118394f0e9e185eb0bde30c48ca8c0ea78700cc2e4814d0296187490b888318064194848840922c64b1c26f8c2d18160b3c0248110a783051c61a53bd8bde17b42f585e9277a30d46ebd1871bae376c6e8c5db0d9a374469993bf8c82443a9dec3f91b494eee1f68170a773073467b529f829a052c29d854902164a7c08453b78bba4eba9dac5eb0e8a18729d9c5c90b9634ec0268cf6a76307b40f28d37247633da9d7c495082d4eb637d8780a36705340a791b2a7570d340b853a98476477a9d3c5b30ce52d6e2738b5aa74b1bec27c53a38d6e134a9d0c09101554e7e82e8c86a73b32049598d1aa737111422b8d90a733101c9cbc83b01014e560a792b2a7270df42a4919526ba1b629c8d391009a01046055391983200fc67e538fa0ba09829c6ccd51ab24e2e182914ea71332b40a08d5ca70f05340a0813519f6331c9c2c30502514e0e0258c9aa703302c9b481eb0382180c681537f829e0374649537d987a04d4621537b846a09f29bcc0dd19154dde9bb82350462349a9bbc54d0a8614ec2a48c770466322a9bac14f01b94dbe0a6814f26dd4dce2529360a6e3442c040536f834206142d78022a6db0edc1ed536ba6ce11b49b4d369038e0774607536999ea07446055367a6ce077c0e98cf4a6cf340c0e38d22a6cb1a649b1d05d04b54d8682e8c3882cf047c0b348778ae20ea443b535f8c1e01dc7ac535d859a067a9adc0a502ad196632686590b854d662ee85db09e94d5e2bc93450dda1c1a417c81d105d4d56083870309f50ae616982b8a6a707fc13053518aaa4c72383c6570c96170a37ac6f50e0e170a9a7c47b08e6180421852d7877e4b5a10ac0b702c1084610a835d042146663599198a69b11342258e52a6973fd471f84591fed4d262b986fb26894d1e3218484a68b0ebc3c05329878a4ca29a1c38b04d64d0a1b1c5bb0e290ae62f181a484c70d8c15c425f84c60dd412f534383e2084a9a0c68f267948b6916825ca67f164499ec3d10f290906068868504814cee8098786a65b163c1e2872126594ce603781bca66f19f419ec3c50b1e1e2215dc391031e0cf415d52cf8bbe) (ReplayFast.packedGroup 6 0x35dc656935d250e3672445cd81162235a4943935d1b9116862a685430a7615246808cfb00ae46648c19195198e222c684409f90b61ec487487b31aaa082c1028027085a301c3f589bb0ba6079c5d9809f239a168468286410d6247748d1c66d21ce30648ccccf5246e466260cc3f70bfa05341b7853b029e061c8878023081e460431845a1a39a419410280270a9a05342a1853b0a92053c84e849f23ba3604203859d21f21294078d05d1915027e832820b040a15340a6814b0a76053c67f909d093e35dc1f784070b4217346ce93c5195a2c2404f80f097671fac02b8cff26de01245d9485b9aaa082c102842d180e1fac4dd885b00ae01540298d1b19fe33649b7918300924e225d9c1411959216e6aa820b004e10b460387eb137602040e881e710b6346c67f8b319aba460c9228cd9026a32b242dcd5504ee079c0e8820b085a301c3f589bb029a053c5d984c510b643a421085e70be62cc41fb909d19ea34146148cfa976735540f381d1041605340a784a3094a2cc484e8cf51a0a4e0412c8c74966335541058205180e10b43f589bb0a9a14ec24f91dd02862c466828d69248a32e24ded18319c926ee2a6814d029614ec0a78c5d184a36a46ca802708820fc402b8b311766082c6818185213a127c23a8d7d162226ec4de809f0046012465a80f10f6602040e881e7026a348c5928d6481e341943ce80f108092ece62e8c251b52365459884410a9a05340a5853b029e30646818185213a127c23a8b11170626f40118049033232d40798bb298332cc402b8441004e077404087b30f7a4e849cf4b3180ae1104013814d029e12246be909d1a060774105808125821ed42ce880d21f2129425c91e9190d1fae60387eb183230948d1814f029a0fe40c3802300962cc28d1cd55180e10b460c8da9184a31740a7814d07f21fac0c38023004a35f48468d03009232d484d814f029a0fe40c38023004a31746d4908d1a06012465a92010282359284dc13519c1423622691a32219375e37686d89853061c9014c19885a426c9a7908c97fb114422b8d7a96f3051c6284b5b828e35a2583c14719491fae3f591f3246210b46eb8c2117fa0fe42a6814d0a7615240a78b07030a4274011849f183201242448c0309ee2d6a583c7eb16f21ac4320842d0ba615341c0836f0a7608ac583849f0cdd2de69188dd7181e10b45fe87eb1aaa0e040a6836f06ee053c12e8c2904664b1c84e845f0456302c1058b78a58f30845fe854d0a76127c60c8489165948c66eb8c0f085a30845fe87eb0c020fe46aa854d070205341bb853b0a92053c0e79369182a061484e9245093e306460184f70912139c901825d185208cc5cd52038ba60df42a486411cf6170c3ab87550db1375e3f58d551bae07440f393691a2649148dd4dd79aaa10b43f586010ba60fe42a6838106de14ec6eb8c4900aa48c4901849f2282315404087b30f62419434e916518c21904358866f0cd608ac0c291630b8631943768e7aa40748c46eb8c4900aa35540a6814f213a480c95e8c61221702048859164a463375c216845718b5375e3f591f31bad480e58387eaa0fb04d46724dd79aaa10b43f586010ba60fe42a6838106de14ec6eb849f20fa1904358866f0cd608ac0c285c31cf646063768780a0fb009c1fc814d029e41f40c280230092480c02a80810f661ec4832869d22ca36b46c091811971480e83e814f029a0fe40c28023009246ee0a18c9ca0fb009c83e8d1f1a2e33d496391a3a0c2480a83ec02700aa02043d987b121221a748b28d05258e36026ebd09b0fd52c1e30086b123451fae2168c071aaa0e040a6836f029e31746128da91a4607443f58d7d213a250e11592951a051fae02a81d1004e122422680810f661ec4832869d080e167444e81b12376321a216cc071aaa375c4a18c5d1b7230940138b0724621fac69181d100aa45943f887f521220c7c040843320fa321c21691b3009601246be910d1a051fae1fc814d029e061c3078023009601246be8d0303ba4b1c3f5831f273e10b62169284a463301c4a18c251663050c65a4b07980e250c6eb838106ee36549c78b069653079c6b24b25a7163382583cc07128630946eb8db91aaa31740a784451ba203746434943986a4f1c6aa905d0702375c1bb8261029e05341b78b29045642748a086bd0a9a150c29d85491286179c30186010bfe4ddc4bf879703a24e1459a8b33165e19ec6454943a78e355482e83811bae0ddc130814f029a0dbc594822b213a45040c286bd0ba6052c29d8549279207049bb89430046066402484f712fe074402a8b07164a020459887b101f21a7465c923118e125fe6248d271a36374463b4943a6ee250c4bf81d11a4e346c2548c76a793118c31a53c7829e05341b78381165208ac84e86bd0ba610cc8e5929aa78309749ba5141804e00b462a4b299bae0e041bb938f1bae450461a8b29278235549ba90b126ee295c846929aa78345042a69069029605ca594c6bd06de14ec3388781029e035c59453bb83ba079c67d53a58eae18ca594c6bd0ba619bc2d98c351bae35541c0837704c22ca40e881e7038218cc3ab8d1296530e046eb837704c21af42e9866f0b6635541b781c10c664ddc3ab8b1916660fb413c8b2882eb0fb40ba539386de052c1bb93baa70b014444e87f5063e423c94d8080a283)) (q (ReplayFast.packedGroup 6 0x52c01492bd24b230f235bc6b725a125a611680d8815b04e464e409f813e12fc4a180ac92cb40a452b494f92ca113c4a749659aee110c6be494f886e36524a1c5dd008211ac9d740ad929e0dbc1c0809f128600fc11580ad1aaa259401e8969252a30f24b4c5490a7600f427b85cb007e00940a58969032220dc273884316161e9c079819492d3052c59180f51609259601e803f00f614ec2a49391193613dc2738a26929f027c4a1803d007e02b44a78d5503d2077c9b38cfb19364e2c09c8cc69287020c04f40ad813e02b43db8942815b253c62e8d5507020dbc0c2800f030e08ac6819367041602b24a1c94f1afa25944a18d55013e12fc3598381029a0dbc29d8549029e473c27b8cb509ce2b7c47d82770046290c01f822a92cb253c04f8d5512ca41744b44943929e317404f8d55070205341b7814f119a008c01f894292d3253c6dc8d5507020ddc1308c87046a253c6dc8c5d013e35541c0836f26ea45640e08c871b2a46cc254803f0456340c1058b7a92cb36e46be8381029a0ddc29d8549029e348c12e823314324d9c0e785df007e068c6b28023011a0b2c6de84fd196a13ac4c1494f897e027c6aa838106de150c1bb85d30d7a11bc31a85fd0c0617fc8d9825d0f2e00fc9ba822b26ee253c5998b35165e2c6433d8c61041634124a7c38106ee09744a78b7f16f62df433d8d05038e349a4a7c27714c524f626f80f5183a32c23f4cc2d25261fa247acd770946360242ec03f26dd216e62e820b1a0506460c88c548b4312242d0480f990e08c4691480b99ea08c463a47eb8c8246423dbc14d029e0fdc0208022897f150c0a5853b085b166c0b944139556280c0528a3c83330e041bb93c08323082c67e40ad829a053c49d893d0045027e2168db5186a12fc04f87eb082602b40c8848926e6315a0c8cd6d1aed02b604f8c35097e104c25c84b51aaa10b42438c070fd626ec2a68381029a0dbc2a183770a7615240a783f7213a08ac8ee81990f6e34046cc81dd041602b4253880b101e32043de9091063e03740c8808104ba00140c380a7004603cc0258cac8f6f15342a1853b0a92053c02b84a3094a341464581dd04160374040822d0f6d06660cc8c56897f05340a792bd213a4502209cc350fd6104c62b84411aaa10b404f8487180e26ec2e9836f0a7612fc2f385f30bf617dc6308c4918d2190435881870cd623d408944bfa1f207440ee81e718923114628924523064df2209c09f0912363461a80271aaa10b404f8487180e1fac4dd8381029a0dbc0a5814f213a08ac8ee8413162a1a9c25f8d051b32077402b90f90b3a4b02209c14f029a42742a685430a7615242098d0103ba082c5904413829e053484e84410826082c6854413829e05341fb85430a7625945c280230c5e104c2cd8b91171614745c645a1886a00cc2628ee110ba00143de80aa813f30d421687eb2736027a056c14f0d4e4dec13e917f1901027e6aa842d180e1fac4dd814d029e027c62b8057015a07440ee8c49188a42745d9914118aa1a843588edd0333128c63040ad80ae05340a780ad188a42748a08c5501021ecc83284070b3a4dcc87c40ad80ae174c6aa838106de0634015822b01021ecc3d887b520ca43a442f921318aa367463086410d6247743368c19189248dc9b0409f9aaa301c21687eb137615341c0836f0a76009c056818d03ba4234115809f093e35dc8ee91cd1b01027e04f80ad06de0e040c6822b147e0fdc1b78381031a08ac0a6814f0332233c011419986de0e040c6822b081e28f2056c09f1aaa10b460387eb137615341c0814d06de150c29d8549029e02b41158d0103324da49dd8187230646546638d090a1a25a45c4938700464e0c873419980ae009c2e991cd010234143d886410d62477487491a2815b027c6aa842d180e1fac4dd854d029a14ec0a7909d093e02b40a7814d030a052c2d08b1f1612253c0118049033232b40798b3a8b4307440f38b311a3502b62a6842d0a76053c0a6909d093e027c0138d55180e1fac4dd80570b42211c42690650f7a1ee49d080ad010207440f38ddb0946216c20284df01ea307485d485b9b02216c63f50bb962232747348c709bb7053c0a6909d08e62f2a2d0c54d085a14ec0a7814d213a127c04f8d55180e1fac4dd85a103ce1534216853b093e288a42dce691a2d168602b814f029a427401385a110b6376c85d91170842499468b50bb8a860ddc25184a520fa19042fe8e7b0eaa1e4c3588694a0fb15341c0854306ee14ec2a4814f04ba4de27bdc54306ee1ac43ca8dc924d637326edd24500ae053c0a6909d23062ecc35086b11ef63b842518dda9ef73dec654485ba48a015c42187b9010207448dd8057029e053484e9183232a216c2518bb30d62376e83e8b10976711cc85d485b884217dc6ed45a180ae053c0a6909d004e35642d081d11a26216c42e8bb3107a1efc9d08c7b1cd235a46cec6a7094613125d9c14f029a42746ac840509be3074652812b026a334242dd0650f7a101c9d0859d18f6108473484a31ad116860a7814d213a35640c2814b01022c7c584894f0f66008c83280490332101465280f91675027e0138d55085a301c3f589bb0ba615340a6853b029e0814105885b0f661ec43da906521d2217c04f85a1213a127c8ee814f029a42749b7804911161a9c26284a31aba) (q (ReplayFast.packedGroup 6 0x3760a680dd00e604aa06ecda50ba61afc3018633132e03740f08c0b1926303c254814b27562a22607c13d19a1302e4cb860305c221040398c30980701248464b9f809a42324cbc0871869164e043836f06fa2edc16c8223171d06be2c981ae85571ad44cb41af810e300c15581af173d0aae60a82ab1849300e043908d0092302c60a81451805302e60581471ac9302e0f6814319492f765f88bdd0cf62fb2216c42d184a303c0eb8c14976f2edc6058c0f03923052663cd2703963412555cd0b039634ca42ecaab10ba30923d2c7a523d5265e304824f232510b62168996976f2edc0f081d519e92ede68981cb19f52e7e6b281e519f506be0f681ae95572aac69181cb1a052aae0ec81e519e9265e6b281d91a25217660781cd181510b60f681d51a450aae0f181ed181506be61281e11a0504de35f8603160902b62ef82290341021e0438067029a04aa043c1af010e00f45cf814b0a8614ec216808a810f04dc05681af029a053c87b808708de11b42338aab030e01a4011899719ce01a42a4853b09ee06bc64b8cd509ce0aac666809f03b6217466342ab86de0df4155499780d2152429d84f7035e0dbc1be8cad1aee139c67f82ab9b522edc16a82ab132d33fe2a685430a76152469f809f03b621746804ce7829e05340348187004614144814bb79b5246d40544aab827e45fa043c1af015a43dc2e9836f06ee0df49368087062e0194035917f1556327463b8d1b0a0a339c6d4889f05aa33d469382ab09522eda673cc770ba60e041b7837706fa096c68781db19ea068c16c86db151a297c174823504e23dec9344aaba2fe06bc1be8377062e0b940e48aab19ce14145464aab8ba60e041bb8da9113e33fc63a8265155634128bfccc9039e07246668da9198d339e68d81cf1a7d02b60d78ce7015a43da673c0090076027c35f85d30296150c29d86030c6a10b6237842c815b00fc056813f198d02b60e480ad199104de0d7813719cd45666b28d030392348a675cceb03c6075c67a4ceb99f60734689413799d604dc87bccd10272329209bc03f03c6331c09b8c9a99d7338465a81371ac9339e0d78b9f973e35946738da91a0607249108d2299cf06bc6b28ce71a8e073c6914b9f835e2e7c6738ceb1a1e075c69b4ceb83d2074c6894ce780d243da5cfc1af1b522e7c0f181cd2442344a5cfccfb03ae488467a4b9389324492555c23b09522e4a49ec38106ee09946398cc919b23394675850304762aaa0d7c38106ee14ec2a481af0b264564004806500d201ac033825b199233346398cd903a6071c1188ce1198e2c54922808d19ca24f464b8ce709fa12a466a84eb173d45662c990f7a38e027a42ec22910b93bf63aa91c89b5300fc8464ba18d7e174c3374b898d7e174c8e541af835e00ec0048b3507d6027a5bdc36f0a7619c433785db0f011ede0a6814f0b7a16fc01141af835e164e0a5915a835f164c77e87b7010601940348b7b035e4a7c05681c7015106be58a85d300d601a4032814b029e06bc6a887550bfe18cc892866101791ede2c98efd171202243db81871b512e262ee838106ee0194034806b04b636a45bd8b1524ea02a46a881c726ee347c63b8d1b1a5e2e245d04d5186ee0e0412d8d4318f234fc6878d4b1aa22e2411d8ba18a1a2e825bdd36716f536a6236936b16f7351c9dc8d0e8b273bf41c0854306ee177c04681a3211a06841658229013e0194034825b0b2624f45bd86411b52198485dc0db161a1e4a6d4c53b0a9213e494c4b7b813e01940348b7b1b5201ac1bb838104b62e2485d937714b542ee04f804f189a351c69f8d0f1a96024421f93a896f72dec63c4da99a86347c0e98da8961b181434c493d8a76152423684f92611164e114809f00ca01ac1bb838100d2096c165808d029614ec2a484fd035e164c58a937713f6297452d8b8b1279164e0d7809f00ca01ac1bb838100d2096c027814b16f6164c0b941af8a9a14ec24f809f00ca01ac6a18c79189a34ec69f84a5035d164e2c98b0c9dfb250c0458083086611bc232804f00ca01a494f80ad2176177c84681a104523bf409c8cb49dfb05fc2f781d318f2313469f8efd194142ee09c8cb5039a326a846c223259d40a62f192789eef08b434e81b08247048c3d847e58fca064a770c265051d3b760a6814f030e01dc0114ddb8ba200e43f3c7e703251e6612980d881bb093406e45a3839602020d7c4891579048e0bf869d036206bc2d181230f3136f60e584590bde22226dac23114b135b62c7816a98ab01c49ba40dd829e01bc06e4c458c2e417c8ff4c2d9a8636b48b28d1e985304f46724c199aaa07446994c079a9607446934bb3a1a62e4680f83da971b351c2238d3e97172df45c4c4a7094a36625bfc07722b10f861f08a1096fb15342a1853b0a92321464584a319012c365868d1b03a636525bdcc8703a631da586cb7b1b5212945864b7b83a62cec68f4b0d8296203c65a8b0d01ea2e7a59dc43f1eed2cd60a5817096632cc468781eb1a452cc60e881d91a8d2cbe2a683810a860ddc29d854904c2289450c80d118f232146459377094601dc6404b238b1e4c1c80c90d49643079c6894b1f8882473258ac017003217f49014b0b846643dc8b24b098c8218241bb837d0ba630a473d910f0e4e0c6a582c5d30c692aae2548ba0937704f46214983829a) (ReplayFast.packedGroup 6 0x12fe0a5814f11e905d63d3887e800701e4043814d029605d40c384bf000625a46cc85e90d4a22248fd85c91106221c832831f0812020426f804f00a6336409483051aba05048bd8cac9113021c0a6814f1aee0fdc0238023111e013c4444969813a021c0a5814f00ae17b487c80810f661ec418f9065212243a4443842316122fec59485851b0225a424e887f040a03122c2c5850bda17248a88b21080d2ca65fd85850bda02740438047008a360468285c924264544590c47d249d2c2604386a5094647ec4dd8047008a42624ddd1250573126424e8d7a8007061c043814d0296053c0008025000600b4015802912d21a944478c8d0b3e01bc01183f7213232a411482b9018a361424c85c7225a35ea447c54d0296150c29d8549029e34044478d7692d3052c0a78d81111e34122cfc14b029e31fc4478c74897f05d403c80870296053c2cf84bf11eb009447a459f80de41720bac08707020ddc12e817500aa167c69f8d4b116e036463c48f5805a00ac69d8cf7111f1274446c22901891a1e004905c8b3f05d402a838106ee097403c809d010e167c5fd86870012009402280811a0a08e483e46879726167c6cc80870a9a150c29d85491b5a457406c8c8a8b3f17bc02a80870296053c11986a522ca40d458587f30fea167c2e48205111a0c7c3438081004a031424c849d11ea35ea0bac079010e343c68d8d270d4a3b6c0568cf480f3021c04f804f02ea01e4037806d111e2c244b489bb1892346c66480270bda2c8404049bb810e027c03c806f111e05d4584896900da26ec8a080270052313462b8c431662318461e8e790276171c628919b18c926ee04f806d009e021c04087b10d3a3a3c4dd8233027a33324ddc09f00da30a24b4c09f009e351c62e8d231b72009c885488f82ea2c2403c8b5b0c82027c036806f02ea013c043888f12d2315c68d8cd9004e02043d8869d1d1e452c1168b0d1b4125a6043809f009e05d403c806f00da19045ad888f1376021c01380810f621a748748b29199225a4747488f9b2a31746918ce1004e17ec44780811b821ec47bb8b0c96b705d43598da5088a021c510817500f611e2598cc5d188631246348447111d01e60ba80791b49222e089854306ee1e4a03cc175013e013c00480871b8a111c03c80731116009c04087b121d2027c0398cef165317b43e2488b8bda111c0438c391886222c590c7b1163343a43e2488b9886222c4bfc13b18a101e62f68447013e013c043838106ee096c03c8027189a30e462488a1116e45743fa8c6118b6212c32086b308462c342818c6880f301ec04f8079088e013c04380810f621a744bf8b1918ed25fe223809f009e021c04087b10d3a0ddc1c0825b00f601e44bf8d0f1633433c8c2497f8bda021c22390f9094a150c1bb923f12fe347c32086b321752c562e484069613111422d8d9490b731d48ed8d04897f2e3469f8c791a8e352c2f48191895243e20bac4bf013e01dc0ba837700e20e0412d804f0012021c4cb89830322348c67a8d0f1892216c68b498388ba4eda0c8c09f009e06446a58db91a0a31846c0885b88a64ad20c8d2bd2222027c0278aab0fea0c7c040898304762c64584819108a6216a584cd4708a634ea555c5f522ca06c411d8c78937b348c69391fb1a2d06be22e81ae932f190430386b30d31260e643845318fd048e6428cdd18b6347c4458027012208c4091488b81024a144c14175813e01c4043888b1a8e265c0ba8b2e932f313404f807118f201dc687804f010e265c8dc81751a95265e2198453035e34ea445c09f06ee01c41c0807704b6021c0ba8861a6ee28622c9c8610ef906be24a909682eb0ddc04f8071070201dc12d86410c0e1a6435984be81bb347c1188c84810f037404389970b26177c056809f001205d40d182cb166201cc0d781eb213632d20d7c087132e2cc42c980ad013e01cc0d745938b26351c0f28cf68b2707ac0ee8d02835f021c6668d4703ca33dc2ef80ad013e00249d88135194105d60ba81ed03d634da0bacb291a8d021e9c980870ba606bc056809f0012068c2a18377162a1d5459a879506921cda043c175010e06bc0568c35013e01cc03a806d0b262c5403f8c07013e013c32781d1189a31e411d809123be34fa327c97f1a1d05d60438c3502ea180c60c4175835e02b404f800920f2174c0d18019010e30d40c2837d0a9205d458a82cd0db2170c3278633069630641c0837700de09840df41758ba606bc056809f0012068c00c8087186a06141c0837706fa152418d81750b2601bc0df82610c82170c37886d88b27164c5908d0e8b2707440ea8d3682eb0ddc2a185d306de052c29d86330d7a166c0ba40ad808a02b20d7c087186a342c0ee8d5481bb06bc4cb80dd1556164c445867701ba088c84680090d7e0e041bb905d1dc1164e06e86bf0ba6021c2ff8efd0c662edc3a8908d0092164a445c6bf0a860ddc44586412779222e06e89970ba6349c6638dcd039607548468223173e35a45888025033e36049ae82a508a2372444586c90e861e9206ec0dd1612265c5ad8d0503c204f44de8d689613180c877824f003201cc58481be96b7174c35f86030c6642341118009033e45dc420834b16b503762e986bf0c0618cc0a6837706fa037484682230012067c420834b26ca1d4499740dd9a16180c06e80770861))))) (q (q (q (ReplayFast.packedGroup 6 0x2043d8869d21d2459461692371b31014e004809f000601e402980550c0201140218047004a021c5fe827f0282326c0408ddb0f661ec410290650d3a484c8b2848723ba32e20a0c04717fa0154012808701021ecc3d890650d3a45949558045010e16742e881b11a0a08b400780110ba60dbc29d86410d621a5c44580b98cd602e4336412f81ee03d44fe4079801241ac004809f008646ea029c6010d7a118c582400380f2000c21991ad228e000c03c8433235a11446be400380f2021c0018d47025e35f401680531a4605046ca81750bf60154040868727861ec20bac00300a6348c02a807902ea02b468141418006014c691805500f2351c0978d7d005a021c0a5814f028200240388175190e020468187b30f6208a4832869d018a49fc0e2c48724c905061fc800300f205340a781411a0606140228022828301e402980031a46021c02a812f1afa00b404087b3212241942e881750812065402180f71969014e0018079038a0fe476e8043196a050411c8d6500a62c9211cc00300f204bc6be81c507f23b740228d030ba2010c65a8077005a021c04087b320ca42442cf8408838b052c0a78d95038a340c11480450179071602b812f1afa05d40218cb50ba2015c016808701021ecc8328f7482eb04bc6be85d1005a021c0a5814f0102376c3d9820520ca497c062412f808e03c624e9124800701e40a5814f000604bc0788025005a00ac15c8175018a0d4c1148f7881e304bc001807901e2071411c831507f23b74023804304ff050c654423980f2000c07883f9010e08e476e80470086011469d8d810d4a161211cc079000604bc07881c5010e05340a7827f213a0d4c7bc8dad1a86347c2e5823884ff345c82e805504fe02021a9c5dd115509fe69d937704fd071615c8009224903c6097800300f2021c0e280f10012013c0388b931a860d9c68f40f1838a04bc00180f1062b0c5468f805506a6021c18a905d06cf32149b888a0862b0e041bb831486a70e041bb8d43062b4d8c4cb40f1838a17241ff812f00f2021c0788d431726010c0a18ca081e341749bb80f100a2020413fc7b1063e1a744438e8f137903c663b80f10473015481a41c580f2000c1fc8edd008a010c03b85c9025e021c39d81431942326c65891fb093232e432093950d6631c40288ddb040a2dea078c54d0a8614ec2a480f0825f000c03c8087025e12fc00480470086011411c83670d520c549ca85850b921cec8fd923d0c3e341465c85eb0e7e05046e68d69060e07141168837107a210c40687a704fe06541e983528e770024441888720ca424418f84090102014c2cf8c9727162c1a2cfc769270d161667e8ca90b9636042f4861b1106424486e813527190c563548047008a010c1fc8087062a33f46548c7f0b96014404087b3063e424444381950c360ac42f585e91b0a36242c28d80862b1aa40228043010e167c42190650f72220c040923d00a2014c2f58c73191e0c548a7459f8b921aa404384090b3e220c291861e8b3f172420480872122167c443831f0102014463a876918e1167e84885c90812137c043923d0c3e17ac39f859f193633040ca82a50dc632f42ed873a8b3f021c91e85eb23f642442e4840907f24a1c3b48d051a12341c2c2c6410d9a176c887436780f204bc25f8009008e0114021808719ee34ec9d98ca1224231e402880810f6641948488769081108e603c84bf008604bc0438239010201548dd423980f212fc0228043008e003c0978003013a021c18f88870b0a0d9c02a823886cf0c7c44387b320ca0fe40438d0f1a2e26f464e86a90c82181c943923d1a5617ac2ed8d2f0d9a170a11cc5cb010e1ecc848819510fe0e4418f88870f621a749588dbd1d1e2fe435181f104720d9a2c2ccfd19ee33d42e486a90bde186a25fc12f00060fe403c8087029a053c76e84bf090e12742c2888901021ecc3d890650d3a223c86f8cfd1a2e0614450802300e2167a444c14d029e013c02a8023030a33d22c2c079025e12fc00183f91dba021c44485850101222624e8487010e1ecc18f9065110e223c86f92b11a2d16160a6814f009e232c01144bfa24a01e2097c00307f201e4043814b029e0094016802b005212fc76e86a902ea177424e841b018a08141148c9b19ea13cc683874b025e43642cf822d18a905d60568cfc800701e403d80870296053c0018641111205d4012802d005626ec25986a90b0a127459045858296053c0628229166233f20bac0870296053c47a8585017e2e4c05e8969040a08a442181751ef125a62438b150571161647a80870b0a1ecc040804f12d11616354809d010e15340a585430a7615240a7906521222d6c59490df090e0314102822910fe16146804b5b896601ec598c47923592ca6043814b029e2c8684c8b09845202f247ac0870012011c0228b2111ea121c5849065162a35dc15c8cfd0d523b6a590c045008e002404e80870a9a150c29d8549040a2c24832909110fe34042c28cfc961325a43d9808092d3053c02b805500a24e7247ac14b01851da607b81948b0b17241f7808700ae17b404090f90f620c7c8748887084616143b4876b17ee05f43cd4889810e052c0a78d3f00ae17b425f80810f660c7c8329091110e222444780c52766186c3508b7a911f121c24c849d1a86437c69d4889810e0814114887f19ed) (ReplayFast.packedGroup 6 0x48e52b851914bd014e037809f010e064c091806900d634fc687827f00a5048e04f806506ee01a41c0825b10c101be0ba8b93033246b409191b300d601a40328067015205044a785fd0bfe01bc6a8893c8283053c0a580bd040a44942438199010e045c05c8140824705d48d681910246021205cc5d10171048e0ba9125029e052c05e8655033200945c9806b00d201944a7812300de045a0c8c175224a053c0a580bd0cce009431a4175801200ec04f41419aee35ec68b915d18fd04ee0318238817300e405c411799ee34ec01c817481e3018c45b40dd81ba350a03cc5fb00c61a7488d81b080df021c037854d0a8614ec2a48d271b0236b46cc9149191501be9bb838106ee097407840539a7e018c6a5806500ce31e45558ccd095210943fa40258296053c05e8661017d000e001802500de01e494d8053273503c606c8a5b17162df42548d9080f3000c0378601086610a2037cd55004a000c0438381029a0ddc0a780f1028201bc1fc8edd08c645cc12d899726ee25e4011804f00ea2e4c1bb838104b64ddc4bb897b01021ecc3d8869d00f22aac69940798a9a150c29d854918c2349c64592ad19c901be001802501e2050402986bd00f235542e980871aee2e4c04f8019002e013c04087b30f62419434e811700de346c8b28d990c8217f434a8699062a08b433581c50361045e03c8003004a03c40298d771726315c6aa8141010e027c02780810f661ec434e83ef07020ddc64082b9012236641308aab046a346c039893f022e3362078c07901e23692091c38106ee438a078c0f1027644841fc80251dba048c02a805118ed048e1bb83f9004a3b741c0825b1aaa053c0a6813b004606143db80f1000646bc30080872316048a09dc0f1000646bc1fc80251dba3554043838106ee013c038825b027602b4091413b8c024692091c13b024635ec616802d26e104ee0a5814f1a0a36040158ddb010208143d980c520ca489a091c14b029e1a9c0918205018a121c09d91650fe61fd442f831f098a0204253802d18fd04ee67a8d1700564e5c9094123961633d46ed8d1681e304ec04380251aaa01e404f812301e2013c00b80190006174c62b802701021ec434e819100de346c8b28d990c821ac42fe843a83230e041bb8c81057236645c582611d3d04ee04380251aaa01e404f812301e2013c00c80030ba60e041bb86011dba01d4038915f04b6450404087b3097e04ec4bf8c4282770df41bb83170276345c6648c7707de122404888eb0ff62a1a09dc367027633540c88c72897f027c00b8019010e480c59743679ab231ec0c8c4891b69048e02780191b223b7403a807119ba048c09d8d6081e3439c243809f002e00646aa80250006174c1c0837706ce03c43008edd00e2096c52b93770c821ac434b85c30322465a078c09f009e01e46aa8003010e315c0c9802701021ec43da869d10be03c21b3d0e700f2000c22f8da481e3013c6cc86a722ca131468d806f171501e60018079004e00a407892bd187a49145bc40f1804a01e4015802d06ce03c467e443b8d2a0c543354367804a06660a5814f16110506015802d0296053c029914119fa12644464079804a06645c983670332015c20e8d55004a021c03c80ad06de02043d890e910b605045be8b8b23b636b20a0c057010e02043d990650296053c87c81410be608140628487093a484c6c0436f80de448203cc38106ee097406c827f083a43e45be8b8b00f2347a1b3c1990006174c04386410d6217f41b3866b0cda121c24c849d040a08a41b7849d093217f4358864100ae021c34c822d087609646ed8d7b18fe1294512443b893a021c02b80811bb61ec468b869d25850dbe02b8f7919fa02043d987b120ca1a74203859d21f2129434c8c75045a09649618cf486cf0664012814b029e02fc33480bc86a7006488c43158c820dbc29d888a8333000c01281990573027c00b85d30bfa006432085c30d620df42a48e7b05721b6437886ed0346444433642b9802e174c2fe80190c82170c358937e8333015c04380810f621a743d9809f07e23554001854d0a8614ec2a482b9033201cc18a859d0b4a17cc6308c8b19ca4b04048879d01c204ec588431580ae02043d890e921f2108c18a850519c90c56254850518e50ae602b80810f6243a434e809f00de01b413f8423057245942828cc88573015c04087b121d2027c037827f084601b434e8d272572339213fc5f30bf6349a0ccc41d0c9e4ddc9614193802e00642e986410d6217f42e186310d2a06462a1837721a105d6043814b029e02fc05e8487040a08a467b85d10173101c830819280a711a49db40259aaa0024001838106ee00943018053017209840e041418f661ec484890e9084216742f981931a0902e60049121013d014e00180250c06002404f85d30c821ac405c40258282014c004809f0006174c043827f0012027c0238d171a3610ec0128d27033217cc0c88c768283014c004809f008e000c04381a700aa4a6c0a0817503324ddc15c87b10d3a45940d885fb1b310ae6012808082eb1af4004809f0ba619040ba41418012027c02380532536000c2e9807b010e050423986b125a109fe32086b102eb17f405cc175017108e62fd910082eb1904007801106de14ec44586948283069c0128009033201e46408c851d02322203cc055034e)) (q (ReplayFast.packedGroup 6 0x98412d860910811e6e1d4931a8dbb471c01d8013017915de36e879a820315dc1d381009ab3473c8e381609aa31c7c96d49cf87160f724e6c9cd139e008a6a5c8a70ef931262c783c5203a405c6244d47879e4c8a6a1c2d50bc60b6268bc1f11a2d34fe16b85df17f11f2e3ee87cb029134ee45f878a9a6f18bc3af4d2f917e1f841b34c15a02e1692109cc15042534ae2ef90569a4f0ee41ee4d2380da04a268fc62f0ec1346e1a38e5c8c9319241c34ca981ea32a268bc67f05d5344e1e583ec841b30541064d0f83c63e2265cc7d7197134267098e0503c63862683c5470a7213da682c7d30ffe0842681d03b07b534062af8d0099f733ec7a992f91c4933ee67d81d903ca3d02680c0f502a933fe032806904b533f67148f8d03963d5a67dce07039a384267bc3c905060fb267ad1cf007a00540854ce78c0618ca645c5ff19161cd2672c1e703d607447c94ce18cee0cf266ec39b205d33661e2858f22860cf266ac46f0115333672981df1c1d31d61e28c749993387471481d31ca5331e7148ee5026a3c5a660d01d18c930f61cd8565187932f609c8df2997322cc3bd42f585ea3a5a65accb1182e07a46134cb1982634e40f68d488f0b34e468881d518250b8e1718784995b1f3c17b4c6198c238724bfc57312fd32a61cd902f0fae4b7a650c11d1e4532763f088bf0b49326e2c483c50b0a049c8a14c8f9fc6323664381d703aa394a645c5ad0c651e161dd82e7046e1e12644c8b10f5a1672643cf991c3a07847a64c8585321cac18c4c8187920fb263ac1f904b618ec064867718ea35b263fc26104b6182463dc069108131e6219861c98ef0f4c0bc4c75a0320cf2639c4e51f9931c68a7882498d304741794b098ae62c22632c58f21a9318670781cd1ca5315e14c819b0faa1dc462b4c5d87660cb41ed415381de054a62dc6fd0fe5054e04e815298af0a643ea83cd0ee625da62ac6050e7930c69a1838b0ffa30c2628c58b25c5313655588c09893169470a816897ef062c5fb4c39877230e2621c33d210635b261ec77d209e0bda400c77303fa0e1a0cdc3a503361c0416b423da03a200411e881e9873229c45982e915552e4e05d8b92986320b41ee4c2d83361c0416d4c298b12408a612d01f02d13066454877c842b15941cd8c1902a9040608082149833413c43c4c158ffe1f4a3d2c6c90e821e9207dc0fb0202008a607c58d21a9302e81d83dc980f0edc1a28b9106cd16ae2d485aa97fb1034588438186f60db41c08b7a97f70dec1b682d68f4b1e949384bf985ae0b6402481a097ef0a6c011429d874a40c4822829d0b850bae86983c1264d08f611e82eb02c910960348424972715dc0b04731815a0b72397c7310e5d2e365888009008210c423c4b8b83fe09925bec04708f52dee8228ea9070d2de6022907896b718bc3624b31853a0e1a597c12702c92ca65c890d4964b407c1eb4b21808e106a588c47b08e201ac21841bd80d206f215ec2bd070d2c260828160960f1a4c2e1472f8e5e170a555c7af07b526f643c80ef0db613ea4ddc3b702d50d7e3f1835e932f049c2c4816892ff0e9408280bb02c125ee082840b09f525e61a0835a92ef170c4b481b9063125a6393872d0b85253e344868d0b8524fe2f78f7e847310e411c4845888a211215ac391056924f60e98f709093112c42446318e0618c247ac3c3261912fe2b984be81bb171c06e40b98b9e02e246bc603274922de25b935082cf16240b348ad8b1e4b9a455c393115922862eb91d4912301847b4488f83ca3b6a446c0391ecd222e01b8f748ed7016c93f463f8ed618fa0fbc18103ed22261cb873a8b4b163c2d24585877e161217bc39b05ed218601c921290b7018c961480f8aba4c42188c451230d0b16301831081cf0b1407341918bc20642405c3f91db91fee0268f448fe715e49a247b788da49ea3cec04d22711da698790bf07bd13062aa84c10b291cee2b1935a8d33158c1ed903b26b51a1e2c084bd1121193e08181608c630a6408292248b4b0f143c3459f873615943e788a902aa4bac43c459d8aba03d41cd81548b0b161c96e454d8e4e1cb432c45498b220f3c3c944c58ad2133c2cd42e98b1e407480b816905d21e1a25fc10508771c0c27c442580ca097a1bec34506b50d9e2c4811f02d10d7e23e855b0a610c561c792e085ef15940ab42f58a063a6a15cc3d10d1e1e4213fc729235108e62f6802d0b9208e489d85230a36498c2044239805a220c440906521d210240e2c5132565066617b835f05e9039e07392a483270154747419180963a8a0bac46d24a9050603390768247190408bc6070d2903762f587410c3902e6158819480df128c88b4053892a19aa012c5c9089e40d2001c003186a05d4043814d029e01bc0128187119a008a012c06f013e4484037809f02ea06640298433224a127408b814f070205341bb825b004a202c46988d7004500960438053086605d4037809f172606648928487093a053c0a580bd040a045c012814d028202e41fc84671afa35ec01186a9121501be043806900ca019c1bb838104b62864514811f03223332029c38106ee01bc04f806b00d20194033825b00a6048c0c98d471a7e333406e85051561064e037809f06ee01a41c0806504b6048c029806b00ce203c06e9281032333241188c7281bb253c4a1845501b9) (q (ReplayFast.packedGroup 6 0x321211cc057047125ee381897a9677017459d4b2f877a2cba628c3c318a118c61d38630817300d405c48d78baa235a3f7c0630fdd39fe0368e7ea1970efc89441c38e86070a751c0632195164e2ab859297ef0e9c07d8bf705b9340e1c68d0281d31c0c75193550f8203a427d5269872e055a932c1e903ce076c705431b86d20c6a60cc38f1831498e305873c9a07340c0ab525f8f9e167292cc5e108354956827887ca49f0edc1b3523f80e644c2918d1ab05a9489e00980090179489630785c2964312745905215943e0d14517521383ca072c7d0521186e60da416b520380aa416265ac01b001a030215eccfb057a352460981d91a2132c665a8cb0a403155c2ac8a1296130e9c584429b89b60a6a7c4c5590aaa281234cc3970d3132d665a81e703d6359a672cce51f1147ce1c681569a4f0e3c69348698bbe19ca391c8690e453e1e71181d51f0d47ae2ea85d905ad47a62eb8418a3bf407c4e74ce599ca477c0e981e91c25477e6728e19039e38ba2ddc5ad0b75475632b865d0835473614c83cf062d0a6e14d9288a39716a49d351c9876e0f72169d09705a51e5e908879706ad0b4e27b82d309e946ee9ac86729dab149476a51b994422a641378a56a0431f3c4444797879e1e5a20ac5dd08292c862ee8b209a1301ac84f42c7876e408215ec2c70579323e3b7829924ed32366478c8d237207340f28d08a37338240ec8f429f1346e47c18f8903da38428dcd1b91c4a075c70f51b983b207547d851a994b209ac51f4b1ba3522c6a8d2d01d21a940ae815835a963729548d291b9163540f618a838f20791f662ca87d902d546e61348a1ea36b0d041968a1ca35346a451a8275143146be70f81431dc546b61998a82a35309ac1378a16a34b09a451d4edb9eee46244cb416587820592377c6ef1db5468e444903b139d34160528d051111466e1e083668d5b1ab445e5199a6321fca7b3c18f04ee3d5a3e5c5710e0a1e0211bc29701e63d9c11b81cb0f953d9e14b839301e631947b382b2846f0f1408e823691eb23d4825933285e3158c45542379b1231920b2d01d1032207c0b2823705e14656825877ca3273b844365149877a4522821c5e30e1d3b06760874f1d79035688c80d50b8536f600d800d1b7920be1d9882e9d7301948214eaf8016002406b40d586a6007c06a4ea19d5e3a840e68eb8a3231e7c151518b8daa0a8a8c3c2971ed30ef47b451818bb61c525c9c3ab172541be08e906ea2ff07647c6464f8ae60eac05a864ea0af07347254d77877e35da1b0c3cd06c10ab619d8f62854f0e4410482ad054e415a8bdd1cf007a005408747cb877e163c08e87cb02d145de1d190cf878e433a8b9c3a3217d457e11d8f8ca2bb01241155151871e1df2878c60b21e145263ee9147903a31a28a1c1f107221e82634c297064e31a28a0c3950ef534be1e28d2f25e53aae0058eaaa27702d40b042a98ffa1e84154820ea273047c791512d875a4602893c3ad070d20be192882ea24b08ac320911b8bbe19aa88cc01d002e0352888d18911550bce19382f2a217010c08451059ee220b2121c2830792090a6e2c3c51b8944061e6863a9b230ee46c850f98ebe48543b050f79c9a3bb409a8f34a1df006c00680bea1c7006c05f4c43a03a405c62142b78dce157407b82b6a1370e2484d4d778b0e35da86ec395266543467bb904f101d0abe1cd82ae95570cdc68188aa855f22e446082af1555433e1a683eca17f15c49d6505d8242417285dc7cf115540be817882aa1370ee419c83daa133407480b8d6d067a032433b8264a1071b3439a507d87461e0220fc5750f021944331841e8e7718042e14257852e095c39d506f877a206480e82f102ca069c064825a855f0e6c157506b840e207a437c86f1ef541761df8721224e161282bc82711661de2185c30b04b540fe2ec81a2a06b0a8437784d8a0631d6c2ea875ea05f40746b6502383ca3ec21b0d01d202e31241bd8c42848707e47b888b90fb6310a11fc24306c208fa80dc5d50c6616d43874f7f9b42151486b486f8fae22cc81f482f905e21ba37fc6ff0dde2c1a7bdc565115520be41783d69eef0e4c2af80f902a93dd61d983da9ee30e6c2b28c1898870f146214f55807a04224cbc3bd132d21e60268f54855f1f3c454902f055e21e27b4c1270b120bcc97e816899030a1c6404f67902a1f727a2c18f1ec53b8645887ad11553b76006801501053b6e37f85c2997315941cd8cb905ed3aa629f849e9d470ff41fb84f4982b30544154e9f87724bda74dc38b041d2c1e3488b069d2f047478b4e8fa24201c403284749cbb00240854e15a0323192703c01300120302174c3bf05d21f326edc58f078a05a26b6c3c51ad9218621988609b9b405c9834dc98b6a18ca6e2c3db203e31925c5c5b70c0a2e2c0114dc1849e44fa6dec0c102c136e62ec85d505b536d62338fd69b5b12947dd4da58cee032412f4da1881641ba6ccc5db0cd93656039825e9b2331343c446ad91261ab26c4d2fd05e1361619e83c50b1e406a1b7c26106de09726c0c2d51a8606826bec065224135ee2ef866c9aef1c843c5497785321c0437889769ad31dcc882456f8ade102c27a4d658b6619b2670d01719c21d9c1de901d202e35b417680c9103e07bc1304d6187920e741f642ed877e163c2d282ed02d12cc63b88b309abb) (ReplayFast.packedGroup 6 0x14c61150cd8e96436a821cb790bca0fdc3b9854b070a150429c81850c32171c8218d4f1b3e116435490f10c3e1d146ea4c738e96361a30cc61908b2186c3548c728c331dcc2a583850a8214e46a28d931b6243c43038db31b5e1d043528618a087171c6d881af1b3d22362e487710eda0b342f187152086137c39f840920be223284fc61b23ea0b42849c31f110e187c39f8736a02317bc3b8876d0ede1ec418f90e9110e02ac06d86a10c3e186c39f871f0b8e37547f4c2cd20853d965bc86071b76081402a8d49161606bc3538daa9ea31dc43b787328f3f1e7c95d4f4b8e363772779c58f265139fe8b780aa8e771dcc3b883f90e7537ce3608df29af31dcc2a583850a8214e46c58d7907f243c263ec027005231023f7c06d0fdd1aee0a28c048363111c02a876f11021a740d8822d0d7635ac0788e7f18f937ce3b9876d044635ea6dac13d19a536766ce8c1b088a35e26cec43708a2307a49fc05b127d345e3a2874f1ae1202613e8809101a1a74442885b0c32171c6964c879a42018c6c94c738d4635043038d4c96f31dcc3b8818507ee17942e149838c3e42e435489831b5d045e3b9876f16f234546ad85ef23f648f46b586a1022d2de61fc87730a961dc41c285410a7206142ef90f10b86179c3038b791b06362c3a390b896f317248fd861d0e8e373a450c5c90b8e361a44ec069213d22661a78c80911b17bc30e4165876e0e2414b83d702ca20aa421c58f0786434c34287e11a750c2e1bd830a907f0edc2c190cc907b034468b47d98b06155c3ec47bf8bfe18d23dcc3a90ad64c6a3d3c32f1ee90b0e1e58792844308841618e488f1b1a9c585476b828e05146f946c7990e07540e48e0e858711447f94253827e380a110c437088a38fa0bac1c91f1901be219808a800b1d54002806f044238d40ba8fd7087a250c7ee4221886611147eb842f04410706170869d230901be3aa800500de38d4099c46d011501be3aa8221000a1d540378fd708be10ba037c75520f63e6400287550bfe01bc3d8869d21d217ec3aa81331f6a07443b5918510b6424c75e4133a22e00143aa85ff11423f7491b84a31d7a3f9c35c825301b61cac099406f80ae01bc42681c11fba494474582c311423ed2161c0270585070691b8ebd00da050c8988eea80df17ec02b87f703823af444e8fb50d8e3a2c2d1806f1ec5168e01585a28d8f4a140e586c6838301b43fb81c103a2072c7da86c7973e3d8a0e0c143230a3bac030c2e120ed00163aa80611f6a3f343a88fe9000a38d418888430f7200b480881c105a30154161c1d1010101863aa80051c6a0184110c13d1e4501be1108b7880c31d540308fdd1f9a1d447f480051c6a0c4441c90e92022174c03790c308e501be2ff842f1fae18d483d86b91f3201bc7f340618ba617fc36186350eaa3f343a88fe9000a38d4188883921d2404463985d30e7e118c7eb8061015607067cc813d20f63c8a030ce3500ae1b0c188883f113220e4874869d0b9a35cc6ba85ff0a0a3c8c83d8f990bf601847b181310092068c0d082a505a20b0c10b86eb070e1b1c189873d07a21e347f3813323b63af2098ce3502863baa030c1cb111a4a2c0d84005a0221d443aa8c731f9a3fa42e985ff000a3ed40308fdd00f311bc7a840618b9a018477f8fd70a0a3c8c83d8f9900f2211c8329163111600e47758c031ec501e677f8fd7246e42b475e40618b9a3bfc7eb8061080620e487480ab1f3241ec0348f23239e04e47754061890e12240988e8a800b40443aa87511fd23f342e68c730bfe49e47ee8db51d1612242018839107a43a442f800500f201847eb806b23a5018601984891b3a3f9c0558f9920f601a40e08e691e4608b475e8061094a3bca055c5fb222901e677f8fd70a0a3c8c83d80671f32071c76f8f62800b1d543a88fe91f9a17346da8e8b18e6404493c8fdd0912100c42187a7107a1efc41c869d006635cc6ba85ff22063d8c9628f65040a3e640558079000a45947f34db58eaa49e47ee90110ea23f346398fe9015a3d8c01c916310861e9c2e692891b6a4a1c0ca4db59fd202b47b1803922c620e42ff818f1e963e6403c8fe71d023bfc7eb40798c821ac458280791b694a264469287838e3d2c7cc52798ba617fc23786bd0c6940463aa8fcd0bfe10cc93c41978072065a605cc0b20214a061dc85872676349a639cc731fd149b601e926c989b31349895279886e114471a92291fad48462b384f4a403072470b45378a8a14dc27a51f98ace13d48c4c53d0b3543061ce921107d9397600a8e5ca05f15b40b04f89a6b219ac3b991f893f333748c481688f2322ac8c483668d0f40bc1ad455384f2273a296c38f04f24c144e745158ab24a1c5008515142a0ee49008f890cba19a450789f904f21a1c50345158ab214b42958f892402154c5049279140e14543c88a110ab24a4a3c8c6fb0cd242fc33189f906d60da432e90c10f224a245074515a4023e2432e8559250e28041db9201141e4a041d689f904f2273c415901d141614544cb8a110e5627fa940d2010aa21e042ac85531412480437d9280a52714545055289918a232433b8b0713f607c413680d1078212ba943c5590aa62824900917325031494508527f87a21e4293dc601085149e62ac92011f12197450784bd140d49de1e292f2a2530e4c0aa4c858696)))) (q (q (ReplayFast.packedGroup 6 0x3a46e385ed0b923112074c01f222a2c642ef8239080a1e9469a80e903b21a0a074cd35080a355c0e98c270e7e101403781d3039e359c04684971b7e03a465b85771b851e963b88e69277e271c2528c948473374c00f9115047216863b9876d223508e600f91151b1e10745a784a3080a01bc3b987710a721db42a381850d4202b42ef8673163208142d087a5262e26fc4e384750912313c0f48c53092e023427e823918ce13ac4eb47a59b1e128c056801f222a2c643b9876d0bbe19cc10285a1080a01bc2db89c10912313c0f481eb03a6314c5ff8c4b092e023401f860d0472319c0d18c6b054a1e924e0cd8f094602b400f91150ee61db42ef8673040a16842e48405083a01bc5e584751382101c8328b628b43168462f49c19632177c0568037006631044e08c4f092e07a46294b63894617cc03788470842013c76f4b4f8bb2128c3b9876d0cd6176403787730ee20614350843917a62f2c4e386250b852c663b9876d0bbe088c3394959807e22924aac05d094a4902202c4051b1d06be4ac8955035e2dc24acc62f0c4a25642e149c18ee61dc43b68185015a177c62f85c30c4a19aa4a6c0ad18cd101620288a1803e36da202c405087312240568c6e880b007c88a8a22847312240e2c0ad1881007e0378439080a17b400f929d0bc61cfc0e2823921b6485c4408c0521d200fc2f68b62838b007c94e8cab038a04e466b41c5803e4a746558f730286306a00fc4050bda10e400f841d00de22844a68c730c3a220487487c519ae27047b981c5183527062a3853909ea01bc66a8b4e929b151c29c84f5080a17b421c801f083a01bc11c894d13822d3c23b803f1ab62c64451874b1102485c8748b638f8a209464c4b198bda32fc41b883921d22fc24e0c4e509ce30bc6ad8cbe929b101421c82390bda01bc4a684e51ade30bc3a78f7321b633a458c8880929b10142a3853909ea10e400f841d00de2d3c23b8f7316c61414669874f0ec22d9a21cc01f1b8e10e43b8876f13821cfc3a587450bc630bc6ea81d9216e34b22f1c5e31299270621c89c1183607ac6f98d3c9383007c21c87710eda2fcc4e08ce38bc64a741668d070e29270600f8439083a11dc2f68bf30b9201bc3b885390a8e13d42ef8df3092e338c6178beb180a13940e992711382304483293bf1106487c6154ce383d6332e0a18ca297e737cc6584439803e00fc21c929d011a2fcc6658ca703d237cc6514ccb887202340a28d7497e7359c412813f19c510e600f85390a8e13d421c8bf319963dcc6714ccb827e359a5f9cd5b196e3dcc09c8ce297e31f144128ce888732fcc5f88ccb00de17b43e2884720ca151c29c84f51ab610e2665cccb03ae074c6f98d38999704fc68a4bf197e63dcc66581d317e1333e2818d3097e701a476f4bf19be6333a341c1d11a9115de6bf85cd1b0e349403185fb02fe0fc429c876d0ede151c07784eb24e213f441c869d21d23d4488b86051b761cdc17081b50d0a1a0c5f8857717e5361e3b8876f0c1a0c1c39a4d5b807e0b2c76e810e99ab3dcc23b4beb9be6304a4a8c1d91a6910e66ec8d8f0872331224bc0492475101600f8dc681d3371c3a08dd8803f125c6f9801f19aa03a42ec894d12a2140c8d3884720ca2fac20283110286356c9228caa880b335400f84971be603a42ec894d12a2140c5f591a7108e41940378d871ade101492284e7197d2fae3a481e716d910160168405090e36724a8c5470a7213d469e8beb1a9d03a62ec87730ee2061431385c30a06240a00fcdf3092e33542ec87730ee214e40c292370c4e170c1a9801f002240fc07489511a7a362c3aa923d1ab5254603d91d30ea21d546da907b12a2233491e81d11a2925466a7878512a136d60a38db4a47b079c46651d3a3a621041a581471ae1474e6a991d31a6148de6ee92258bfe3d428e9c1d1119925363b8876d253a341c38646b79b964a7465d449799aa474c35b86c3092e134a35bc5d90d6e01bc3b983830ee20de40c29225129a170c6ab860304ba45bc69a5225a44a180c69a81d11aad48962ec806f0ee61dc40c288e90b85474e2ec86b71ba545be1198b2a99ab335461b4beb89ca1d0c2818bea835f189c2e1406f886601bc0d79097244936763b9876d0d7a19aa24bcdf3222906be03781af0866125c9378d9ca22b152c29c80ad093d125e03781af1b3a45bc88a9245253a01bc0d7843316f217fc91b849723a61d6c31c5237a46e307c22b8d92a2df4454219916f0c7202b48e95237888a10f46115225835e36728e9c54b0a7219843fd86bd093d45be03781af22de21e46ce516f8a72151c21d5115a22a01bc0d78c27088a365a88ac1af00de116c2218c1e835f10cc88a8d09035d3d9688181850bca42e469287fb1a9207447b2511588b644527f4c73f0e8e1d046ad8fe91b0d06be8b78c1b2206309c22a81af18452c9e6158c1107060de412e8c1303a62c9a8b7c44f222b371c881c1850bb21cea593c233164d42e63b9877107f2489284ec7730eda35ec3358229090e2ffc0198b148f7b1aa43518d4c814f1dc43b790b6811f11645bc86071a5215041fb81850bca14e43b9854b070a43c4698804d0e8a42e444187bd027a050c6658c9f01ca01d41658109213a1e740a8815b011e08146258027014d10e621c92709fd31dc43b68fe880a71dcc3b686a10d52) (ReplayFast.packedGroup 6 0x366c13e937b026a08b46418cdb060a4ce2047c001173e061400085e52172184c0bf80dd10f208e40d7808f1a2106be0008b790c0e1ef443c817f030a179485c8613047215041fb85390ee6152c1c290f101ba0b3402984b30bce01bc02a84e101020c7c443904282ff000443c80dd059a014c3fd820516f217940378185183e30bc5cf91032172181c6098c2718221ef4615874b03a61a0c86c40dd80a600045bc85e507ee1dcc2a583850a820de429c837f030a03740bf8c1f182e440c85c90f10c0e309c608831918660b9c593417f80a600045bc817f0c1e369a0bfc0dd00a600043fd820516f205fc7b28d971a82357c68e85fd03ce01543c68d9a82ff0374029800116f2179c0378613196202b40bf8c591a82357c68e80270d5215dc02a90590466368c3028d9a82ff184c0008b790bce1fec10285e5009a0fdc03787730a960e142a083790a720dfc0c290f10c0e0c643de817f035e34e46b5801f1a2906be0d78d111a621d1c4c18885101a46d414041af80aa41646a98b0b1b9d03765cf800080a700045cf841d096600045bc88790bca0fdc3b987710a72151c0298603221e30dc23c926f01ba32c4166840281bb00043fd90970cc201bc06e87bd16a503766dd80ad163e317a029c00116f2179406e81af1826014c3538c270bfa30aa0d7c0dd0d4200045bc806f1aae1aa435381af1b7634a421c85ff015a0b446e78027108906be0008b790bce01bc3b785fd1a4a02b462f802722aa15da06ec00116f201bc06e81c1035e352405685fd189e353458f8785248a332a0d7c06f00022de406e81c1083a12cc2f387fb0ede06bc2fe86051a4a02b40bf8577045a036c3308479212d06be0d78d25045e079c68a92450286327a0d7c00116f217943fd806f0ee61dc40c281d11d0236ec05685ff05a2373c0138ea3035e425c3308b5283830e0c1bc8c131822309c2fe825d1856128c1198b970c4a2e8a06ec06f01ba07046098c111856074c74041c18c2610740008b790c2221e4037876f00ae08e411781c10102009c05682d083831ec40e0909285a3313c7408c62845f34a40568b1f18950376309800116f221e430280dd047208bc69880ad02fe2112117c00110f2184c11c8b790c0a13846ab806f045e0b42270c613015a05fa117c00116f218143fd820500de1ec43da831f0d3a43a44068887230a216c05582810c3e08b4197871f202235c20bfc0010bca01bc0138c7d092e168206ec00116f2181433b83f10bce21e415287fb040a1794037876318263044619817f03a6018c82c8c17059a125c6178c050d921d0406e85c71012220c440822f112e21ec87486e90dd602ac88b855d09c2142c250863f10c91e9644090e922f11ade2748bda804b000435b8461009a129c01246b79a121ada30bc7030ec117a61bc876f06fe209418b87368bc7075c88e45a198be312c635920318a510e66a681d11a5110162818b6a8807125c27c42bd92a2371a11cc07b07060e141bc8cb103d60af20e2cdd30946369a08bc1d90bde1aa484f401f846615da000c01f0002440c6d340018002100a012c8a5190500063d28001004a0fe408b84b3222a1dcc3b88185015a177c58c85a12172170c35085e70c0e318c6a68d2903a62122012c3f90ee61dc40c284391b05000608b84b3222a007c03781850d4600042ef8b19047242e46bc8d3d040a34647f481d304664362000c5e9022e1a8c03785c9080a185c441906523fe20dc000894d253a0712000c06f0bd2045c35185c9080a185c441906523fe12cc88a818522c6000405685df163242e46278025189510161fc8117096644543b881850e7e178c3a587451baa168420282388f4b0fe408b84b3222a1dcc1c1877106f214e42a381851afe02b42ef8b1918be42e42e18d49091234943038dbb04ba08cc59681cf173a359c28987a509ea2e6a446c06b1dbd21a64128cda908f1d2c3a78d6e8f4b1dc43b68ce28d6f00fc33b806f07060de444e92191a3a320c132823b14ad045e08b8db68d0708b41198b7f1821100e00f8da6822f007c6d3806f0ee61dc40c283f92206045c6bf80ad0bbe37cc62f90b90b8635240198d250bce181c6dd82330aee100c613457783a201548c782d0822f0fe43b98771030a045c21cc6070bbe170a08bcdf3022d101e8b1905f2199045e0c28117080e177c85c4407880e34440ec840317d5101e0e981eb1822100e2328d08822f100c08b806f0ee61db46bd8239099a2882201c01f00de0e0c1bc81851b0634f42ef90b91af2346412e8fe90466409c595805508ca306a08bc3f900de1dcc2a583850a8214e40c284031aae47ec05685df18c642e487880331a52045c6e7888d01ba372a201cd57110641940378403015a318c019883722c61ada201c88320ca172403786a508062d4c23285df0b424274243802d080d101630593168807220434e840307f21dc40c2860f262d100e1c1837904ba01bc69a823303262cac2328c3684731dcc3b68868803f007c45040e98ee617f43b78694803f007c88a823901d217643b9876d0d6219aa074cd8f0872007c88a85a10472363c00f911500de03a40568b1918be100c61d84051cd215dc68881eb12b230422bbc40503b2074c4ac8c128807172420e84a512aa2f2c423847520ca2c54201803709be3314637815b19e903a66c786a100de)) (q (ReplayFast.packedGroup 6 0x139c10a423987ee36346c78597206d08be3ab870e838300ec5be41bd88de1b0c31c41b185fe486a0a0c5a90b6619ba07fc05700561f9a078c399011f155c3be406f88da175c44f405380721022014c56b20f9007e026800110164d7a000c7710ee601bc00083f70ff617945bc801f00a603c407f8d630052137c94c8b9f1a8a023c6d581e90282183c887860d1b2636bc3308db30d4a10120a0c14121e6051c61141419a4207a46c98c87223a409c6d986051b5d023e029801f00022e7c6a280ff1ac62de403791030bfe180c6c98db31cb23482014c053003e03fc6b1800116f20de41bf80291b5617fc3018319027e051466f814719660504611402980a6007c07f8d6300524a740a28cb28053014c00f80ff1ac600045bc85e700de36c4047874d03d200a2047c01f00a601bc0008b7910f20a940788db10b8e023c6d78883112e1bac3648db30c1618346c98d211cf200a207fc0f1003e014c0008879054a2de42f287fb00de14e42a382cd092e36c427c8cb3253213a45cf8b931a8a03fc6d585c7011e36bc35286611a8a0c8c3b681b1069e0d2c5f78b17178a2efc1cd91051ee9023e30386090c0a364c643808f1b6506c65f68b670d4a074c6d786091a4103fe00f8053000221e41668db10bca125c65984e90a72151c27c926f01e22de43b785fd0c4a189c5ee8dae81e3007c029800116f221e407f8d63059a36c43a5874301e103fe3a4874f01e336cc2ff8daa80a703fc0788053253a051c35d41af8a0a33ca078c00110f2014c166929d194e03c407fc943000103c60a18c1680a7000402985e5092e14e42a384f901e1014e000805301e3125494c405380022de42f38879054a01bc26f811708d611a422e8053182e359c6b78d5f0e96171c02b808f1ae218143068d6b1a2a07644519027110234e487481b10f8a334a029c001022e1174234846b06e221e41bf82d901fe2de403781af0c0a18340298847028e30bc60f8c2b1822171c09f81d701e230243f78c00835f000408b845d08d211ac43c90a700a6345c0d78cb116da051c6198503183d06be1338001022e11ac0a38bea822f35d40458147186d014e0a38c2680532e7c6a24025811630da00fc22f0052184c012800110f21dbc029801f0c2e1cda00fc22f00022de4029860d0e5a007c02685e880a7014c012800110f200a4309822f214e345c5754053845e00a40008b790472014c5cf811680a7014c11c822f005200042f28185173e06ba029c1bd00a506be0e08d4d217206ba08bc6070c1206bc08b4239805208bc68b8025000221e430990a7096601bc2a0853916aa102c5ae859b16c212dc5b7422f804a007c00085e50a72151c0468402837b007c000817f88c2495a029c677004a00a4309801f00022de443c806f0c22014c0568b9f022e05fc6d187450a0e336c856867707060de41308c83037a08d418290a7174905fe282850319da31ac6e890ad1921014e00f84a3094e368c6418507215a336a012c029003e00043fd8b790bca0fdc3b9877121e64a645cf8053221e18343de866102fe2d7c5b58025038105fe00085e5003e43cc5bc80530c1a1fec0149299173e1dcc1fb8771221e19843de804d02fe08bc5f482391a9a07a46b5808d092e372c2748cba8473007c0bf802589460092117c1c10946368c28388688383366c2818dce82ff00a400085e525322e7c029877307ee1dc488787bd0ff6198456941179a82140c6a9405380024a645cf85e5003e43cc014861316f21fec1c1837900a61ef412e86110cc2045c0bf8d411a2235340eb84a31a722f6c04684971a9e13a465141178e32045a0bfc0010ff600a494c8b9f00a619843de85e5003e43cc0e981af1a3a34a40468497094634b435b8c9e822f1d8c3b6876f16ca2dd45b98b5f16662dac2ae858b0d0a0f0c26b8d9b0f16128441040538002179400f90f316f2181494c8b9f0052184c3fd806f00a605fc08b929d092e211c3ae822f0d5206bc3308b7080a700042f2801f21e62de43029299173e00a43098879054a1fec03787710eda014c046875f0e1905fe00085e5003e43cc94c8b9f00521fec037837906fe138c274817f011a0c641178661038108be6a08d391a22178c6a941c18eda1dbc35481af16d62d145ba8b730b0a412c3bb41af83a607a468a4117995e328c6618117193d05fe6cf8d4f1baa34b408bc6610d52140c0e98b6a80a7045c0298d4e822f171c3a5811700a7198402941179a8234446a980dd80c6023e364917922461baa029c6a916ca2fa40e98ccf1a3900a600f800116f217943fd83f70a72151c446802908da365c5cf8053011a125c6df84f9196e4a642748661011e03743028dc30a062b6a06ecd251a920e0c1bc825d1b761a9c1198ba6811f365c3b98771221e18346dd8dc30946140c5ec4053803e0004014846d173e35244468d9716f221e42f287fb07ee01bc3b987711ace014c692910f0c1a36ec6e186a709461d242818bdf17c21984853929880a7073c88e8e811b8618146dd40298116007e00085e500a6037424b817f011e007c5cf8f64803f00045bc85e700de365c6578b9f0bfa180c0148d411b36007c68e408f82fe00042f280dd092e21e4166805309662de42f387fb040a0fdc03787730ee206140478d9f195e2e7c2e380291a8207ac35481170c323474442910f101a) (q (ReplayFast.packedGroup 6 0x363c2e88437111620e487481af186e139c2a3853909ee460c90e8cf310122f3a0d7c323000234340e591a71a6a37740028d86817300440308da7004a371c05381170bae49d46ee8137198a000468687730ee2140c05c89c30b86180c69a81cb186e0104872813919e502e60128dc70bae029c09b80611b4e045c0008d0d0a72151c222843d110a30dc6db8d350082071c20c8d5709f21d5c0de40a7814e01846d3844510d230da053c0251b8e01846d381170ede2d4409d80b91a6a029c5ac8f4b16a904ee3aa85031bb902e600880251b8e04ec6e985fd16a201846d38117000234343b987710eda1dbc4a58b5716b2455c2e18dd90b8a175c6c780b90fe2461417087210e7a377209dc0251b8e01846d3876f0cee2d640d981af0276071433d8db70d862d4a0d9c677034e0e0c1bc8d5704ba45ba0d7c76f16b21a145a640b98072419484880530dce0652012c0611b4e110c05c8ddd0a0600945a840b9822e000468680b9039a079469a921d186d02e60d98dd300c2369c22181170ede02e46c38d350e6e0b8418481af1cfd02e622185ed000234342e5873f0ea618746ec88831102424487480b90f8a476c6628cf3192a03941848d22836701846d381170ee21dbc0d98d350c120d4c183873c86a700443b8877300c2369c0d98d35221e18240c384430c263774281874517a21d6437785e1179e363c2738cc5026e2d420d9c443000234342e581cd00c606cc6ee87a5276906ce03180011a1a073422185cb0c0a3d4439f81b305c22192012c0011a1a079401240618002343403083531b8e0734443435380c204dc6628117000234341b8853906fe151c30091571bb20b7415883531b1e13f427589950ba61cea1a9c011198a00046868dd905620dfc1b882dd0ee61dc429c85470bae170c27c84e9132901862178ddd06f20dfc0308d8f06a633cc28390751a6a0c841778bbb089e11446e38eff186d0d4e030842f1bba0d4c9158dc686a700046868d8f0ba200e408b87710eda17ac3a2844f080e485c86d8dd9198a220c167906500a6137c8c04061885e0d4c30786011b8e20d4030845b186e01048724061885e0d4c3078601106a01d469a8061112e30da41acddd1b8e1d1469a837906fe33cc190850705de2f0409c88350eb10d4e2178ddd000234341a98dc70b9622349da88810d3a2264679914b110d22662178353111a045c03a8897186e018485a8d3480c300046868ddd1b8e172c9da88810d3a17ac02a814324120184662489780ea479a446c3531b8e116c22a8c37128636da1a9c7730ee2175c1a99086885f182c2179229186d10be217813d19e5221e83a8d34906b20d466248858022061c3b98771088610dc6e38d8f0c06175c2e14869887a10dc6db89431b1d219630287710ede1cf2424c5a90e6504de0008d0d1092355c0458c3703ca072c6e381371a6921260008d0d03ba071c61b926d1a69211e19b8682907f1db404383868fd3000c3ea420b83be082c3f44211831e0842410c821067e0cdc5a54821966e0d1459f480d801a4532405cc512032434a2d7c3890b5d20262868ddc8fdf16443c74405871a10123c6c3c70f191f9e1a490a48f7b3acc8af8fc48f1b0d248e24785878a0d9a3bbcc61039607947d24741a1fe1d040ed81df038e3e4a3a0c7410392343a3aec3971a011d3e0ed8f788e9b0fac646474983ba071c0ef8e188e8f1d941af47439e863d3c0e88e088e833e0c0e68fb08dd32c94927457d873a15f235dcf571efa074c7a646b7a32a0cf22f1d34d2695004600885e312111aae1c793328d07493c80f936c8c7f0e742de45598ab20e3441f461f853236022cac3d32541135e1e884d6896f12dc2ca46199f023f1c0e38fa88bd30f043c845e38a2e240a2dec34f07d90fde1a483f68b6f3ba477384a51d2116be19b83da8b4309ac175c1f101a20baa2c2c4b92639135e347826086bf163426b835f249d15fe1d781608afb0d24778431f873a0c7a285c5750f350ca614b83290e3e3da21fdd03b02a90c7e14c834905b10bfe1e3831684730f3c64240118a160bfc00880871199004600882390eda0fea008c011063e23a21fcc56b050316442cd423987f20a04008891904722322140c14b0ada0a021fcc5bd0b6e1a54008857d121e15fc4df89c50cf60fe22bfc011063e15f62de85af0afa19aa285c01111d10fe61fc90070a16400218ad04b062915f626588e884430f2487a4011802208822bbc44508b611447f744e3886e110c71d43f7873a344a110c3f707f208821fec44f1c850fee1fd83fd09c5142e4e289bf094a128c6c244e38b3213862cb854e8943112421b8e4085a30b4466e40118866004200cd2551111004600c8011010910e60c081830f410b361ce889884fb224c3554239847209f4166440399124bb2166c2cd11f50bfe1fc801900220fdc268808308e50b36166890905fe3dc443942ff8806159421c4239880608e42b283f709420bfc43984391211128625088fa887310e42ca44a1880608e42b289090872165492f8872887315f42bf89dc847310e42cc823888730fdc7fa441d81de3372201c40311d110161dc83da880712cc18fc3f707f211cc00c801101050bfe3e788a9137a3372168d04f25d90b361fb83fd0ace0b3427b82158db603bc10a42cd87ee0ff490842818ede164481b427d89ca) (ReplayFast.packedGroup 6 0x16044cc40c58db6081c3f9800f003a01841b487810aea03142a8802122e604441e483c707960ec428e8257133e26c44c589d5126e27941c8829703e2056405280f90f9a30fc40f42578042003c0888257131a264449180a505fe49a212bc3910ece16f44968981134e27240f882568b7b0e443b381850b7a25d44d1892503e2056405280f90f9a4b5473045bd87221d9c0c282970b0224844be8f7701f202943e68e6120d6398a2c0c2970ece450c3ed8c648a3b01841e383cb12e225844b18967123e3ddc17fccc10f99081e36d8061078e0f2c1d885bd0052081c4b8896112da258c4b5871d25ae451c45d42078b7a018448886db00520f241e383cb06d20bfc3c08571104e1604103851d1329081e1c886e31302081c4d34827933e1b8c4f242ff93de26ac4c282ff133116f603083c9078e0f2c4a185bd07960f1c1e483991182209c370899f0b1e4b6445c88a90efa4bb42ab892302de26fa413c8c10732266c41389f2918326b4370898c904f261c0f8876507621b8414b8827118231444ef476393a226422dec9f513e226744d7898905ff0e442c7820783e2432a04fc11505fd01862de85b10b82027c3b680610e1e25546ec4061813e081c030893a840f027c2de8085138e0d3403087630eda1dbc0c2894512b625744a98947072a155c14b83bf1a1a355c103881f1a95271e04f837107d916f604f83710b7a027c1b883ed013e275c04f8061830e06140308d35038e3432030c187138e01824ebc34912ae251c2e0876f0b721cd44ae871d1bb9027e0c4818b13ae0e8c04f4619830e061430c49d18dc227424eece851bc6072c73a409f813e0e1a4ebc00313ae411235dc187030a1aea4ecc7431c3e072c7c149d787420e74462891511b2159477092ec938f003c00b8082813f003c00b801d029602f404f49c18312062c1cf8003070d26fe4f589990dc227b24aac911122a1b8446c44d5869a135247fc32506b5135600b802102560bfa042c4d5010a23640b7891511fe23142b28791078a0ef448d886511b923962b2879090a313445ad42ff830e062c17f45b79b42056c86b44d591b2135446f42f38e420bca26ac085122a0e5442388fe891b0a5c15b44858772255440743658ace166a042c9bf26921fcc1d7814b11b215ac0078021021e05bc0b08b2111ee237c1c486db0ad61db400b801d06ca035c042884713b1021600b85b908620cdc07b800f0b6e1d5c5888085094223921b2c33701ee0e2404e85bf003a12cc2cb8499090a153c26a88ed11e2156c23e858d091a4934428836525a526fe0078021021226fc4e088f6846f0cec11b49c18a2623fa4dfc56b0df613e48c489c1137d2716265859a937f15ac2d8800f0df613e44df84fb0a7a105c4e1c4d10b35270637d849509f526fe2df85b10cdf42fc1d6866e937b09ec80a4983988e39f24bbc7f3005205c21bbc3770042005c0948ca092d335d4822495987262aaa4aac8b30f5e16ba1bbc021002e04a41bb4951864e0cb44c743778042003c4a7810906ee061c0c4818b028a25441c383b1064e0cb44c783c9079625cc4cf811d0b1e319476387e105ce0f9445f8ec904661e2a4a8cc9f05ca32621bbc00f002e00840a5894f02120ddc0948951023a33440a28c9692a3008400b83770252003c0a5894f021224944c680f3194a04fc64b437786ee061c00b80210316243a4a7c00f0042062c0c282d705aa1c0c085494d82961db41d79044929720ac2959242928725b44b086e112dd246684c882a858f0b1c1ad490f82560c5a484c369062d240e1e6826485e70a5c17948fb864a461a474c6c32165233625c92e8919318048fe48a195e62bdc38e8a8e913f098432c825a913b22346ae489982c205ca250c5770942225e2718e36911b004c00480be91172e440b445458ace102c834854509ed221e80f90d287b309ac1ec47eb871e4c141ee46d1870e1b443c042c38b220b0a1fdc38d07f610123f2c3a90f0114ee2c8856b0f26044c3ca40e98056072c02a87e5241101e62c880da80df01bc2fe85d300f219042fe86950fd60f440748e7b0ba6222c443853b0ea21bb43c987070a86411229dc7810a6614ec3c9904504fd222e335866d044a089c873904504fe1e4c2998ea8910f08941d18292910b07448b24875805a113402a939890d344b433286530385044e302864102252196395854880a71744273805280e301c421548358c82181c0e148098c5e1d623e5c38f04f647223d2c739191e1cca008c01117ed1cee00887ca81f7004407d46ef80221bba20fc011083d1cbe00889768e0f004458346ff80221bfa14ec01105391c160088b7a870300441c046f58022315a361c0110e5d09fe008827e8a9b00442a6465980224efa30ec011262d1826008894e8b8b00444b445c380224d5a2d1c0110e0d14e6008865889fb004437a44eb802241ca217c011223d0d4e0088704860f004443a41138022044a0e1c0110b85008e0088022837b089c89541b38d7e44da0d7c43f245e255209dc0e5240d04de3b9876d0ba619aa08bc32d1b8902e63018c7a815701542d140a78072070a030c0011a2233e40e58c12804b0004686811700c2369c0128dc7014e04dc66280b91b1e174421b888b107243a40d78d3500c602ac8bc813b246d06be08b80611b4e00946e380a7026e33140008d0d0172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec448a838f07ba20ac80e8812854f246c04f828911be0874133891511a64284415901718a223c210ac567138503564a78084813f08742df85b90b62061c2e080d506860fac1f283e9129a245446788d30eca0e641e082150aea2464822891b1a6a0b8c11d88dd013e336210ac765119e003c0c2801d0296342c6b980bd118a31b410a82a711b125366498c9520890d0e10e8267122a237c46990a1105640741a1494b810630da48cc3e507d225a2488c9191a4d219e0438574907f020c5db481391a60d0e86988f0843b232c10e8187001e005c0c283430d7e020c64643439196253440988df107e219c4888343001e005c041894a90271db4409483f929a232c0c4818b02f20f9441f494d843a232c0078185003a0fa41d683a9075e237c14988cf017a23644628335031e39dc052865d11d90876191800f002e0fac041915b129a08744a5865f06ae0f34145421d90ce08724a5c91111be232c3b682670b7216c40c3818505260a4431983ad10ba41141ad83cd07a220ac46e8dcd123525163fd8943809213ea4a0c3a3083d24ee32086c4800f01640488006926f179424b41538a7e14f486b81531b4124b62b886fb0cae192c3c0875906d6188c26c81c285f3158423e853081db0c1417c80ec924b17f42ec91f0923f0e6413c902b0ef9211e1db8553129614b241ec38d105620b480e87cf201e04e40aa46d986961b6234bc26b0d2d17561c4884689c71114271422f8baa08ba185c373061509b6136883c910b0154442490b807a2092417c39f19ed1f9e1e387e68277010c09d41978ba2065a118c37504611d8e0008c0c8e5f000468643918592057408642a987220aa2171c23b05c508f61dd823c8deb18345c546d9879a1cba34bc3b518611a061c4882e89ab0ccc6a843d586961bd21c1cb791eb10e06000916684af0ef4634423187060e02110c2a10db102fe46785bf0b72061c13380bf04420e7c001857507aa197c34b88d32232099c12b8ec304623e9a1eac3d50d021d8c0b784d5120a1494488476382de234c46e8915023a0eec48285570b0605a43ed88d911520e543be468184ce0e7c0c4818504560f5405d80030aea1a04485876304ce06240c2839f045602ec0c3801d2356446437283e3123e34d41188c949217062c0c2801d069e48c23b1c97513162c8c4c346818316061400e8349246115d60c4818b0ede0f2c1c343d5922a099c0c48185073e08ac04e8c3d1189088605f822111bd0dde3b691268443234c13788ca817f233c0c38189002e061413380bf073e0884890822a817f237c4678189030a099c1e9857506460f5405f890b23da0eac11580bb122a1d8c45385bf0b6219ac1bb832306820cb44ae8361128d02fe2ba832307a6054405f89250d022452492c3d3066e1d3205fc65f017d15d68f782670b7e16c41e9890b23da0eac0c48185045602ec33583770aea0e3c48a490b918a25341e683d111ba246c0bc8b231215248e1e883868aeb061c9b68575105a27544fa88a90d551d8e00780170042062c0c2801d0ef2454436d85570ac20b5c4e680850ec515d62ba936c846b35b411a833c90eb174443a49218ac6340a35dc1870d7624847c681cd1f8524860e381df1f491d0e3a181c703ba384a48fc9c100c1242e43389108d3709cc34d933686ef061c0c4837692070e3460548c3830e005c0c291c719f9204e1f280872089081e2b5859a817f003c00e8813040e19a405f48bb879a0c82433c7b90109209e0c381891205204e0c4818504ce204c10383ad0455204e0c48185074608ac03047bd8aae1faa2acc4bd0ab11ab6356833c8e9b47b44c74735830e0e7c1f28d351a6641121bbc3d106ed1c8e0c381850e991b960c58185074a0b52340c3a5042917c60528e88835f12940d745bd831606148f142158316061416b821505a916062c893408aeb20ac80e90170ae915fe0e68c108aeb35b46d2833c8a3b246c469880b11e10dde347825c85ff0e9c81742b58af215fa119cc150809081e46f88cf04f2242a062c951131a0cdc4d04061846603141a7820700c20da41e383770316061416b870302de23dc28f8904846701841e5891b0b8201841e583c70b721cd410383c90762061c00b802102520ad42c782ff1282255c38e811d1e1e08c4119932a85ff061c0c282ff0e3a047478081c71e1d0bfe4b68269130d0ad60c382ff056a1c744c381a9023a3c1217fc9570e3a0ad608e8f1482eb061c0c28f5702ea3ed20acc18f1ead031606280610796246a062c0c500c20f240ac8207119e232c0c3818504d206a47a0818f11b1081e03083c711b905664af83c7079225d44b98767002e0084094811d02b205ee3ed8dda82b30f1c1e48975064e0a5c1c883b110261e8415a83e31e25044634280d12659031603083c9078e0f2c1d880c5022225bc4fa899d135e16044c44111822201841e483c707960ec43b2858302b2267c4b889b113160e540f882970f421f6c86a415980c20f240ac8973078e0f244ba8017004204a408e832707c63c8a0acc1110b06081c39f8061078e0ec40bd8017004205643c3833d0d9217c434088d90dca04a417f88c310ce145c39142ff830e0bfc7c682ef1e2d0bfe0c38233023a3c4212bc6770f7a08d41198eb082b301841e38e1511b90446103808500c20f241e383cb076225ac4f789ab130a) (ReplayFast.packedGroup 6 0xfcc1f7850f13c224c42ae859d0f9a208c2c689da8a1f1d941fa83f30b12047c28989e7125e159428d88230a62278c3e683bd10ca18da1f7c7650ada05bc2cd857b0b22279c4f489b90aba047c1db8530827704ec08f89008277163c1e28783122e1d946ed85310fc215442b28561117e166c29e853f027619b428792f307de182449489351266102c86b85b10c6b01ac8e343ef8b1e376c3ee87a9122e1d941e285310aca15842a8859b0a7a14fc336850f07de1f8445f92f302de16dc31a89b28a1f24c42db89ca87df0fd41f887210a1d04ee1f88f31122e1d942c783c50a6215442cd853f0a7a376c3f088bf0ac21594096866d07de24c449492f30816368486b89350f8204ea1f7c66d05c2376c3f088bf122e1d942c783c50a6215840b783c507de0fc47f9840b139626cc97986358baa274c31a89928cdb245c3b2858f078a14c42ae88f88c6f249c2ce89a88a630fd41f985310fc605a231ac63112f6269230ec38f26d918662b489c48c1324e4987892a8bc71d941f783f507e6158492345c5879e0f52256c58d01a20fc41f984b3095a21643f190d28b87245c8b988f88b830e7488945bf82b6457408745bd8e121cc22dcc29925520b722d8c62f099a11ea2d1c327065a2ec22cac04321c6042a2acc2790ab1162e1a79173021915d628385031e3115360a28dec8a77012481f453986e6411a28ec3b90f7909f613e88ae89fb3c642818f2081ef13f407980f7162513f658780f5176913ae2ed864300c1003e007894089d3003c4964453801e23a220fc00f1069044e007811287cb003c43443d5801e14ea008c00f00210ec6007873a81f7003c07d4353801e1bba1a1c00f083d0c1e00786f485df003c36c42eb801e1c1a173c00f0dfd0b9600783d485c7003c361427f801e09fa158c00f0a990a9e007861c853b003c304421d801e17120e1c00f0b85062600785a2830f003c29c4185801e13f20bac00f09d503760078894817f003c1a940a7801e0c1a030c00f0385008e007802280a71a14175402183ba387200ec1d11c1d003e00e800f00c2081410e88cb017e230a00bc1cf03b63812007c00f119602fc13a88de801f003c465801d0b7216c40c38189002e00842e0818508620374029835906ae04ac16782c905c235547ab8f8d0d7633f47dd86191e2e1e942fd8637233a3f242198fb70a1a029a029c0dd0b72005c21888cb003a1aec00788cb003a16e42d88187030a1d5c3aa81750c6a3d5c7c68cfd00a63eec30c8fc9086617ec23682e10a06029c7db4175801e232c00e8187002e061431791d719f90376465801d02e902262818fba80a70d4416782a50e7e0c8c465801d030e005c0c28f571f1a1aec67e80050c32173c8eb846d08ce3f242198fb71f76139406e403582720514789400f919600740c3800f002e06147728f570d7605d467e803500a61cfc3ab87550c323f2415884e90b9e1b24375889b212a0224219846d22c63eda029c8cb030e00740c28cfd02ea1aec7c68f570b7216c400b80210c6e467421984671f6e3eec02980630bf620e487487c522f23c5c8e18fc8843b00740c4818523a201820c5c8872141035686a901f201903167af8e3103963e5204fd34b0bc640142298e4c810b15843f5406f8eee31847a681d91ef90076062809f00de099c00b801d010a0e3c48d88f11a4e0ee42c5882b202e1e2433b80d7104e045c46e408580de021414388de818b01bc0428189030e1a3c1e88265002e007406b409f843a2452042c21d122a021403781870312027c06288df12360f941419099119e229c07840c5813e237c1f488671195027e2ca808580de08742df85b1010a027c141866c813f01bc1e8876f043a237c2df85b123da0b8c336408592360874482809f00de035415388cb018a062c0c28d0b0b7e16e42d885c105c60a748f680850e1e1d344db89b50dc23e020c5c06f079a061400780170042020c0948e0f027a3c0a062c905013e01bc06a8187001e005c0c5818505ca0b9c7cc86c7104a473c89986e501890b9e48285b90b62061c0078017030a020c3bb8e1d0c661d5c042834b0b7a41dc09e8f1085cb01bc06a85b90b62061c0078017030a07240e581cd05ca0f3417380830eee18cc3ab8efd010a16f472a90771c060bbc46e42e78b7216c400b8fe31c6a18cc8e786e501090b960e5809f00de0354153800f002e020c2df85b90b62061c0c28777186a18cc14e8084854f01bc10e8267030e003c00b83790e5e34d415381cb12950a9e0c3818912b624444a440d58526027e2dc85b1001e005c1f583e9013d01be2dc85b1001e005c153834307d60fa40378905013f05bc04180d50c661c8c465406f813e0d0c03783b10e6a1474172898b12ba06a44d842e591ba0b9c17291448a3b0fac6b9891880df01bc1d8809f043a099c28e88130762061c0078017030a26841f583e90aea20fc4a3481384ce087404f83b100de147446f801700420fac1f485750e6a04a46b982e519dd147648a91ed076e0e3c1ee882b105a407445487eb0a5615842ae851d11da25fc47b451d810a1de486a88c080df05e41538187030a0fac1f283e90aea150c3ca88cb176e33ac037915887630a9c8cf8187002e00840c5851d079e243a153c09f05120a9c46f42e382960eac82242a7854e1dbc04f821d04ce47b40a583ab208a)) (q (ReplayFast.packedGroup 6 0x5640c2caa1145209ec32f8ae88193282c0ac8aa1071a099c2c783c5048629140fc818514ee0abc3c486771ee20f143ed882d1ada0f6c064832504c20f34546424382b208de550821184ea28a20c2c38d0b1e0f147b88a2911721f6c41687871bb60f6c38c811506460cac87e8a8c82b3282c133818515da05645058a7714520844575817301e600a417886db148a098c15d8ae9102e19743d68889158108461d190cf046e2a320acca0b030a2bb41d183c904ce0562107d16d15cd06161e482670736061453b81ef19c22a344378aeb069a0d820f7c8a725d906161e48267073a056633c83ec81272bbc0c2820f02b22a840f78aed075e1db453b814b0422197c5748337012508462c783c514ee0e241ee882b202e1e2433b8787203a35b40648ddb022a20cc414882d0ffa090c5738687148a0ebc3b68719029629dc1088aeb06721c74546904914524c940dc81b7031e3d8c9078f56842319745608a4514ee4d2456d866d08021b045149325031e08447bc84891ed910064288fb708022ac2121c3890d0e19745608555048507be53b8aa10a3a2b9c2c783c507120f7441590170f1240746b6882d115207bc3758085158107be53b880f15b615cc5508389148a21f45608acf24b6129c57484cf1452063c7bc879d259244f49304159841e0614577815903dd0ab61e4858f03f20a0c3348c43158221c426041598eda29dc37f8a4502b228a4992818f07d60ab20acc76d0dfe291453b8a29264a056237fc3c90742052c0fc828318ea20bc0d886fe83df083c36c818515da083c57785570e1e07bc574472b81fa3682391c3c903f20a0c6218d4a8e1f155c14383a114ee320437f834d0a4b2bac43588a90a491bfe546812d1d2d17c614385570792163c0fc866118862b044388243896e2b3a107c18514ee2bbc1e28a0b0726083c550824315da17c4343c74d15d117c61e2865f148a468c14dc65d1581090e2b287ea841f45b45738a0b030a29dc577824315da15ac14d8ae905e229141078aeb04c7291453b833f14524c9413142f1879207e4141866918862b043e682f08537282c32f82870cba291456080c30be1090e1218a450e6a15941e4858f078a0a1c079886f115627e457587cd023a310c546836d219d098e0c78f6707d63d8a107c3a3072645cc3c08adb14521b6c07c8f77031e1f4c3e887ff102a098c10741ef8ed22b3a0c2caef0b1e0f14387814b074e1cac573829b15da1db43dc8aeb16462a341e682990faa35a41c38a4503de07fc0b78aa106fa0d141c5882b105a1a1c6c8888b202e1ff40648677022a1e1c38c9049037206dc0c280fb05ba063474d429b8b1e0f140b78aa11a4e0e3c08b882b105a2a3480e901711520f3414c8ddb0f0e312408a871906461c8c1908aeb036e40f456d8b09053602c437f472b8e1e2bbc395873115d91cee06a8a8c8e63316c76a41f783ee3202395c0f10a3a2a82078c707148a03c445388a9203a1b1c6328a8c859b0b3476a470f95de282c3878a45072e45b4573873115da1cac574873b15421d3680a8ace8e771ee4575887715b62c8c6808a8d0f9e1b1a395c73115da1c3c52283c505d2197439547318e1e29143988aa105d21cd6574886d114e405c9878ace85d30e7416682e919011cc62b2872f878a1faa0fbc34903ed1cae56091a315411c8e1a5834f151a0354550470f878a28a43838aa1071a0f74416870f15d226f4567470f8cbe3dc457647078506358433cc34f05d30d2457581f796462a3208dc563078a248417491f281a709ec51440938d36297c0fc858f0ece0edc102868701aa0d6c546882b0faa0f3480e901714ee0e1c6ed87891d3e0e2414a811b0cf2207c04980d30f8e07da372c3ab0dca2bb432f85c507e21fcc5748a8d14be09cc096811d065a33c479181651e2e29dc11382cf205d1b961db838f0dca2bac4328a8d023a0cb4377888a8dcb1b9453b838f076e0d1481e936d15b620b44bf88a90dff4ccc56046f583162b3a372c38f0dea2bac19c936d105a22a437246f5871e2194546832526da20ac80e90d50ddf163456746eba02e2b3c74f866115d11b9637090e086d30da4624452594ee21bc505882d2136149455086d982de2b9a363c7db117216946ed8719022a1e32361c289219d1aee207934e8ae31c0c18f42a18e56351c29e82a1227e1a2c0c442a18542375a26cc5710f020dac331865105c6114c26c82ea8d030e340938589111504ee340813a816f141c7f840b1816202dc01145378a6e127a340c517120119b659082b5009618de2ee841a827704ec483419983520662304c2830af9178e19e84a71ad9170e376829c827704ec47385191201157e214842b0b52002420b45518ace166c29e86fb23f245f427c44ad8ac625621f9c7191ed10fc61e883d487df0484340413b82760fc41f983ef07f212cc26588ef11e6163425688d507a24cfc1ea8677075e0eb425588c711a2408442a4531875e0f521f7c3ef1239143e0a8817087eb489c9a743ef91e604ec1f7890111de19a446883f511c20e2c92d865d12190fd62c783c50ece04ec3ba816f118e047c69785311226157c2e143ef827624042c783c50ece047c1f785310ac6156c463934911f10fbe28d8912827704ec26588ef027612cc48b85e30b1a23ca09dc13b122e0fbc2b3859b0b2224721f7c76507ea) (q (ReplayFast.packedGroup 6 0x114e1928a1c804300847a64401836204ec14e825c87ef0054004810e826b04d477543df837222ea19cc4cb081611ca178d04903721c12176c1b7209109fe332827e85d302d401142cd8cca0f9489682eb0e5249fa15dc72505d50ae626d872a856f19943298060855b16b491c429b911a448210fc29b0559085e10b821f070d0abe0458c8c82771dc485440078276001a156c13b0b4d0aa609d887a853704ec3d1426d89a20a02121c39f0d8508f61de811d046f03d44fc42118ad2132c140420f88e2182c58841f7881616c20c2cb310f4905de1968b2882b30a642cf40c9869203220abc78d247e1f9a078c7290fdd033e2c680ce81cf0eb41ea40df81e60aea067c67f01a2434c84088cc8127452486a408f86b20c7200cc01915ce160c00c80cf15cd006606f808f0032024c05386e51541033e047801901be194c332866915821fcc049865f15d215e40a583ad0ede1304439884f019e297c1e881f906ee1b4456782eb116e114c04e80e70569037e50580df15420e341db8019011e0eb4049820f0cbe0fc45748a5f04e60f740ab882a81bf024c04780a702e5033e0ab8870811f1bbc57680190126023c57380cf0dca05bc55040cf9416037c550817715d205645678019076e081447e816b02d2033406780a1105a1f2c51440df9416006404980df14be0a0c7b887db01e243545758a8d10de15f453b40df94160e6c11680df0fb61f3c4548cdd05ee340499980ef013a2b6c560854514522b3c06c8ab10116034403f8de881e3219407841779416024c2c08a5f159e058e86981599ee21f6a047c08f15d9032e02c80cb0141055e80e80dfa1a62b3a050c7cf1152037a047c01901261dbc8b6814b0756023c52f83d103f22b3c1c380a115420e3c08d8ae9097a164a08dc3d10d1e0a1415c863b0daa183415340a181260f4400c83ab02961dbc0fc8387052a2b3c2ab8283105e0c8c0508ae907be21c4439906f11522a343ea90cf14ee21ac57540a187a21dbc1c382b909ae028436a91352321023e047855700322b3c869901d10e212dc3308ac0811f2ba456783c1097a03443ec40198126291400c808f15420edc1c5811b15da0ebc0ab852f0b062b9c2e283f10fe62a3452f81f104d61a5c4e7809d10560ad440f823d052e058c0968a77065a0b3c79141578032046c57683af011e2a84522809302ae2b9c2e283f1151a297c13580d482371d94522808f15420e2c1db80190126055c573856d02362ba413c85530a5a20b4418855d1152224c56d877902b2297c2c8933f0cee1abc259859a82b307c434b82a9013a2c2453b411b82ae2b9c0478aa1148a024c2c0811b14bd055e950808f8126023c0538ae700320e8428f8ed5217e2b6a047c01902de2b9c2c1808f15d2291457683990b2612f4567408f80320e840498acf0b1a023c57680a70cba1fcc5738ac10aaa12dc438901d21a6297c64082b90ea63b52047c0930032023c52f8581050e2b9c05081591da902862c082cd15cd023e5228399159e006486987db115205bc0478ae680331bbc0ab8aa1076e00645058a45012623f40bb8ae904f2154c8d1882b105a2b0480e87cf02d605a40c28a5f01422b9c1f8933f07521a443498a771eee2b6c05f84d90e75028609d83b70aa620b43e782790a2a1564481926901c202840034185948a05dc574826d159d05de0ab8aa1148a024c567818514be16040bb4185876e09ac8ef90d282af00645058a450126029c57385830a2a055c5748acf07be21cc3e78185115629da0c2c8770eba2b6a0abc0a715ce19745608acf1112215c25b4019941629145768019154215941db852d15d2024c08d8a5f0b022b9c108883d139d046e13586f48033282c5228aed0aca1bbc00c919314ed006650580191582024c08d815715d221b44588c3d0f5a027466e80ef030a2b9c8648677159e41343ae84bb15b61514558418590da22c4414856507be2b3a0abca0b01262b3c0ab8a5f0b0205ca0abc39d0eca0e5c11683c103e2434c06880d90fb63acc3d083eb052a167a08dc09304ce07bc80e83f701e34354546409395de024c52f880b159d037e09d839b0aca33740ab933301c200bc3dd40d3878a1d9c80e901705da207a064c39d0532167c363409395de024c078811b01a629140648267046e29dc522816f15ce28a4992818f030a2a3409680de830b45dc76a40d38192197c57480d3055a1b6208dc0c9023629140c28ae904f22a8439886d8830b046c52280c9075e316c57581f7046d046e383818481e32bbc0498aed023629140788ae904ee28a2078ca4501e20324133823714ee05bc57385570a4a05661d08a77148a433c6408a29025a2a34191818f052e047415b8f0315b60674966894481e303240ac8ae904f22a8407886d882b30ba411b411b95da2bbc04980c9023629dc1ca815915d2090c069c0d31541090e391816f0aae2b9a0accaed15de024c08d8a77072a03241338243154205640fc83c5079a310c514882b066a0f6a121c5f10db1046e06483ab0296099c2c787071542090c57582af151a0a6c08d42af871e4b6480987a6853707e41e68c751662098e0dc82a684871c1c550838f0192052c1728159822e2a3208dc0d315d103260648aed1416056455082670486291413c8ae905360f1434c8889014a046c19187cd06c22a32121c0c915da) (ReplayFast.packedGroup 6 0x2c422a8c81f1785032e13980ca872f0f3491641ad873a06b2106c397041912ee32e8550842f000410b42a3874632020a6c14d097503ae07582a2816702cc34845bf8b7e043228ac515021d1b463b886d0882b197420a486f81de27e22f1c5e3105521ae0528a388bc7407480b85e28f2b1e5456548698c1647f23f3cf330a0a3fe21b4c5a90fcd05661b481588473370411c47c580da36520a7c14f0f890c1e7578264830b0c1c0ff81848f8f1f1c55f45838b063ef40f38e4a90cf3cd4283900890b309e413b8a1e90af381c15a482987a20bac1248b308aef3eb471081ed1f71138e08f801887fb20a42bb84e307f90b7694c82dc85df35a4177472ba0163ff42868f368e4b1cac3928ccc8e573f0c3958e288e533324394917f1f850b7602582dc90ab3efc6d68eb290a7133438b8186811302247e4483f8b5a16a439e483d8afa0b5400082171b0120d678b83eb1e4520ce33b84289063034456b481f90162f2240dc0d115a5038e06880e28ed7222452c46d7828a04fc4fc44ab8f5612aa151c6d7054504d63b581348e831d0477b8ce4900f3c5c7dd850d1f911f9e3158bfc8e47430c3af471f8e3e2a5a374c71b0e422a4a280c20f0eb112ae28084aa8d971c8c5f3469183f6494a328c7272069173678f92fb1e0d16161db86e887770a5c1dd9143103514be1e092f08a5b0a5c0d48997024e3622065c3b7214220ac416901d02d6032c0b440cd876e15942964059819a016405044af86d649f221cc5630bd11016025841687f72e3492c43c380ea04aa1b1ce87039637921aec5db06c619ca195c60500c10b8e8a78710848300240844235a222319210fc8b90fb608d20fac36b121107ce1e18240835b0d2414c91eb0c66339c2ff87e68357174c876416d8402414a070c6510cc60b8a051c82b0a5e4692022c5df0089001e2c7838d07721d9c2028d91105a19ec21c858f071a158c1dc84051a061e1c1fd882b0146038480e800702d5038e138867f097211f42b087650b1a0f0446684af10aa21641ae81f303ea213c45487f90fc6201c2c29301263e05b411f80330b9a1b2c07181ab035a087a166d15104f60cac81c427f87a20b34299933d0f261a4413f418387361b9c99a8f76830306040c1881e87ab19ec35b431587720c5497943a987520f52346c68d054d1f662b384f888531f644cb407180e210a2078c68b01e11b6639088fa86df431c1b786d882370e7c08d420d814a083444448278ac6029444488530b090b0601485db074615ac3b683c9050607e4417800306ee1b440b782c1113e0a6c36cceaf0db11eb61ac87ad06ad01c60388826897707e41e684ba905315dc44b48278c0e41d412f482388f6180423948219f9a3a2c2448fdc902f052c1d584529027364433d8abc901f03bc2b847ed8cbe1fb20acc34b02b1084e1cd81f104251ffe07d81608ffb0c6414f812a8fdb0ea437e834b053234fa3ecc7e1117e35da3e9c3491dad046e08d84528b7b0a6408285bd16111f1e504888914851f160ff87ac8f831a6408745178a2e0062274c4e90cae192c10e4385871e30e497642e585ca0e143f447bd8cf633620bbc3b702ed1eee1c58389146d1eb61e691128f4b06e41aa47178d1a1e92349c82106761c5a25bc11d077a1dda200c1f9096e000c349800108011ea614a905484272224052821283330cc40cc47a78e320d3469b4135826a38d23d2c6250d891e8e507888914911e86503888914811e7694889fa8f2b28540528a4e8d030ef434045bd875216f217cc76505f117060e58874877f0f1c2e043258716496a179c3bf05e5059619281648f0f0edc44542f382420bca203c44f080d1dde07989f88ed309ec4bc474d81c2001a39dd09712851306137897887b30e2c1ec41a581f60ad2022c1a50092011415a403b8076130239aca6901a22b62398ca6501a22b52223cffb1c9a111c802472b83ca3d5a394c1eb03a23e92392c1eb03ba3df2391c67f17e904d609a8f228e272f8c5d4868517e91a3e3478fbe8e1f181c3434707916a18148b446ff88f211cc2eb90ec8b0707a40f68e228907160c7c381e709051bd63b086ef88e21b9423c46eb9ef21bac71681cb1f211bae0f092008dcb010492c41318ed604c236cc28303f20e7c977454da35e051c2a646c38b523a4a357c13f1bed1a660a687ec8c87153c321866a8d0f1b1449d869e8907073c70b402383fa008c24186868d2f388c70b81d31c951a4e2ef822a8d1f3e8c0e88e4c8d0f008c174809a8cf311c402084788ca71b1431182a68c5309bc53445f18e0218a43b043b387660ed452945d18bfe420a2d8c60b0bfe11e22aad1070aaa2b822d3ca03155e3ddc53745a3a316114a097c12f141203cc53a459f88f211cc2eb841a88a71dbc0fc8922866b0cd42298a1a866b0cd41958a6a8b0738b47c881d11f5d0cfe1a291ac8667160c199833f1771164e58687948b070ccc1a28337175d0cfe19f8bac8ab316bc53545578756052c1c3880103f21a7a2aacaff0dce29f2199c3330b45154e14c83208903199c32a806082eb12040ba4525a07e21e423b451f900219aa28ece4d02863bb228ad0a3007a11da26dc6270c5a018226ccf23027a38d226bc5d101d1130601e82b4815f043c01180af05690ba605782e8897b199438944bb853e0dda25bc1f9050a08aa246c3270919)))) (q (q (ReplayFast.packedGroup 6 0x2a8a07ac23901e908262898ade81eb082457e83c50b1e0d3c44984e301ea05bc50740f591261ee457d89f901de03d456f870305b613ec3ad876104ee179423687be847304541048afd078a163c44987b915f60064096851315be05bc2b8886f141d082644982c305be05920d3c1a515fa376c80e882b112608240d38af88413069457e8ddb203a20ac2c7837d068a099c3c3861d07162bec524876d0fd2298c2608a2c834f1ee457d861d068228b20d2c89310ca2be40b5c51b003105964498591218a19dc1e5816514c60f040ac8a9105320d242be83170032099c0d383670fbe200c40d823e82b3224c1618719023a05643ee881d033228b20b2c89302de283c0538afb07961644862839d15a616340b2857d0c7e2a4457c83bd023a056411e89f90fb62b7c07787cf05ee02742938ab50a8a2b1416687a282cb224c51682c30e320f2c2c890c5073a1dbc1f5824f0492473454883bd023a05641988cd10fba1ea41c34159a1aa1634569410f8f724d240874141876e30a2080c34b053220ac0ac882c81a70f143c840a3823a23fc0518164800322541f5800110e2021c0698347052e0cc43f5889707920e7414c82ef05ad034e43880d3110e0a0c43e83eb00023d12069c283050e00041f5839d0282034c080414186fe1db43b98d9905ad040608087bb07d600041ce82d5052a3b5c44b82db10e2021c40281410fd60ef42c690d50fba207426a801882831c04414801907e649fa080c00107d60b6c36d839d1dae225c141887d10e20a1c44981010dfa1c7c1cc87791982229a080c7830fd6145c30a8feb0ba23f8a069c1010fd621c4043828310fa0a1c1f5800104ce034c28586fd10ee316c44680c302822fec72e8cf510f6029468283bf10820d8a069c3eb01de000438f816b020a056c445855d050621f41cc8f631d161df410488a7115240740d287bb01a61b1c44b41a5847200644cb8896820303bc0808523111604140b5410190ee148c445400185064c941dd87bb10e2021c1438283259e00242ef80010792069438f8671055a0b446958329020208c4126887b213207ba0d2c3bb0f7621c4141887d050e224c9678009001602b40c68267034a21ec682888d0a161fac30a86ad0cf620121ddc871010e300c2ef80ad073a20a499e853311310ca61e482ad05a208c413283bf10810b462d48d64852f221c19d887084ef09dc0a381451bd509de6fc81431d95063e7cf8f110a1a3eaa0b0c37f00020b5208dc897110e046c38f82770fd645cc44581498a26006208dc149052e0e8444b8887091a222c2b98327023a04b4438811b10fa05840c78f02823721c400c814b023614b444a4297912e221c19382970f76417400c42b38a564bd20a4c8870292201213bc329003105264498897064e04741ca8297025a0b443e48811114e4374438888d04ee03bc1598149106909de5c9883504ee21f2168c58d234905ae38f82d110f500be1cd92ed05a230f4453802f203a06040b4874d02d506563618b0481ff3d240e88e0a8157111401581cb0156173c42280ff0f661ec4848869d032a216c1dd9184883311b40208418913f00f445242378b12047c11b45178a2e22820d7c517035d226e28b8b3a912f145c54748958a2e2982261c5170985224e28b8af0911b145c56144c98a2e1322263c517098d14a628b85289117145c56e48878a2e29e243ec517148d21ee28b8a0c90e3145c51548058a2e2b423f5c51715e51eee28b8af68f3b145c55945cd8e321b8a1ebc3d70b9a073478e85051fa11e3e1cd839513f917367c785051e0d0f5e77c8f5a8767196c0018262859b07e4892428d84620982106c7e10b1e34ea0dfc5d3244506a63b8877300c1067e8da83311505038e43286270c5a0aec0df82110c5e067c0d4816f01c6286452c8a6714c6294c52a856104f60ef43f541a9833e2194313862d057606fc108862f0576219416680e3841a038c51680cf1449038e432820d01c606a4146829104de3e32071c8db152a2a440718a88859b0aec4328a1914b2299c53189fb14a615841cd83bd07660b3452a43b3a4464322137c27104de2a8a146c86521920b0c33b87550b9a0062106ca23150e2b1455e81a904e219fc068823f100a1f845978018833f2194313862d057606fc108862f0f720f9405383f90f1e0a34061819f08de2c6c43887bb066a0ecc1eb882b105a40743e7820d13ba1e84869879d14b11e863d08abc841b286c4fb8a23142e083450c45cd85be048419885cc8f1f16441f287f323321d443c742bb85761b8a1f2c56b07c91b8e1e892ae85770aec99f46e18bb218ca02cc05902d11b7e36f8b690dc22cf236fc6df0dc62d02217c3ab085e0ba4115472787fa32345a442218e4e088238fc51715e91ba6374871e822329040888a3890eb145c56e8a9f15c6029c57248739d3e2b321b7d01d0f090ae633d8acc84c707e41e6813b053a07e41e6813b04c60daa0c5c2730315032e06680ca84f309e452141f783f20a0c1b74175899a21ca058c62f099a07dc20582b908e201ac05890d702ea3dfa0b0d13d2592058238fc71f160121ce317840b041e34da418c83114cd21c654e8a3b14022a6c4138aa2903f189c3af463b80ce04aa106c1f1111208343e6818f203a434c512436b850a18ea0a4c1dd02910c6e1b5831a8a5b0f0429646918822) (ReplayFast.packedGroup 6 0x39e0898aba80b3044c55d83d118ee0164298876f076e28f455c838f01c216bc1ee8c5d14de099c3f48a8481c30edc10d405987a231dc2c88a03071a016407383a90f262e145c083b70b1a05dc2568a8501c22e0a02ccc770b0201644168ab9067603d202cca03157231dc2c088e301ea2ab402c901d10560cee3e58a2080b316341db80591375044e63b878302260cc62ea801885ef059455b42b5966a1f52157d01724ee0062150c7850031086e415901d06ce0062101c7910031070e9a4817082272aec00c811306822882089c3c506ce1f8445f92f3203a20ac30e8ab914de1ee455b40f78a6a462204bcde70a0e3782022c775012e14b40898045038603dc1f5885081ef1dd404b852d008a070c01480f70cbe19743ab91730f721054045812d021a080c09783d51be2113c6f7420381860434209848c838705c407bc0450eea025c29687b902de0d42022c775012e14b432f87b9008a133c268821b01ee070c33686c10d7a03c40b7875f0c1a182c3a0801901160ff410140f7808a086c3ba80970a5a1344267865f0f72105435e808b0ebe4b941fe80f684371bec35e8760833f067c50f4203950a2d245ac86d9167106262898a2681ef0434061812d250603dc2098e5e808b1dd404b852d0f720fe4096865d031212f425d808b008a05bc0868134808b025c3ba852d07f219740c484bd0116197c3dc8113003205c402281c30a8a188c21586c50ebe027c13387190c1a2a14157872707de2ce20c4c775012e14b42b5859b025a14f40c481350322012c68f92cb23a906263db817f01161d8437d86f483030cec1988bac812f195c325821d0cbe19743f681130eda06040a583af0fe6070c37686230a8a080c15a8cb50ebe448404b81890a7204ac10d41898302070c08986230cae192c10e876d02960ebc0c487ed0cbe080c15a875f012e18442a2816f0516214421540978372025c0d842038302195c32581c30c4608743af84e90fda195c325818103863aac32f85450fe61bb41d7814b043a044c3b680d7040606e429c91310435080e3f6865f0302192c0c481c30c4615142748eab0ad60ebc6ac804502de052c150876d04062c6c14581b119f628cc50b8a2500a628620c0c6570c96060410e93ab0ebd0606325865f0cba2e840c0418982f20d3432b864b043a45dc35f875e82271dd4089852d0d6a45dc0bc416987f62c42089c6b50cba195c35886b30ad6197c3dc86770d42062425d923508da0b544bb86ed02d21dfc32c81130ebe12640b7858b01ee4c9417b449985aa1ee40b88045163633ec5958b4d163a16845a4446d8116062632e89770df61bb4236818885ef104c061808b1bbe399c730888f1cc9062e7648ecf1da23b3444d8e8c830345dc0b841698df2170a0a0c0f103862ae42c89341003221941c78a85065a0f4c8dc8584824b15b414084d3028204944328a8514ae0aec00c832d0cce2e1c8168584828315b4140814b0b221dbc3f993490dda134c24884990a9e4a3c15a412581ea2ae40c58aac814300642bc8127150902462c483b7071e1d940a083dd105620b480e81810f9e05a417b8125012202822bcc019076e00941c786a1249e175480e882b07ba099c816905b0fd229ba2bac58d179915ce041808b00d611c22aac39d0fa5107620e85708aa3196c14e86528a8b0ebc85f865d07ee215a296c1790e3e05cc2bc811b10ee1e6c44585230fd5046e08d81728a4f0a1483844d58dbe13545bb451f823a047c5de45178b5a212212dced91ea505b612d816d04bd142e0d48704838f32743c240218e522e3c00ec02119fa071c00e44d58eea1b7c5b386e7167d130624491ff24ba132225ec4d10c5e11c43af91b124c51236246814302723782246ce5f027a377a236c62f09a2181c30286ef1011111e32091cb0d3d0fce2fa920a806b00d4764813f1dc50f5609e845b02863b421dfc675021a04bc2aa8eee87770eec78c813d1c550eee09f81471bf50cfe19f85f30bea3c2409f8f8e867f0cfc2fd8f0d027e3e5219fcf2d027e3f4a124c33f04922a921ccc7810da212f2156c3ab227500860108f8c84fb09f4976402f87360ab401740078d36001a017c58f0ece158c1cd83d5005d0e2e31988230c710df62a88b9486c70d041a38bc684ef04b494182768653047c4fc42f19e3604f471642ef9ef2484c82b8e1685ab111c22b8455087a390a047c553011d0ace2ba8fd4855b163c47a424986820cb45a3423f974a19ec5d5423d844a147a119c58902ed08262c8837503f207f42c992ae834f0ee462640f581ea00640d385d51545069e00c858901ea224c1048afd05861c640498a9110ca069a104c01904122bec07a83c504662394507423382de224a10dc3cd05e1082600c82091546175407a4209803208248b981a78a362be20d2c3c705320e743b6857d010e086c147415984661c6c00c40f582b22bf407a8af902cb34bc00c415982ca1b6c07a8af914f6224c0ac8a0f02de2a8c1a284e3034a2bec384852315bd06961c7861d0f0e0acc416415982ca224c2c880f515f229ec0d28a9123de2a8c86282c302b21b3453182eb0a461c2c56f416594f6069c5518165034a04b20d3c89314f6069c57d80f515f208e61c78c070031069e2b587e481eb29ec44987b915f603d4551838f0032162408f81a702ee2a420d3c0f5034e)) (q (ReplayFast.packedGroup 6 0x14e109816905120a1c1338001003216440b78395000205bc3c287db0f9e1e84029876b13f5084e022800102d200642c88289050e084c5258a41146a10ec5274213808a000400c8287042621dc0b7851b158e2844532843914f9084e000816900321644144828704ce081c0b78212840f123400c4169800213441038168891b144c52e421383e2466c3ed87df0f9e200c3d087c70eba07cc50a4169850e000406c83eb02de122c10a828904ce05a2107c1350322027a0b4c00109a20064109862f1a3e1d7c10781690dca16c2109c48d0a26290c55f8a0904262972246c0c315fe2b245268a13146220c40528d1a89171314000447d825a2034898861e88ab1fec056906688771c6c42143959596293c50a8a6904262c0a1b9c7610ebe0cac362419b80020d3c144863f06e6066c24c82ed90a2347c320832b1a6d0b560418825114a0bb20bdc01902f612842468a9f05aa10ec50080b108890b560008019153a164455482d501e90ca626590d685e7146c552417b9536000400c8a9d0b222aa4250848d153e12b42558045154e0ca4536839502f611543c287db11520bcc36d877a85e70114553832914da00042c88aa90032123454f843b14021e143ee881d05e62a0c2a185410a6614f427a87d91a3e2024208815d043a191489a417b894212ac0228aa7065229b454d848d153e12b40008a9d08fa00642c88aa9023e122c0bd4329891a2a7c29e84bf06522802245c8a9109e14cc29e848b22820ffc36d84f489572a6c2468a9f095a000454e847d0b222aa43b380190af603d433d84b9261e22e445e84ab0ff112b62b08563154e4d2450044a1954a000400c85911a5e2aa224cc445003110ee0228aa70aca00042c88aa9078a0064194879114d90ca6000848d153e164455483c5003215ec299853d087603bc194448d89be006423dc513153d11d623e82f90a1212c2195c6cd0655037630280dc886714142818f3a84df287c1378a54810310cc040446d8866186a22dc4330985116621984c888af10cc263440988661022228c4330a51108e2198422884310cc210405988a20162227c44f00b1115625a8058889b113402c444b88960162224c45700b1111628c80588887111402c44418886016221fc44100b110f621f8058886f10f402c4435886e0162215c43500b1107622d80588833116402c433b88aa016216dc33b037d095e12b82da84b7481412d4415850a15421d9c2850765104e1db89f886d313341b443ef850a0fba202c44b09810fce02d83f2837f1ac40df43718c061b820b0c37102c110062eb841887530ea400043fd8f7200021fdc0090d750fbe1e6840087db175c2024241802a09021eac80d0e210bc622480588437086c17843b58a42016219ecef306790e868018f2f0a0e0062171c1f9073e0f241c3412992161c8c1c587608213042448582e302520e2e23b816709960642094c0e5218601d43af834d02510b8e171876082130e2c316862f1dfa1d440b7812d061e20340728109073a15f416b822317f10b8e1a6834f02de0b8a1c5c80d01ca04b40b7815702110dbe512867b14650ae615c8ae482bf057c061433b8bfa47741d682b70d9e1e0218fcac7068a2a6a18acf791c5a07747d742f785964ada16dcfdf1fb21a9c7d842d5823e1ef211fc23f0cfa1b2a14bc38b013d09de0a386ae8437051c10d409f813e11ec02c426b8a362f5212bc26b04ae3eba135c6a90d4a3f6a12bc6a31f65086e09f8dfc82f315ac00041778e2e10c20b9ca33144e28c450f8315145d01fe03f805882cf11e416a8058828301d494b412588ea128402c411387fa0162000c0190002146c3f5400182e6000408986310249044e00c8113024b144c445411382e6044c0928001074e0414381817907960d3c096813505b636a41f641258f76225c08dcc9b003100060bc8001022705ac3f54001823605cc1d090cf000208b408d834d100a036406882971d7902861d387fe80b3016408981250282059c8b980a10b4d059e0a0879d014e0bdc55d4141828204945374141822602845018f7b1571049609281410f3a15ac3cd8177156d050609280a11406044c55c859d155d049643b8ab9024a15f41a48299073a044c0508a0319ba10740778ab7063e15546a186f701921e7455d90c905d624943cc89651d8104960508a03022604940778cdd10ee2ae2092ca85077a050400c89970fc222fc0928abb25e62ada0a0c79d024a0b0c2b391710dee1b4c27c4125869e15c404582768227044c537879d024a15ac05387cd202e1f3c3cd8ab715761694363871d1509049655c8aad0f9a407400c8997150a044c3eb88b30142280c0928a6f10da182451e41258f9a40748698b9912ca059a089c11302d62ada089c1130f3a219455d801906de1f32089ca850f3a1f3440c811305861c6412b41138f9a4074632857521a9039e877910a814301640b7879c80b32a640898abb23da02843508c77024a028402c905b156e0d141ad882b203a039c8698aac81cf016452b40a181422adc1a2814101ce29bc1c485850031039e0508ab701ce2ae443b8177955e144400c414180b2295c1da80f501422adc1a2826b147a197c55c838f17662ab2073c0a104722ada050d1ed01ce03d40a08c7680b305dc63b80e70b02016407a80a1108d05de07383d118ee0f4c55c853102e1) (q (ReplayFast.packedGroup 6 0x22cc3bd86db26160b5c0c68c1d042e341452740eb87fa032c545840315290356065800100a6035407780eb0afa0ed454540ef8932035402280cb0c5e03bc1a6824306ba1d82077ca8b14d6434454a40d58002014c02280cb0122158c2b380d50932085413683c90c5e14f449d80192376090c53580d3152d0356029834f0e06066c07590c10ec21cec83c40cb8002032c07780d50122158c1de850906ca03dc2bd801921aa1e443ed87cf111204045408a73146e1c8421488430cee07dc52841018ace014c1a7870301d60b4c86040ef81aa0524065804502a22b9457183bd023a31942c789f90fb604bc3e7819b0f8d032e077917301ea03540488101073a0d3c381875b0e32024400c80cb160610a433d8ad68203158c1de8101005e080c5404101960608d453f40ef81ea052406a80910ac62b941de802f15c631941fe87db217629d2075c053069e17c417640d581aa006400080a70122158c1de80eb0f2229fa075c1010032049c2c483bd01aa00041618719014e1dbc17080910ac605443c7879106ce27e453a87db0fba03bc2b387cf115220744448a37263e1b6c50d84f9010e066407582e30a59040600c83bd046e035400c8001014e3b6c53f40d5803200043c183d30122033406a851310e90356000834f073a00641618719019503361a790c90b221c0c1b2876101c64e8a065c39b02420ef42c4899713f21f6c07788a9263e1b6c16c82950dae3da2048c0910b1a2af2048c0d514e200040488a9b01962b2c0538ac90586044450280cd069e219416f8a870a3e3c8c1de86d6819b05ac56340cb81aa29c40658ac707fa2b24066811b150d032e0658ac9019a2c8c54340cd81aa29c40488a9b0222032450240cb81aa29c40488a9b022228140008877157e2c8c543857d00a61b1c3e7875d147e0b040d28a2281230f4c06a8a7101962b241fe831f0122045c50280d514e2032c56483fd02b22b1a065c091022e28140658385150d032e0658ac70122045c502838d076e0354538810107ba099c0668f7105ca087c52c40cd822e28141c683b70122032c56380d514e204041ee8267069646a41b081ee819702441e9873f063e08e2048c117140a035453880011596032c1e783a91592024407a858114b2058c55e40919596032c06a8a71079e0ea45648117140a0334511827b01220062065cacb022e281454380cb158e0cbc34080188197045c502854501ea035453888eb00020ff45648019019a16240938a3f01961a042098a59064603bc61682ba822f00040b78ac7022e2b2c4328233150d045e06a8a7102de2b1c1fe8ac9071e045c5438299069609cc80e8c491ada0f3427e427381aa29c40b78ac707fa2b24415861d0682288a0b7c16f02ca2b2a11cc2130c3905be06a8a7100020e9c1198a870b8a08e456440d582d605bc5648ac701aa45cc0a48abe81ab2b1c0b78ac9008a03d454d838907b20354565858f1025035654d816f15920f64563800110ca2a1c00c80d5230e173452c416f958e00042988acb10ca2a1c00c8589096e2814139816f153514c62988331153514c600c858f078a000408f877702de28121ecca9b063e0cdc1fe8a7084e72814119c27315920e3c119801884e7000429883d114b2006406ac32d249e162480e882b07b228fc32f80f504e603522a2c50f0002160452c82c30e322af486987dd023a20740cc8a2286e724ec1b945358032146c525452f917e1f8492743e18cbe01141f0452d93f6299c25b8a508a5321ac4ff45219592284c0528a4c8a3316040004345865a0d14544886515a914261e4849889fb2af40688a5889e3466433844e9a3ee059a20dc5130a362b8216ec2dd08351346277928e847b176c11e4335843a0c820cfd1b5033d060619a8180891f123c02584f123d1133e3148aa884df09bc13d80f4899b074402a92a7110910e621c844300b23fca21ac4351c72110c7f6443580b210d472044c9954a299413980f4898f1fbc37185aa80a3014404044c58aba247a261d0c323ee0c62260c5a90c5a1a4225ecc25239112ee49d85f106e512c61e48b5a87430e8422184b0896b07e41e687d50f8112c6724841d1ff902260448018895b4aec13244ab8946129475d44a19e2e14147dd43c989a200020fbc3c903ed0a262f984a30d4e0a22246c3cd03f233fa131c65b04c511d63f385070a063caa17ac11f05e90c9e0ad8134830306045a18327166d115e2c0862f0e2e43e221dc0c303f2227221cce3f086a3922219ce53089e38fa1d0ce530882392205ec1ff03f202f21cac6d50e650ace023812485130a2421042af8082105c2d49228851343ec22b40e782b6039a143d0fb08b5084e157882a83e713f428282b283e33ae463f416988660e82088c16f0001014e24c8001050e05a429f85910032014c32e81c1022200045348b0315ca0f0411b816f14290706268832908161afc0e081758ae6027a088c019023e0444029801904ce07cc0f88d2f15aa0fac2898175159907ce00c828703e634bc53241f3850e014c00c83eb0a2605d452e41f183e214bc99081f2822300040b480190b2215ec1448287148228d4527811f022214bc1e086850fc222fc979878b0f4e292a029c00102d200642c8857b05120a1c1098053147e290451a8a4d149e047c29783c101a21a143ef87e10fc61eac45f84750f15) (ReplayFast.packedGroup 6 0x4afc2294113801a04441a8410f81ca32f470140e5828604f476940058002003408883ab0ada052c6388019021e0a141a88edd1ab20024027806500d606040f985a306a20394045801903e6414441f81a3023e3c6419f81f31e0e3c7c74a84a9084221343fb83f3000a0f5a087c001022200640068c71075607e42b68351011635640f8806500d60f4412f80e5033e07cc82886050c5e43e2074c4750d5203d2072c33300d9035e06b8eea815f0064012c12d0e6e0092036c019025a1cdc0f9403b812203d425c8a24804b1ba408f8f20801b00040fc83cd001a19a4012934907ca19b4036803b1d5e09942fe8607012d01b60008025001a0f9433493490cda05341e683ab03f2043c057902f044e0974842848d0bfa025a012c001001a05341e6814b03f20ddc1d5802501ca40bc174806d044e0c2a072c3cd03f20034012814d0cbe03940d584ac81cb00940068669029a0eac485865f00020394269930307860e2a072c3c302cd0096000800d079a0eac0fc856d02960094156810307310096006865f02220d6418e8e830d260eac0a581f9079a04ec17082050cca068c15b85e70c0a099400c88a5023e3c1c78e8df91dea172c074400d80020eac006814b022215b4156802506b21a4c0728453003244e4000830f0a9103960fc83cd02763bac0728825028638d2072c3cd063a04d439988a50305035e09c8f22816b287c2ea8a1a804b00041d5800d205e2e4c4328024812f11dc0894025879a07e41d982270d8641fc12e400d829607e41e683ab0276035c012800d0012040c05a8049007a012c0aa822b2302025c40684dd01ca03f63ac872d03dd0396000856d02961d542e9832106fe039407e85970332190a07ec0010b3611cc29f849f032903965c4908f269d025e025803d001244c4004800b079a07e418e872d031a00240f781bf060d00961e683ab0296009409380d7004a052c0fc83cd075604ec07e80e5012e12040df82650032229495d88c9077614140ac81471c05039606b80250ebe1d8439684f309de0d4c0ba8001029607e41e683ab027615b40aa85970caa3e2204bc3cd0e5a0c743af85fd0959017e01c91be80630f5c0f181c91e15009600081f907560f340a58203070e0bec06b84b5226a0394012813b05c204442b6822d236e0fbc02f80310a7a165c27a875702e9017e814853b0eb100c600083650032137c102856d02963e242778759032a11bc23182db09b6017c4c18169031e18f40fb85cf02fa06d407487f120ca0aa404b86c90062102471e42038002039401280d7079a04441d5856d0296151c1bf820309ea46dc1f7823d02dd080e3b9837f22f60fdc89783350b52174c0f7d089210e044a072c0250c6e035c01283cd03f203943b981ef0bba08720f7c14b075604ec3b981ef03221d620f7c4db07d9039600084ed01ae21e40128191029607e41e683ab02760b84102856d045a0e1c89a82fb0032039415385dd24463e2433582650c7a227c8fe805f130605a42cb817d0b9e11d40c781ef01d207de2fa85f90bf63ffa0f7c1ef0bea17ec72241ef836a1fc43fa82a910961b2470088911c8d03960c885a9082e2024361402581ae052c0fc83cd075604ec240872d01ca00940d2c40b0931039625a912f06fe0f7a012c001017603942a5802483371d8c2bf8c2681cb000405d856d003203943ab84ef02ea0666000856d0296124427040e5800214dc265844481af00040a581f9079a0eac09d82e102220814072800b0012040c024803d009605540cc866701ae099473d841f024a132c21c41998cea0d6436186930c42323426a8f971ec23f2c7198fe10bde135a0c6c1f90902035c0c1c60504c903960888359079a0eac0a580e5024f12d4897837f062d03960888359024e052c1d5866101ca006407e8183063a242c1e181630889060e0a581f9079a0eac09d8605090105be0fc92ee81cb0d641e681f904ca22940b780e525750096194802482df0f3418e831706fe12d443481630c720e820b1c3390001049e088814b03f20f341d5813b02aa049c3498359227200620accf230a0a3f5a0aac68d06d5049e07283cd03f24aec13280010d86488c09384c720fd049e18788170f850486381856e823b1a8c7e24017802e3d5c08e89d8802f1d0c0f38016823b07240f08e1082370e3c1dc83db1b2220b42958c1881330a1c2104095813202548344117883a0cec71141079c4a11247de41018a6a216407a40f9847e1c4a079c433083a01647fb40d5889210dc1788e368197032c0648165019b046c54940cb819603d41e2816500a615f406480910ac6080c53e40cb81d60242064c0c922e6035407a80910ac6032c06683c501d6034c1018a7e81a70d341ce8703053215f42b88107211a0b5a066c0190122035406491730002032c4328b03069a158c2c4811f0ce220bc53483c10bd227e44078a808197000406491730ace035407a80cb0122158c54a80eb152e43240668281003229ac2c485e901e644a452987d705760b9c2698a8908224bfc17c40c98196000404885630192034c5458a6b072603e40aa81830f9a2a5480e80a705422a5a069c0c90002219404885630032144c57280d314e903ae1e2802e81930004048839d069e0ff40758865219e006406480ef8a262b8a064c3c7073a03241cd82670532158c572859d0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x8c245820308f60a540648677034e2852011c3c90316067400c812f107e008c31786a10a82150c0bd812d023e014c14a822b0c0a31548b583e307ce2e3436a8181070e02f412a8e6f1cd639b449e8e56833b040c088817b026d062e0228019025e20fc38c83c90c5e47b404e818b0792040c09b857b008a03dc04e820b04ce12c433b811b033a2a5a105c38f0b09062e191837304ce4a041968a96825f18bc3af832310121b6c01183c9008a04b40c5820b076e00642c3809d071e04bc43383db0bc62a22105c3c90032082c0bd823e841718bc02283c902220a5433b81a7197210a454a41a7885227fa0c5c023008a062c00c8b03152e2aa44cb81110fb632b450a418b87a6202436d83c901ee01140b8801916062a5c8558589071e435409b87db0a7e22a40d34023879203dc02280230206044409b80190a7e15ec0bd809d071e062c54b90d50fb622a40ce871910121b6c0d3c77b0ac2157404885b715c906760498513150212fc572418b804604441e48103026e05ec0228019013a0e3c1db857b025e2a2408f8683097a202c1918267042e294a097c721025d02765818c9b1529008e011862f079205c43308295019219dc50a89ff08520062011c019004618bc1e4809c825f0cb40d3409d82e202443ca8295106614a2011c023013a18bc1e4848b06d214fc0ac90d7025a05fc020801902e2047c029822b07c618fc097917b114a062a011c12d0c5e0f240b3809f0d420064011840b081e10340b8811f00a608ac1f182950c7e03ac94b812f033a09041168ec51da2082c6634023808a024429087950a521c8411a826700a64a0401142358c5e0f240b3809f008a12c42ee85bb083d089622888630811060643488a502cd01ae31780450792027c2388b1100d616d420a91c72396122c29f8158829b20940b340eb8c5e0f2438784b081bf19841138225032205ba011c0231475032e224826d0676141c6ff40958e6e181439986d5062d021604a803b010a281c06580290db6032432f85350f421f343e8901d102a376c8a980c915aa014c2be8a2501be29ca065c0cb15ad02560888085953a0064042924f0fc222fc98a8ad4810b00ec02280190f0a40744158ad7029a187201dc085007612cc04a818115b10256042809100760f1404a8a070ac600642898791159a21dc5394095810a00ec00c8d2f15aa4d242898acc810b0b04048403b81220b04259803b01ea2b5c503808501d6025456c80c9027a2b546548203159900ee00c8091058208d4088809517ca493c80e882b0c3a0d0401d423581220b0456b808502220252042c561071e1aac1db88b3010a1ebc353861d0d6e08d456c42c1897203d2152c8310e6a4a040bd42a19e6a112c79b414d829a2892121c5fd231906b61218f30832f0a8458040b7835a0a9431c813b090e08141048019025a14fc09e85d30c42056464582970c0208a405b8d7d01522184830819682fb18e409d866920360b04205817c858319a408883be8577022c3138480856f28bc2888a26855b197432f80c2855348541a3834115490a8650880cb15fd0a5602986c4850f0de491282528503123c1f6427389120242136c33b089239420dac1b50d2905b61e6816c84a70d642a9835681573c0c7988f111c0633c40558f3c83e307c422484431ff507c672484371c9906d60da81f123b1090e794842b1e6902de05b85030a0a3c9a05bc0b71e4908fe8558136847b03f424f853f026d035606a8434847322a4875423781ea28cc50b83251449025604880f509722a72000c095000108d61a280008467115400041c183820002115c2ed0001087e9468000842f115c000410982120002094c12900010856833800084231f6400042098c32000207bc0f70001080e1b2800083ef082400040e381c600020f8c6e3000103c6078800083df0b0400041bf84da00020ddc211000106d63f7800083571714000419f87e200020ccc2810001065610a8000831f0bfc000418d90ca00020c1c2c3000101e603c800083030fe4000417da3f20002014c029000105be8178000814f029c0004169a19200020acd069000105562b38000827b1644000413b8996000209bc59b0001049e2cc80008227165c00041038ada000207ec569000103b68fe91f704bd029625185f3013101ce2fe907e804702945004005800215b40a581f90756044400280691ab2008c81782e900e60f3409d81b9053e142c1c3854724ce03b483d8d7520621a4a039c351025a0c9a011c11100460d64034913100321a4c89c4023800215b41d580691ab20014088802306a20eac0fc814b036206e48db81a9029607e41e683ab02760fbc24081370bba176c07e4023800201a42b683ab1ab2001408881f9029601cc0c083cd027606e4089830d0d320ba409e824d00020f9481880610046040c8c0875a822706a42e985dd022501ce03491310756006400281f9029647dc0f9860d10820c346af850519a501a60aa8111000a06dc0c08351037601a40398077002a00641d5814b024e04e40f9813d0e7a4afc3b8908a82ab00140348073022206dc1a88134829b0d0454e413d875607e40b781030b7d04e68db8134822747dc04b400d89b2051c1294005801a04b40888019022600141d5814b026a049c09c8c9b0f0a0f1480e882b0ab22a0a09cca810baa2aa2093c0010dc6) (ReplayFast.packedGroup 6 0x120c1b8831481371a9c7f34079827600c400884871c3e3eb47d78057008201ce0528fb2808304ec00880310dfd00d61a0834706f900c6018808b00ce00440598023003211c4205841a8063022c02080b3002203f401a84710cf2102c07a8edd244218ec0398031023a09c4103407380f204da018c47105220fac00c8b9f006100d609980b3047a174c020923301361b7414780730222056c77e826f0069026e09980bb057605c405b817c80e748cc020801100321b7414781110135019e01186250c560682020c041011602cc039813300ce06cc042c1e10429019e099804101160a0c0f0806680e7004402080731dba18ec059808b0cf2488400c8da9006101ce02083eb0646022c13382090a82150c09e801902e201cc33480050faa05ec105809c80e7010404582090a7e02cc1f5817101ee16dc00c80850525019e0ac81110db901060658041002201cc059808b2442020c452840d04be019c14e82eb003203a4079880681d3097c00c80e901e705b462a40e981d21caa065c08b002202cc039847081733e142518f8a80e702cc0998072816704ec04540738ba601cc059825f0172180c1e6828c816735f410a853f0412022a039c29d05d601ca04dc26f100d00060009024809b097c1e6825d06f607fc82083de80630f5c01881e303ae04647a34031809a00c40e485051f3501367b785051df500760b3813b07410046026820d081a03cc008809b01960074030848103be19140bf840b01660a4c0df813b010e10340d480ff09fe06c485a8391033a43dc07a825b0d521a9c0ee8e4e81ff05fc07f40b3827647dc0e9401d809a08340bf80f30022026c065813b0c1e32340cd820d002205fc065860f016619a4149801c816708340bf804d01e6004404d80cb0c1e32340838427081e46cc305840b01fa0b440b883ab02de02cc05091810eb20d62059c01b03f602cc755842f237a094406c409b8c02117c0ac847f09b61882008c0f3009a04ec008845f047900460c3860f009a008c08b820d02fe032c646835706b20a64205840d01e61974386840f0926061c30584270022006c1e1825307be0dd406c809a802332341ac801102e1083602680f302b2078629f820881e718d4079804d0276127404f40ff852603fa0e9cc8d03370fac07f4117827601ac14a80530c0e214c34340f381e6013409d8eff08be066c08b41a1830e18ca0cdc11107e9045e30080f30196174c030864d052647dc77f801c81e703cc300848081e718d4079804d0276027a083c2bd033503ce0bf80cb009a117c8fb806e8197032c02680f302fe007c5cf872881970134079813b0196109c76f809e8197013409d80cb0bbe0182079c13b0c02117c2ec8061019711fc056821480ff018432a81a0809b022c026927b01e5013693d8495009a05fc83a8b9f05de37d497280cb003101360bf9075092a177403f804d034212043058107022e37d400c80cb03a501fe83a817f19f61d2408b807f1c15077e2ee841e81ff03fc07a41d39f42074434b4117820e0cec0f58696820f045c08340ff85de33ec3a486a901fd06fe0df92651eae07840f18e24837f06fc7048f5703d63d720dfc1bf1c5e077c70f41bf83ba408a06ac47301a906f6337866a834f17bc02a8c79034747d4040419d998e3a9c2a641958b6a10c20c5c5db065504767df811d1f8500be0488a3113ee00bc51941818b5a3722097c16b025d05d6284848b0cc214fc0ac9227238e4d3a097c01915aa03c6011844481d717b40e9846d11021a7442d9185045a0b8438340df8a4e09849a9836d018205ba068cf8f1f5a074471540bda39616ec39940b1894e3ad2054c4a309523ada035c3c9027a04dc855813d032a0f240b4868b0d6201ac09b40858836008e1e4862f004604f407881bf040601ae5c6849b1621008e01180850a1e01aa042c053069a347c2ed822a80d7008c1e480f7017a080c26086510a82150c0b8806b1a3e2024108830305fa0874097815d0c9101ae1e4820302e202c401186310a86150400c8651098218bc022806b053a036406f83ab0c9e05d404281a301ba1c643a9893b03fa099c18680d1041e118405482a5016a3a8409f803081a3150c2a08313061e0e1a042c171075618bc1e48175032205bc2a1854100461d7c81480d1043206c48d0810f01b2118405482f508ea1cac39a8085094a02d40e68f9d0a0e3c22068c62f01b20f240758167104a02a440382f508ea1cac0ef8735010a034450c40df808a111a035c3c902e202c43188651098218bc02284b1025e037c00291cb00d606045c68191049a1e7c0de84af02dd037e145864f01be05d20c0c62f008a0f241e6800523962e3411882d509d20992097c3c90c5e12c4396821d171a0a9c322818105160f34132922109d1046e1e2820d0f0903be8fb843100ea0c8205ec3c9017a067450040bd804602f400c80ef0a262b92077c045003203bc245857b0032046c33b84b104ce0ac46938809105a1b6c11c411b877214bc3c440bd8c5e01141e48091031604bc13384b10cee02f45098a090236121419184bb13f902f63b38045034e0f240818137003215ec05e83b91ed645420c5c091008a062c00c412f808a02440d3812f0031069e2b0855b15c5062e5818ad90e8e2b92097c091008a1d9c39780bd95c60d7c56b40238c5e0f2400c818b033a)) (q (ReplayFast.packedGroup 6 0x103c259807b02ce47dc0248f1100aa016c738802701021ec43da869d10be064c22d84590cfe1a840918f3880b701ec02181431da501660008f290816121c200845f1c063cc402b8059014a3ce202cc209008304f41214001800201041ff84b3089a06b477f8e02800300047018059090e01041ff84b30412035441183fb027a47dc46482431e223a7479c823b094e296c2e080ed211a3c0a000c05901fa121c02083ff0966119c1048f310a7e04f424f8243000202b479c8e9d1e06128c2f9805d10c245d4210405980760164020805f00b6019425980f707fe008c8e791c71da6087c73884e7091209ac5eb405f8116016202dce9d08ce3cc4252812f0075010679b805b00be3c5c1398e7100ee1a84351822700823ce202dc08500b601da042c4b305420ffc042405b9e6e1aa478b86a31e721a8425982a1044e01042438087244e0aac94b8ea51e223cc474e85fb00b601fa043cf370d421aa478b822709660a841ff808705a22c42043c4b31e6e1a843518f390d523c5c1138041090e190433187f303163cfc2f582ab1d1e3c4474e805b00fe3cc430381b5083d01fe252809880ef01dc79b8d7d1d3a06bc31a8f3080ef12cc1508f371c060164016848721be497422c405f9e6e0bc402c84b300be39c41ff863508e1017e354840480b3380c22683ff0966027c06a882300b204dc09e803b23fa04bc1218e9d094e3ce202cc2731ce21134081815502be081411382291e2e3c0c0ee805f09ce1654769404189e2030a018ce0302863b4c701841d00823cfc305845d1e52010c738802719de33cc0068113024e00c402480591e2217bc2038f3d0d9a13ac268854e80b301048318f3e8087010c02c80608087184c04f8e031e6a010c02491f71e22127470184190322003479e874b0b8e069c01589371e050166701841d1c0607642f7813b08ba3ca401684071e7a003416780e6809333bc0f281ed03b207ac7818f231e223c5c03b83808083119422e84631e6e1d140878e0319de010402c81e503da07640f58f031e463c4478b8049070101662318f3708ca1174794805900c347dc78840599c0600b42e48745034d010679b8f290b9200b403b8f1103b2069a018c03108c63cdc22e8f290b921194701802d02760034072850919de33cc0058009008601247388f0303ca4d1c836854f1e7e17ac3a2840718f23cf444182cf09de4244086910d10fe04447568f16806300c40bf8f29089e3bfc79b403199de33cc7018059083a3ca479b8281021d007e03a91308023003c0c085ad002200c414b801f02cd00c6018800f03021c92018c011001e0a44149824b048a026c1d280871661004600781810ee200441488293044600c2012c249004900c60fc885d191a00760b883ab0f59004600781810e51003e24c8031002204ec06a81670bae007400780f5013a01fc33d80890dfe339c020806106ae3f1413791010201022600e80f50932003c044827b0171022605d80310022126409d8167013a007407a807f0cf602dc06a85d7011203141218fb2818b007401880bb013a03d403f867b04ee045466c40bb893204ec018801102ce189c00e800f09020a4a05cc17b0411022677e808880ff00c400884990276059c05c862709b602dc0078aa90682007407a816315ca035420785d70caa01fc1498a4f1ece2a041fe84c5160502e605b8031002212640b18ae50a462c0205bc1bb0931027600e80f5001e2a74070876880fb40749278018803b00c4008801d00db14240f8406784920d5c036401d80620044284806702cd003e00e849900ce1264018801102760354207801d0bae058c10481110a8601f426d8627001e027409680b7021a043a05bc34f001902761e380b70c7e0e7414c809c816f0d341e381110a4a043438a81350eb641ec187801707d202766b48801051d01f624c80110062058c03cc41b003101ce07a82b919b22b9200ec03100220072030c04106ae0d6409d80fd166a0a441e682992066150409b4041806201e4020829105260184039840d013a10b403e409d85220f3414986330bfe429404dc00502e101f664681070faa21e2039c031002204ec06a4061827600c400881b90caa018420680d4808301e409d8031002201cc020807d037206dc0018621024a0e0c0df407d879a339400b839704ba17642ff823080e700c409d80bb0906010404e8011090e01f403980b703aa02e2039c0d100ae01ca03ec1e701a201f404d40bb808201e4018801102c604ec24380bb19ce42c400a8009009e0314349826f00e73eb40398fae818b0a646dc91eb074e042a05dc041013a00c4008813b090e09bc2bb805701ea095c0f68583014a3f0204ec0790062004409d809d016e1bfc1b1869301760a4414980c5056a307c2518c2a818b308c61087d4817702ec06284830b06388c1b8874e818b128c3538e208177389c0ed81e9039e383472783711c3502de1a08347178502760188e3480f3010403c8293049204ec0188011013a38ac7e78fd301ea1a8c7e88223058a3d6c0e58f8e813b09240188e35049204ec2438057013a3f6c05b84ab0132179c2fb87391fc902de124807905260a44018824d0446031204ec057049204ec24380a51fb901f6241828900fa018c709409b9c6207ac0ee81d11fbe3d7c1b88f9480f3092409d803100f203d402082570136) (q (ReplayFast.packedGroup 6 0x1774022404f806a005401280410072001400c80330206013c024403982960e9c8e2913108fa05849514037806a142400d87170046009428c851723c20e540d48037074e1fa45fc4037804600d428c850900361c5c8f087f30066001405e401b8046009400a8009006a1464284803900360d6434980370d72093c0208095101a020c0b340418ffa023a00dc035050a009400a80330206146428483a71ab2006c020804f8256010e8988dbc80830a641d3814b025e00d4284808f049e013c845401b874e052c28b801b01f6010c2dc80c124d60aca00dc00b0036061201cc023004a00540048033029600d428c85091d72091c126879f2242023c020851700720d6415f91bd05922c2416782dd050e049201cc023006a146428491330b620e5200ac035079a0092004c031006600d402882851c0e002400a879f0c76008c019850902ce167c35c8b0906b200e2028c015004600d4284871700a2017431d86b102cd0176284823f0a8200d401281b70d1200640198519011e0e5428b832b012a155c3f983591c0e2c2402e84a0804b006401a85190049014601a84250a121c5c00480230066040c07b80510b3e06dc880825d06da08041d891ba80b31e7c40687c52262037a028c0350a32019a019c50900a200cc3628019023e00044068141029900ce00c80350cc2014402a865d025e1464284823f01ee14fc02c871706d216dc019805d09421e7c42a405d8a6a05ec13a8172806700cc0764059806a022c038806c80a3014402ac02309310146330850900a214fc11986bf00b247dc02a805700dd0156028853f0cba015202dd1b7021d015600c84990382015202cc6bf0a12059c02bcedd0c7600c202ac0350a3205ca027c1c51b6d0116284809105522082021c103014100d60278035008628ca01ac035008700f40978023101605945324035807a008c0278045025e133c01a804315510146284823e809f0114855850903310116022806b0931011602780190a36197c022853502220ab432e805301b20f843988a2f14ca09a472d404f8222006428d84450046106c0cb804b881605d2024c11f0001010e2c682c706b61cd41098730804b0d5c012404182de063c1ac81f4807f08dc50f403d8116142400e40398d2600de09780371f9e02a47ed4037895602c47e940338d6200cc0bc80fd244500ce02081368063138c0004027804e0002016c03b10cd00ae0ca800e804f04fc06b401d83e249ec00e90050892394a00ec41d06763932000c0011e6a004c09d801d1e6e009c93d8f30804f000479a80130276009c2218e02804f000479a80b3002500760008f35002604ec2278441083a3ca4798817f1c05004e0008f35003a3cdc013802b1c0611ac2328f291e6217242f680131e0600e40168f3d0e961394203822503c607342818f231e22487479f402d80023cd4013802b1c0611ac79480131e0600e400e8f3708ca3cc42f685c9005a3b4c2738837028a419479188830062436c11281cd0a063c449068f3e806300ac701801d1e6e000479a802708d63ca40a28f23106e20e487484651e6217b428d874508463cfc031921d1e2100b60098f03004e000479a802b1c061194798846b1e52007479b803d24423c440e6816b007217b42e490db110641940a48408802700ac70180131e7a02347918145253a3b4a009c02b1c0600fc00e8f37004e000479a84651e6217b42358f290b9233bc67986db0e9613940168ed309f600dc41b82251072140c8748113024e020c76e88a51e7e004c02793311d3a10842a784a90c8e3ce2016c01d1e6e1d2c0008f35004e00ac701846b1e52139436d803f08ca3b749108f11005a14541658f230ec2075c5b3402d803a3cdc3a580011e6a00ac701803f24423c44013846b1e52229474e893f1e2e020c00986db08ca3cc42f6850902aa13d48d58e710066101c0eb8f23106a0b2c17b91e500d20a42015c07b021e007479b80011e6a01ec0188f3100ae025c01381911e7a00b4781802b03ca068c451402d803a3cdc0008f3500f600c404b85e5028e125c7914027803a3cdc2278441083a3ca479882af1c0500760008f350a12007423784d2803b380c0008f350a1233bc67984d308c6009c133800d028e20d41498291005a07e43aa801c805b010c798402780023cd428484d3004e3ce478b8e0308d23ca4016810f001a4914781811303ba03d4266836f1e2205a499e80e30f2d010e79f85030031009e7018f1700023cd4006810f248a3c0c0ee8027028e118c73980aa804f000479a84691e5200b428488d71cd23cf474e831110760142000c055007600047948059004e117c79880550f6e380c09784a3094a043c00681471e723a740c892451cd202aa013c4b300b2009c79881670cf2016c09784a5114a3a72013cf3700b2000479484611c060154087804b0322010c0248f3d1ce2171c3a58027034e018202dc0550075016602c805500023ca43db855f1c0610fc798405580023ca402a805b00ba3cc421f81331c05017602d805524f5016e02a805980023ca479b8419087a380c9398f3080ab121c0008f29041204f402c8f3700aa380c0bf8f310bda016c74e801901b2140c79f805d09463ce43cc82591e2e3c4435486050c82037483f8f3d0046171c075405d915a2b6202dc05d00fd015624380011e52082402c8f37027a) (ReplayFast.packedGroup 5 0x3c005813d0036007c06d80f90e6200742868ebe803f43f4349401d827a036c07c87311d31006e38c800f03e6006200bc79f0061005609e800b0032004628d8b00801f044c0028031025a0c1417d8301001e002c00c85430a82492488482b7002200ec347400f80ae044c007809f034a0052007c113001604f40078517000a3bf2007c0190016003c00285330a7a005c3009197215e13d200bc47501aa00ec2058638801f044c0078015801605c400283590076041428e400f825a0c0417d8309001e005430080ee802b058c089801c801f003c00b840b1bea0052007c0170a7a003c108913100ea005200bc5330a7a13dc00f8096801f13cc00780158226059a007c80d0bc2105c22e851d000a00ea005c53d0016003c24c8023006201d489884311b4216a42d981bc801f002c0078499002a180477f875708be10c403a8016802b015c00780190226002c04f8031101a01d492c802b0311003e24c800b001e00640788113002a180422f843100ea005c3aa805b003214fc299849f0059005e00c80f1022614fc29981390436127c01d401580321d843ac91c10091003e08992571dfe05fc280400b806205c492480150932008c096880d0036002c2cf81670c4e003c3ab801717261204378912e802f008c406813d20f20a4c07a817b007e09ec00b923f0a99003e09e853d0442003c240803e801704ec00592590eb20c243b0401b8226035200ac113002a49240968651269214f425f8533003613e40898479045e04c200dc02302c600ec29e84bf025a203491f801b0032044c094903f0dd602d200dc0230ca214f425f80190a86150418082fb0226057423c838709b608040fe8291004202d200ad24b0039002e23490bc801304b40184005800a015403c4005806a0014088803d00960154004851902d6065a004c0050a12014c01a82a3005221dc37986570c9602fc1aa829d0e2e1e943629275009900160b884990012002c0024009804600541ab835905320e9c01a8009050a00140198103086241b41ef8043078500560028023002a00d41e691f700361e7c0a085390985006e8fb8035079a146404791330c160e5200ac023049200d428c80ae80130014004800b80ea00c2004c005006a14240bb4005804600cc081814b006a00540048025003600141ac83a71ab2002c131803880170e9c284871702060284584800b029e18dc01b81a88073008c0028359074e006c01a8015004a040c0048d590a1200cc01c80c1008e035201cc5090e2e053c0d485dd006f18ac0924005806a142400d87170046009400a8009006600dc0208039000a013c1d7831b00b204ac3448cb50ce6)))) (q (q (ReplayFast.packedGroup 4 0xee4007809101ea05440178341000d005e00780910d5601f4453401594ba033c566401380264034415901d0029004e0028012802b303c56b401381ea09ec518400f89320004104400d8cd207ba005c00100160d3409684990412138c009400b801a04b4005400d801e002e0138111001a002c67a400fa49204c4406811107aa034c063400b8002080c0458edd08de185c7aa400180320014024800b0222003c29e880d025a000400b851b1422144c1e2811b15c21c6400a871114fa1e442b180911b421112000c1150016044407a800f0f0a1f6c3f088a9117e006c000930f25da281a00dc00b025a0d34289800b22e60e8c08880f5001e04f415c8a09023611140648719103e0d0a000c00b022204f450980c90a2611140008072802f003c09e8d2f22c10006005853d1b420424000400f827a002c00c816b160211142898ae5001e044450a400f827a002c8b98b030a7a03241cd8565001e04842b787d715021b6c4599140802b002c1e385430f1a055c14c839d0692203441e400f8276054a005c005002e003c00a800b0199003e00a8019001e071a00bc1650029003e00a800f0016006409e87190e36005c8fb831d022a0f0c14f8319079a03e4398833c802f005c08a801519b2005400c871b001604f48b04017802a006438d8719002e) (ReplayFast.packedGroup 3 0xf4c009800703860014003801307fa052407a8a75002a2b941dc85af1056405c4394015800a004c00383fd029229d419b838901ea006400a82790b090056002800700260524007809101ea09fc00a4007800a05ac00e8b0101ea0f4c00f8a11001e02441548006803f00740b58b0102922b84009833114fa16f4066401d800a05ac0a48ae100260f4c43b8a7d003a0ebc0cf81ab14ca13240518a92803b05ac56a801302d6005c00d83ad033d006e002800f012203d40678a64802f0014007809101ea284441385348027005c0a4816b15fe2b8c0098a950036284c318833114fd006e002816b15fe004c54a818d1606)) (q (ReplayFast.packedGroup 2 0xec56b8a0704fa1854512401580122b54001c001000a004c08890c5014e0f2c004800f00060e740b5801b002e0a0c16686090029000e0b580050026060c38c81110ede002453e801b002e1634049839f050607dc4178003226a2a4a00ac29b0875004e004800705e60062004c00700162aa40c68008800f) (q (ReplayFast.packedGroup 1 0x44400580010f06000c0b281968007002c0b58003001a006c56a4003802e2b52000c019001200440008005002a000c00990c50cee0444053800f01ea) (ReplayFast.packedGroup 0 0x50006000400380f5153a138c3de4003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32378 : (runProg 6 (evenMask 217) (s32378,get4 s32378 0) p32378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h107 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R (R Z7793 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5960,Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6777,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3793,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z4837 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6957,Z2802,Z2802⟩⟩,⟨⟨Z502,(R (R (R Z4027 u8 8) u72 72) u107 107),Z502,Z502⟩,⟨Z1392,(R (R Z4902 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u44 Z2191 44),Z6368,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2987,Z7318,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4394,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5433,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3207 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨Z2654,Z6820,Z2654,Z2654⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨(R u93 Z1293 93),(R (R (R Z4853 u8 8) u72 72) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1978,Z6186,Z1978,Z1978⟩,⟨Z2840,Z7084,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z522 12),Z4134,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,(R (R Z5319 u84 84) u103 103),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6420,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3018,Z7351,Z3018,Z3018⟩⟩,⟨⟨(R Z932 u84 84),Z4470,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1529 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2494 49),Z6594,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1172,Z1172⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6848,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,(R (R (R Z4870 u8 8) u72 72) u107 107),Z1337,Z1337⟩,⟨Z2044,Z6226,Z2044,Z2044⟩,⟨(R u118 Z2882 118),(R (R Z7162 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4258 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1430 12),(R Z5350 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2320 109),Z6460,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z7489,Z3054,Z3054⟩⟩,⟨⟨(R Z985 u84 84),Z4564,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5695 u107 107),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),Z6666,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,(R (R Z4821 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1848,Z6086,Z1848,Z1848⟩,⟨(R u118 Z2776 118),Z6903,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4007 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R (R Z4886 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2146,Z6270,Z2146,Z2146⟩,⟨Z2959,(R (R Z7214 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z722,Z4318,Z722,Z722⟩,⟨(R u29 Z1474 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6502,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7519,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1003,(R Z4651 u107 107),Z1003,Z1003⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5825 u103 103) u107 107),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6715,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7720,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R (R Z7817 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z4761 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1736,Z5968,Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3800,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1242,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1242,Z1242⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z2817,(R (R Z6981 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4032 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,(R Z5079 u84 84),Z1396,Z1396⟩,⟨Z2203,Z6394,Z2203,Z2203⟩,⟨Z2991,Z7323,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5475 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6562,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3235 u64 64),Z7572,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1140 118),(R (R (R (R Z4793 u8 8) u72 72) u84 84) u107 107),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1812 u103 103) u107 107),Z6014,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2665,(R (R Z6828 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u8 8),Z3874,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1316,(R (R Z4858 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1996,Z6194,Z1996,Z1996⟩,⟨Z2859,Z7091,Z2859,Z2859⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4155,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1417,(R Z5329 u84 84),Z1417,Z1417⟩,⟨(R u44 Z2263 44),Z6436,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3030,(R (R Z7361 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z941,Z4487,Z941,Z941⟩,⟨(R u93 Z1533 93),Z5581,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z6606,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R (R Z7631 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1178,(R (R Z4809 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u44 Z1829 44),Z6050,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2720 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u72 72),Z300,Z300⟩,⟨Z1345,(R (R Z4874 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2056 u8 8),Z6242,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u49 Z2895 49),Z7176,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4270 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1440,(R Z5363 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6472,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3062 44),Z7495,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z991,Z4594,Z991,Z991⟩,⟨(R u93 Z1581 93),Z5751,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6690,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R (R Z7687 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,(R (R Z4825 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1856,Z6094,Z1856,Z1856⟩,⟨(R u118 Z2780 118),Z6918,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4012 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R (R Z4890 u8 8) u72 72) u107 107),Z1370,Z1370⟩,⟨(R u44 Z2152 44),Z6284,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2968,Z7240,Z2968,Z2968⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4348 u107 107),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5401 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6518,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7528,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1007,(R Z4691 u107 107),Z1007,Z1007⟩,⟨(R u80 Z1646 80),(R Z5839 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2576 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R Z7731 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u54 54),(R (R Z4765 u8 8) u72 72),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨Z2626,Z6806,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4845 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u118 Z1953 118),Z6164,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2828,Z7042,Z2828,Z2828⟩⟩,⟨⟨Z510,(R (R Z4038 u8 8) u72 72),Z510,Z510⟩,⟨Z1404,Z5148,Z1404,Z1404⟩,⟨(R u44 Z2245 44),Z6404,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2995,(R (R Z7331 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z904,Z4434,Z904,Z904⟩,⟨(R u29 Z1505 29),(R Z5485 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6570,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3259 u128 128),Z7580,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨(R (R Z1817 u103 103) u107 107),Z6022,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2675,Z6835,Z2675,Z2675⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1327,(R (R (R Z4862 u8 8) u72 72) u107 107),Z1327,Z1327⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u118 Z2867 118),(R (R Z7106 u64 64) u128 128),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R Z4167 u107 107),(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,⟨(R u12 Z1421 12),(R Z5333 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6444,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3043,(R (R Z7369 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z959,Z4510,Z959,Z959⟩,⟨Z1553,Z5605,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,(R (R Z4813 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z1833 44),Z6058,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u118 Z2768 118),Z6872,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3991 u8 8) u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1350,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1350,Z1350⟩,⟨Z2073,Z6250,Z2073,Z2073⟩,⟨(R u113 Z2928 113),Z7182,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R Z4288 u84 84),Z671,Z671⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5376 u84 84) u107 107),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2329,Z6486,Z2329,Z2329⟩,⟨Z3080,Z7502,Z3080,Z3080⟩⟩,⟨⟨Z995,Z4610,Z995,Z995⟩,⟨(R u93 Z1594 93),(R Z5776 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,Z7699,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,(R (R Z4829 u8 8) u72 72),Z1208,Z1208⟩,⟨(R Z1865 u108 108),Z6102,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 Z2784 118),(R (R Z6931 u64 64) u128 128),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z466,(R (R (R Z4018 u8 8) u72 72) u103 103),Z466,Z466⟩,⟨Z1381,(R (R Z4894 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2180,(R (R Z6291 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2976,Z7307,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4366,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1488 93),(R Z5412 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6528,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7535,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4722,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5851,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z6758,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,Z7739,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1124,Z1124⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,⟨Z2650,Z6812,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1966 118),Z6172,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2836 u103 103),Z7064,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4044 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1408,(R Z5313 u84 84),Z1408,Z1408⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6412,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩⟩,⟨⟨Z926,Z4450,Z926,Z926⟩,⟨(R u29 Z1509 29),(R Z5545 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z6586,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,(R (R Z7587 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,(R (R Z4801 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R Z2679 u84 84),Z6840,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1332,(R (R Z4866 u8 8) u72 72),Z1332,Z1332⟩,⟨Z2033,Z6218,Z2033,Z2033⟩,⟨Z2873,Z7122,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4187,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1426,(R Z5342 u84 84),Z1426,Z1426⟩,⟨(R u109 Z2316 109),Z6452,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u107 107),(R (R Z7394 u64 64) u128 128),(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨Z980,Z4551,Z980,Z980⟩,⟨(R u29 Z1557 29),Z5660,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,Z7654,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R Z4817 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1837,Z6068,Z1837,Z1837⟩,⟨(R u118 Z2772 118),Z6887,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z3998 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1356,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6258,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,Z7205,Z2942,Z2942⟩⟩,⟨⟨(R Z696 u13 13),(R Z4304 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5381 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7512,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z999,(R (R Z4626 u103 103) u107 107),Z999,Z999⟩,⟨(R Z1628 u64 64),(R (R Z5817 u103 103) u107 107),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z7706,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1216,(R (R Z4833 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z1869 u108 108),Z6122,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2789,Z6949,Z2789,Z2789⟩⟩,⟨⟨Z478,(R (R Z4023 u8 8) u72 72),Z478,Z478⟩,⟨Z1388,(R (R Z4898 u8 8) u72 72),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z6356,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2983,Z7311,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4382,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1492 93),Z5421,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6536,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7545 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5907,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6768,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3524,Z7774,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z7794,(R u1 Z4 1)⟩,⟨Z1091,(R (R Z4758 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1733,Z5962,Z1733,Z1733⟩,⟨(R u113 Z2605 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3794,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R (R Z4838 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z1917 109),Z6136,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,(R (R Z6958 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z503,(R (R (R Z4028 u8 8) u72 72) u107 107),Z503,Z503⟩,⟨Z1393,(R (R Z4903 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u44 Z2197 44),Z6378,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2988,(R (R Z7319 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4396,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6556,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 Z1134 118),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1789,Z6000,Z1789,Z1789⟩,⟨Z2659,Z6821,Z2659,Z2659⟩⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨Z1304,(R (R Z4855 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1983,Z6188,Z1983,Z1983⟩,⟨Z2846,Z7085,Z2846,Z2846⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,(R Z5320 u84 84),Z1413,Z1413⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6426,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3023,(R (R Z7352 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R Z933 u84 84),Z4478,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5562 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),Z6596,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,(R (R Z7611 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1173,(R (R Z4806 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u44 Z1826 44),Z6038,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6850,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z297 u72 72),Z3927,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,(R (R Z4871 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2052 u8 8),Z6228,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2885,(R (R Z7169 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4260 u84 84),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1431,(R Z5352 u84 84),Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6462,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3055 44),Z7490,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4566 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R Z5729 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,(R (R Z7677 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,(R (R Z4822 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1850,Z6088,Z1850,Z1850⟩,⟨(R u118 Z2777 118),Z6905,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4009 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1362,(R (R Z4887 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u44 Z2149 44),Z6272,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2962,Z7227,Z2962,Z2962⟩⟩,⟨⟨(R u15 Z742 15),Z4322,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u29 Z1477 29),(R (R Z5397 u84 84) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6504,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,(R (R Z7521 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1004,Z4663,Z1004,Z1004⟩,⟨(R u80 Z1638 80),(R Z5832 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),Z6719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R (R Z7722 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R (R Z7842 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1107,(R (R (R Z4762 u8 8) u72 72) u107 107),Z1107,Z1107⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z6800,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3806,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4842 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1945 u54 54),Z6156,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2818,(R (R Z6991 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4034 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1400,(R Z5081 u84 84),Z1400,Z1400⟩,⟨Z2206,(R (R Z6398 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2992,Z7326,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5481 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2396 45),Z6564,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3237,Z7574,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨(R (R Z1813 u103 103) u107 107),Z6016,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2666,Z6830,Z2666,Z2666⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,(R (R Z4859 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1998,Z6196,Z1998,Z1998⟩,⟨(R (R Z2861 u54 54) u64 64),Z7092,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R Z4159 u103 103),(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z1418,(R Z5330 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z6438,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,Z7362,Z3032,Z3032⟩⟩,⟨⟨Z942,Z4494,Z942,Z942⟩,⟨(R u93 Z1534 93),Z5585,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z6608,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R (R Z7632 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1179,(R (R Z4810 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u118 Z2762 118),Z6857,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1347,(R (R Z4875 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2067,Z6244,Z2067,Z2067⟩,⟨(R u49 Z2901 49),Z7177,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4274 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1443,(R Z5370 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z6478,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3066 44),Z7497,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z992,(R Z4599 u107 107),Z992,Z992⟩,⟨(R u93 Z1583 93),(R Z5753 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6692,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z7694,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,(R (R Z4826 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1857,Z6096,Z1857,Z1857⟩,⟨(R u118 Z2781 118),Z6919,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4013 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,(R (R (R Z4891 u8 8) u72 72) u107 107),Z1374,Z1374⟩,⟨Z2156,Z6286,Z2156,Z2156⟩,⟨Z2970,(R (R Z7247 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4350,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5404 u84 84) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6520,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7529,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1008,Z4698,Z1008,Z1008⟩,⟨(R u80 Z1649 80),(R Z5840 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2577 49),Z6748,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R (R Z7732 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u54 54),(R (R Z4766 u8 8) u72 72),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1753,Z5984,Z1753,Z1753⟩,⟨Z2628,Z6807,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4846 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u118 Z1956 118),(R (R Z6166 u64 64) u128 128),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2831,Z7054,Z2831,Z2831⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4039 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1405,Z5150,Z1405,Z1405⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6406,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2996,Z7332,Z2996,Z2996⟩⟩,⟨⟨Z906,Z4435,Z906,Z906⟩,⟨(R u29 Z1506 29),(R Z5524 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨(R Z3260 u128 128),Z7582,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1155,Z1155⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨(R Z2676 u84 84),Z6836,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1328,(R (R Z4863 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2030,Z6204,Z2030,Z2030⟩,⟨(R u118 Z2869 118),(R (R Z7117 u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4175,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u12 Z1423 12),(R Z5336 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2313 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u107 107),Z7375,(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨Z960,Z4519,Z960,Z960⟩,⟨(R u29 Z1554 29),Z5608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,Z7639,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1184,(R (R Z4814 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u118 Z2769 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3994 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1353,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨(R (R Z2079 u72 72) u103 103),Z6252,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4294 u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1462 u76 76),(R Z5378 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2330 45),Z6488,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3082,Z7506,Z3082,Z3082⟩⟩,⟨⟨Z996,Z4611,Z996,Z996⟩,⟨Z1606,(R Z5792 u103 103),Z1606,Z1606⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6700 u64 64) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3455,Z7701,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1210,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1210,Z1210⟩,⟨(R Z1866 u108 108),Z6106,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u118 Z2785 118),Z6946,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1383,(R (R Z4895 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2182,(R (R Z6292 u64 64) u128 128),Z2182,Z2182⟩,⟨Z2978,Z7308,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4370,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1489 93),(R Z5413 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7536,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1056 29),Z4726,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5852,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,(R (R Z7740 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1763,Z5992,Z1763,Z1763⟩,⟨Z2651,Z6814,Z2651,Z2651⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨(R u93 Z1286 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u118 Z1967 118),Z6178,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2837 u103 103),Z7066,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4046 u8 8) u72 72),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1409,(R Z5316 u84 84),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6414,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3005,Z7345,Z3005,Z3005⟩⟩,⟨⟨Z927,Z4458,Z927,Z927⟩,⟨(R u29 Z1510 29),Z5552,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6588,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z4802 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R Z2680 u84 84),Z6842,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1333,(R (R Z4867 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2036,Z6220,Z2036,Z2036⟩,⟨Z2876,Z7124,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z573 12),(R Z4254 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),(R Z5343 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2317 109),Z6454,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u107 107),Z7395,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨Z981,Z4553,Z981,Z981⟩,⟨(R u29 Z1564 29),(R Z5666 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R (R Z7659 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1195,Z1195⟩,⟨(R u44 Z1838 44),Z6070,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u118 Z2773 118),Z6889,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4001 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1357,(R (R (R Z4883 u8 8) u72 72) u107 107),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6260,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),(R Z4306 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R Z5383 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7513,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1000,(R (R Z4627 u103 103) u107 107),Z1000,Z1000⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5819 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6710 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3462,Z7708,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1219,(R (R Z4834 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z1870 u108 108),Z6126,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2795,Z6950,Z2795,Z2795⟩⟩,⟨⟨Z491,(R (R Z4024 u8 8) u72 72),Z491,Z491⟩,⟨Z1389,(R (R Z4899 u8 8) u72 72),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6358,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2984,Z7314,Z2984,Z2984⟩⟩,⟨⟨Z830,Z4383,Z830,Z830⟩,⟨(R u93 Z1493 93),(R Z5423 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6538,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7553,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5939,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6770,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3527,(R (R Z7775 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R (R Z7807 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z4759 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1734,Z5964,Z1734,Z1734⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3795,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,(R (R Z4839 u8 8) u72 72),Z1231,Z1231⟩,⟨(R Z1920 u103 103),Z6138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2807,Z6959,Z2807,Z2807⟩⟩,⟨⟨Z504,(R (R Z4030 u8 8) u72 72),Z504,Z504⟩,⟨Z1394,(R Z5073 u84 84),Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z6386,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2989,Z7320,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5465 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z6558,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3233 u64 64),Z7569,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R u118 Z1136 118),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1791,Z6006,Z1791,Z1791⟩,⟨Z2660,Z6823,Z2660,Z2660⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1307,(R (R Z4856 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1984,Z6190,Z1984,Z1984⟩,⟨Z2847,Z7086,Z2847,Z2847⟩⟩,⟨⟨(R u15 Z530 15),Z4142,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1414,(R Z5327 u84 84),Z1414,Z1414⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6428,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3026,Z7353,Z3026,Z3026⟩⟩,⟨⟨Z934,Z4479,Z934,Z934⟩,⟨(R u93 Z1531 93),(R Z5563 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3326,(R (R Z7622 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1175,(R (R (R Z4807 u8 8) u72 72) u107 107),Z1175,Z1175⟩,⟨(R u44 Z1827 44),Z6046,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6852,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z298,(R (R Z3978 u8 8) u72 72),Z298,Z298⟩,⟨Z1343,(R (R Z4872 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2053 u8 8),(R (R Z6232 u64 64) u128 128),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2891 u128 128),Z7174,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4262 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u12 Z1432 12),(R Z5359 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2322 109),Z6464,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3060 44),Z7491,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z988,Z4588,Z988,Z988⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5734,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,(R (R Z6670 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3385,(R (R Z7684 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z4823 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1851,Z6090,Z1851,Z1851⟩,⟨(R u118 Z2778 118),Z6908,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z4888 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u44 Z2150 44),Z6278,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2964,(R (R Z7237 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4338 u103 103),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1479 29),(R Z5399 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2339 45),Z6510,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7522,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1005,Z4670,Z1005,Z1005⟩,⟨(R u80 Z1640 80),(R Z5833 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),Z6720,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7728,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R (R Z4763 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1750,Z5976,Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z6802,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3821,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1249 u84 84),(R (R (R Z4843 u8 8) u72 72) u107 107),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1948 u54 54),Z6158,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2820,Z7037,Z2820,Z2820⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4035 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1401,(R Z5107 u103 103),Z1401,Z1401⟩,⟨Z2209,(R (R Z6400 u64 64) u128 128),Z2209,Z2209⟩,⟨Z2993,Z7328,Z2993,Z2993⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R u29 Z1503 29),(R Z5483 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z6566 u64 64) u128 128),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3255,(R (R Z7577 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨(R Z1814 u103 103),Z6018,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,Z6831,Z2668,Z2668⟩⟩,⟨⟨(R Z273 u8 8),Z3876,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1322,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1322,Z1322⟩,⟨Z1999,Z6198,Z1999,Z1999⟩,⟨(R (R Z2862 u54 54) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z4162,(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,⟨(R u12 Z1419 12),(R Z5331 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3034,Z7366,Z3034,Z3034⟩⟩,⟨⟨Z943,Z4502,Z943,Z943⟩,⟨(R u93 Z1535 93),Z5587,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7634,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R (R Z4811 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1831,Z6054,Z1831,Z1831⟩,⟨(R u118 Z2763 118),(R (R Z6862 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1348,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨Z2068,Z6246,Z2068,Z2068⟩,⟨(R u113 Z2921 113),Z7179,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4276 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1446,(R (R Z5374 u84 84) u103 103),Z1446,Z1446⟩,⟨(R u109 Z2326 109),Z6480,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R (R Z7500 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z993,Z4602,Z993,Z993⟩,⟨(R u93 Z1590 93),(R Z5767 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R (R Z7696 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,(R (R Z4827 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1860,(R (R Z6098 u64 64) u128 128),Z1860,Z1860⟩,⟨(R u118 Z2782 118),Z6920,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z455,(R (R Z4014 u8 8) u72 72),Z455,Z455⟩,⟨Z1376,(R (R (R Z4892 u8 8) u72 72) u107 107),Z1376,Z1376⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨Z2973,(R (R Z7271 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4358,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1486 93),(R (R Z5405 u84 84) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6522,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7530 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1009,Z4702,Z1009,Z1009⟩,⟨(R Z1654 u128 128),Z5847,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2578 49),Z6752,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z7733,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u54 54),(R (R Z4767 u8 8) u72 72),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1759,Z5986,Z1759,Z1759⟩,⟨Z2646,Z6809,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4847 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u118 Z1962 118),(R (R Z6168 u64 64) u128 128),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2834 u103 103),Z7057,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4042 u8 8) u72 72),Z512,Z512⟩,⟨Z1406,(R Z5168 u103 103),Z1406,Z1406⟩,⟨(R u44 Z2248 44),Z6408,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2997,Z7341,Z2997,Z2997⟩⟩,⟨⟨Z907,Z4442,Z907,Z907⟩,⟨(R u29 Z1507 29),Z5539,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6578,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),Z7584,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z4799 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1819,(R (R Z6026 u64 64) u128 128),Z1819,Z1819⟩,⟨(R Z2677 u84 84),(R (R Z6838 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1329,(R (R Z4864 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2031,Z6210,Z2031,Z2031⟩,⟨(R u118 Z2870 118),Z7119,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u12 Z567 12),Z4179,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1424,(R Z5339 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,(R (R Z7376 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z962,Z4542,Z962,Z962⟩,⟨(R u29 Z1555 29),Z5610,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,(R (R Z7642 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R (R Z4815 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u44 Z1835 44),Z6062,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u118 Z2770 118),(R (R Z6883 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3995 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1354,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4300 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5379 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3087,Z7508,Z3087,Z3087⟩⟩,⟨⟨Z997,Z4618,Z997,Z997⟩,⟨Z1617,(R Z5796 u107 107),Z1617,Z1617⟩,⟨(R u113 Z2550 113),Z6704,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,Z7703,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,(R (R Z4831 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1867,Z6114,Z1867,Z1867⟩,⟨(R u118 Z2786 118),Z6947,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1384,(R (R Z4896 u8 8) u72 72),Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z6350,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2979,Z7309,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4374,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1490 93),(R Z5414 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z7537,Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1057 29),Z4730,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6766,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,(R (R Z7747 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨Z2652,(R (R Z6817 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u93 Z1287 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u118 Z1969 118),Z6182,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2838 u103 103),(R (R Z7067 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4047 u8 8) u72 72),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1410,(R Z5317 u84 84),Z1410,Z1410⟩,⟨(R u44 Z2254 44),Z6416,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3006,Z7347,Z3006,Z3006⟩⟩,⟨⟨(R Z930 u84 84),Z4462,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1527 93),(R Z5553 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6590,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z7603,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1169,(R (R Z4803 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u44 Z1823 44),Z6034,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2681,Z6846,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u72 72),Z3884,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1335,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨Z2038,Z6222,Z2038,Z2038⟩,⟨(R u118 Z2878 118),(R (R Z7127 u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4256 u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1428,(R Z5345 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2318 109),Z6456,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u107 107),(R (R Z7396 u64 64) u128 128),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R Z983 u84 84),Z4556,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5674 u107 107),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,Z7661,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R (R Z4819 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1845,Z6078,Z1845,Z1845⟩,⟨(R u118 Z2774 118),Z6890,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4002 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1358,(R (R Z4884 u8 8) u72 72),Z1358,Z1358⟩,⟨(R Z2133 u107 107),Z6262,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2947,Z7209,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z709 80),(R Z4310 u84 84),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1470 29),(R Z5387 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z6498,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3102 u108 108),Z7516,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1001,(R (R Z4628 u103 103) u107 107),Z1001,Z1001⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5820 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6712 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3463,(R (R Z7711 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3771,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1224 u8 8),(R (R Z4835 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z1873 45),Z6128,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2796,Z6953,Z2796,Z2796⟩⟩,⟨⟨Z492,(R (R (R Z4025 u8 8) u72 72) u107 107),Z492,Z492⟩,⟨Z1390,(R (R Z4900 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨Z2985,Z7316,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5427,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6546,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6771,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,(R (R Z7786 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R (R Z7814 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1096,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1096,Z1096⟩,⟨Z1735,Z5966,Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3799,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1236,(R (R Z4840 u8 8) u72 72),Z1236,Z1236⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨Z2810,Z6960,Z2810,Z2810⟩⟩,⟨⟨Z505,(R (R Z4031 u8 8) u72 72),Z505,Z505⟩,⟨Z1395,(R Z5074 u84 84),Z1395,Z1395⟩,⟨(R u44 Z2199 44),Z6390,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2990,Z7321,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4410,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5471,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6560,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),Z7570,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1137 118),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1801,Z6008,Z1801,Z1801⟩,⟨Z2662,Z6825,Z2662,Z2662⟩⟩,⟨⟨(R Z268 u8 8),Z3873,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1309,(R (R Z4857 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1987,Z6192,Z1987,Z1987⟩,⟨Z2850,Z7089,Z2850,Z2850⟩⟩,⟨⟨(R u15 Z531 15),Z4143,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1416 12),(R Z5328 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6434,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3029,Z7360,Z3029,Z3029⟩⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨(R u93 Z1532 93),Z5568,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R (R Z7629 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R (R Z4808 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1828,Z6048,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6854,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3979 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1344,(R (R Z4873 u8 8) u72 72),Z1344,Z1344⟩,⟨(R Z2055 u8 8),Z6238,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2893,Z7175,Z2893,Z2893⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4266 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u12 Z1433 12),(R Z5360 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2323 109),Z6470,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3061,Z7492,Z3061,Z3061⟩⟩,⟨⟨Z990,(R Z4592 u103 103),Z990,Z990⟩,⟨(R u93 Z1580 93),Z5747,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,(R (R Z7686 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z4824 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨(R u118 Z2779 118),Z6911,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4011 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R (R Z4889 u8 8) u72 72) u107 107),Z1369,Z1369⟩,⟨(R u44 Z2151 44),Z6282,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2965,Z7239,Z2965,Z2965⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4342,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5400 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7525,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1006,Z4671,Z1006,Z1006⟩,⟨(R u80 Z1644 80),(R Z5836 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2575,Z6729,Z2575,Z2575⟩,⟨Z3489,(R (R Z7729 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u54 54),(R (R Z4764 u8 8) u72 72),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4844 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1951,Z6162,Z1951,Z1951⟩,⟨Z2822,Z7039,Z2822,Z2822⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4036 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1402,Z5117,Z1402,Z1402⟩,⟨Z2215,Z6402,Z2215,Z2215⟩,⟨Z2994,Z7330,Z2994,Z2994⟩⟩,⟨⟨Z894,Z4426,Z894,Z894⟩,⟨(R u29 Z1504 29),(R Z5484 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6568 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3258 u128 128),Z7579,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1149,Z1149⟩,⟨(R Z1815 u107 107),Z6020,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2671,Z6833,Z2671,Z2671⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1323,(R (R Z4861 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2001,Z6200,Z2001,Z2001⟩,⟨(R (R Z2864 u54 54) u64 64),Z7096,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4163,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1420,(R (R Z5332 u84 84) u103 103),Z1420,Z1420⟩,⟨(R u45 Z2304 45),Z6442,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3038,Z7367,Z3038,Z3038⟩⟩,⟨⟨Z957,Z4506,Z957,Z957⟩,⟨(R u93 Z1536 93),Z5595,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z7635,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨Z1181,(R (R Z4812 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 Z1832 44),Z6056,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u118 Z2764 118),Z6870,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3990 u8 8) u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1349,(R (R (R (R Z4877 u8 8) u72 72) u103 103) u107 107),Z1349,Z1349⟩,⟨Z2070,Z6248,Z2070,Z2070⟩,⟨(R u113 Z2927 113),Z7180,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4280 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1452,(R Z5375 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2328 109),Z6484,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3072 44),Z7501,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z994,Z4604,Z994,Z994⟩,⟨(R u93 Z1592 93),(R Z5768 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6696,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,Z7697,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z4828 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1863,(R (R Z6100 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u118 Z2783 118),Z6926,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z459,(R (R Z4015 u8 8) u72 72),Z459,Z459⟩,⟨Z1380,(R (R (R Z4893 u8 8) u72 72) u107 107),Z1380,Z1380⟩,⟨Z2172,(R (R Z6290 u64 64) u128 128),Z2172,Z2172⟩,⟨Z2975,(R (R Z7291 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z819 80),Z4362,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1487 93),(R Z5409 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6524,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7533,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1042,Z4706,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5848,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6754,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,Z7735,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1122,Z1122⟩,⟨Z1761,Z5988,Z1761,Z1761⟩,⟨Z2649,Z6810,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨Z2835,Z7059,Z2835,Z2835⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4043 u8 8) u72 72),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1407,Z5174,Z1407,Z1407⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6410,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2998,(R (R Z7342 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z908,Z4444,Z908,Z908⟩,⟨(R u29 Z1508 29),(R Z5543 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),Z6580,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,Z7585,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z4800 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u44 Z1820 44),(R (R Z6028 u64 64) u128 128),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2678 u84 84),Z6839,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1330,(R (R Z4865 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2032,Z6212,Z2032,Z2032⟩,⟨Z2872,Z7120,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z568 12),Z4186,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1425 12),(R Z5341 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),Z6450,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u107 107),(R (R Z7387 u64 64) u128 128),(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨Z979,Z4546,Z979,Z979⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5626 u103 103) u107 107),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2513 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R (R Z7651 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z4816 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u44 Z1836 44),Z6066,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u118 Z2771 118),Z6885,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z3996 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1355,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z6256,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z7203,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4302 u84 84),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5380 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2332 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,(R (R Z7511 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z998,(R Z4624 u103 103),Z998,Z998⟩,⟨(R Z1627 u16 16),Z5799,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R (R Z7704 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1214,(R (R (R Z4832 u8 8) u72 72) u107 107),Z1214,Z1214⟩,⟨(R Z1868 u108 108),Z6118,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,Z6948,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4022 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1385,(R (R Z4897 u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2184 u108 108),Z6354,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2982,Z7310,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4381,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1491 93),(R Z5415 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6534,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨Z1065,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5899,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6767,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3506,(R (R Z7758 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1132,Z1132⟩,⟨Z1787,Z5996,Z1787,Z1787⟩,⟨Z2653,Z6818,Z2653,Z2653⟩⟩,⟨⟨Z255,Z3855,Z255,Z255⟩,⟨(R u93 Z1292 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z6184,Z1972,Z1972⟩,⟨(R Z2839 u103 103),Z7082,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4130,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1411,(R Z5318 u84 84),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6418,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3009,Z7349,Z3009,Z3009⟩⟩,⟨⟨(R Z931 u84 84),Z4466,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5559 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6592,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,(R (R Z7604 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1171,(R (R Z4804 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1824,Z6035,Z1824,Z1824⟩,⟨(R Z2705 u54 54),(R (R Z6847 u64 64) u128 128),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z295 u72 72),Z3885,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,(R (R Z4869 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2042,Z6224,Z2042,Z2042⟩,⟨(R u118 Z2879 118),Z7141,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4257 u84 84),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u12 Z1429 12),(R Z5349 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2319 109),Z6458,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R (R Z7397 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z984 u84 84),(R Z4560 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),Z5689,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R (R Z7666 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,(R (R (R Z4820 u8 8) u72 72) u107 107),Z1197,Z1197⟩,⟨Z1847,Z6080,Z1847,Z1847⟩,⟨(R u118 Z2775 118),Z6901,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z406,(R (R Z4006 u8 8) u72 72),Z406,Z406⟩,⟨Z1359,(R (R Z4885 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z2958,Z7213,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z712 80),Z4314,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1473 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7518,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1002,(R Z4638 u103 103),Z1002,Z1002⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5824 u103 103) u107 107),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6714,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3464,Z7719,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1226 u8 8),(R (R Z4836 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z1905 109),Z6130,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2797,Z6956,Z2797,Z2797⟩⟩,⟨⟨Z495,(R (R (R Z4026 u8 8) u72 72) u107 107),Z495,Z495⟩,⟨Z1391,(R (R Z4901 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2188 u108 108),Z6366,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2986,Z7317,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z6548,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u118 Z3202 118),Z7562,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6773,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,Z7792,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32378 ok32378)
