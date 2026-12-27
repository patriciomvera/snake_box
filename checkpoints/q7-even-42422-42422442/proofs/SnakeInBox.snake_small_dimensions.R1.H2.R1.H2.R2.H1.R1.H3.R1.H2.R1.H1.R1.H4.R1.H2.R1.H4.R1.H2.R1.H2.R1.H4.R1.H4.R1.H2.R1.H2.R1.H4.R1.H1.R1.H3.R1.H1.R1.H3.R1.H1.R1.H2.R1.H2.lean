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
private def s22600 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112163272884240) (lf 155653) (lf 155653)) (node (lf 15637880999) (lf 8855355999663247949896) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745221) (lf 8560262117887677497380) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930667)) (node (node (lf 9740205138888510980100) (lf 1008918477656555596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 134152231018612) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 972885277557784644) (lf 62127843418185) (lf 62127843418185)) (lf 16577880275)) (node (node (lf 82814444134824463330082835) (lf 7895990175650529263644) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 828759097855115276) (lf 135802102669463) (lf 135802102669463)) (lf 15034163400) (lf 3244303)) (node (node (lf 10478164998020038606868) (lf 8264961095818015064110) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 8707601875600417259542) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 3457353))) (node (node (node (lf 7158066364012550996100) (lf 89620801388574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 131955086458956) (lf 3020251147) (lf 3020251147)) (node (lf 128106595131529) (lf 8707836071577133973542) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091597)) (node (node (lf 42333143932939) (lf 1135030259721961539) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 7969660047360073564168) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1099005860212703312) (lf 14430134419) (lf 14430134419)) (lf 138554908639412)) (node (node (lf 46732801187861) (lf 94568603549726) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 6789140487533087719438) (lf 4362543157) (lf 4362543157)) (lf 6510321749) (lf 3359007)) (node (node (lf 12819095703) (lf 9298167915131978907694) (lf 12819095703) (lf 12819095703)) (node (lf 680003) (lf 6789149506826970382372) (lf 680003) (lf 680003)) (lf 15906676901) (lf 3391835))) (node (node (node (lf 10000375941) (lf 95668450885678) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 96767426232328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 972886382975057990) (lf 1679437) (lf 1679437)) (lf 1648379043718709350)) (node (node (lf 918820095354028164) (lf 819750793317302288) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 882780299124572168) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151174) (lf 14020088513050138345532)) (node (node (lf 100615985488007) (lf 123155906297886) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 6789077440436839301140) (lf 1548459) (lf 1548459)) (lf 6510338135) (lf 3326247)) (node (node (lf 29140078338053) (lf 9298167918430513791028) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 1098975077108449316) (lf 125907571875973) (lf 125907571875973)) (lf 16577798375) (lf 3260777))) (node (node (node (lf 4764917767) (lf 100066497396790) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 891802896575283236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 7969885253729721565240) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129722695761)) (node (node (lf 96217938911367) (lf 13422362640) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 6051198665889813790732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108004270018969750) (lf 3195139)) (node (node (lf 5972860937) (lf 109962706092076) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 972874286468104212) (lf 8389107765) (lf 8389107765)) (lf 106994141370981130044981282) (lf 3440961)) (node (node (lf 10847144912193109418018) (lf 131953610063926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430036103) (lf 8781532974780047196196) (lf 14430036103) (lf 14430036103)) (lf 132506789404873) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 1335312) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 117661166649416) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 9003056033251550101540) (lf 48933703852041) (lf 48933703852041)) (lf 68727060930605)) (node (node (lf 1138699) (lf 123156241842260) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 118753162035227) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 8560262135479863541828) (lf 62127843418129) (lf 62127843418129)) (lf 2007157)) (node (node (lf 12013723795) (lf 819740899725983772) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 882782498147827724) (lf 135802505322663) (lf 135802505322663)) (lf 778323) (lf 3490065)) (node (node (lf 14832345237) (lf 11677466670) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 828759098526203926) (lf 12819226783) (lf 12819226783)) (lf 7047258149) (lf 3178833))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 15033172052) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 101166881570872) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573)) (node (node (lf 42334217707533) (lf 16912449603) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 7969669054559328321544) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 9003074076237361938520) (lf 48933972254741) (lf 48933972254741)) (lf 13798700558169410289718)) (node (node (lf 810733704834072708) (lf 8264952079822667284510) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499763) (lf 7969732108252646506510) (lf 499763) (lf 499763)) (lf 6241820749) (lf 3490079)) (node (node (lf 1294492) (lf 100067638165556) (lf 1294492) (lf 1294492)) (node (lf 1728707) (lf 7969741127546529169444) (lf 1728707) (lf 1728707)) (lf 9003074085041038983332) (lf 3440993))) (node (node (node (lf 13221666949) (lf 11677491246) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 96767426265100) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 129754184122448) (lf 44535388872717) (lf 44535388872717)) (lf 1974511)) (node (node (lf 1171471) (lf 918833285130780688) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 7969885227341442498568) (lf 134702322573461) (lf 134702322573461)) (lf 119311441748167) (lf 2023663)) (node (node (lf 963857191810515078) (lf 7895990184446622285868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 792723704303091732) (lf 1564827) (lf 1564827)) (lf 12986944728738600517712) (lf 3522861)) (node (node (lf 88255274414894044026257412) (lf 12214337590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 828752496758816804) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911047) (lf 3195245))) (node (node (node (lf 11208302727) (lf 1135007172595253302) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 101166881374235) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1062950674377605176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107241)) (node (node (lf 783713206178758790) (lf 1135019264605519888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 7305586270103599759372) (lf 65424767508519) (lf 65424767508519)) (lf 5973401685) (lf 3350935)) (node (node (lf 1261056277933637652) (lf 1008900880974118956) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 882786896194338836) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3547567)) (node (node (lf 11745419399) (lf 112155823800384) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 7969885242734605287460) (lf 48933166964805) (lf 48933166964805)) (lf 15638241481) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 89620667170844) (lf 1138823) (lf 1138823)) (node (lf 828759099600830600) (lf 138551887888456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502125765) (lf 828759099599945766) (lf 119310502125765) (lf 119310502125765)) (lf 110016824881924623630630956)) (node (node (lf 13624254603) (lf 138549404860500) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 1044953871208480856) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 972886377069412422) (lf 62128917192721) (lf 62128917192721)) (lf 68727329169461)) (node (node (lf 1220629) (lf 112160655638556) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1062926485121794060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 104576584825608356753915930) (lf 3277077)) (node (node (lf 121506572181645) (lf 112161863598126) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702584) (lf 972874286602321942) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 3391829))) (node (node (node (lf 4630618117) (lf 94568939257900) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 16912449620) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 1071957878195994680) (lf 1663051) (lf 1663051)) (lf 9298240007368016167084)) (node (node (lf 95118293049483) (lf 10603446288) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 882802293115224072) (lf 64324987412517) (lf 64324987412517)) (lf 102762089264516544363790356) (lf 16577781943)) (node (node (lf 98966516703364) (lf 7896107270340352737310) (lf 98966516703364) (lf 98966516703364)) (node (lf 516147) (lf 9076536752677232869390) (lf 516147) (lf 516147)) (lf 6241755165) (lf 3227941)) (node (node (lf 1835164) (lf 7527172400960118521908) (lf 1835164) (lf 1835164)) (node (lf 46734412128261) (lf 828759099465728036) (lf 46734412128261) (lf 46734412128261)) (lf 7047274567) (lf 3539297))) (node (node (node (lf 1006706695) (lf 98966985932852) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511117) (lf 96767426330644) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 1071975470382039128) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943791)) (node (node (lf 9961376916589078724614) (lf 100061195714576) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973625493) (lf 1062924286098538504) (lf 101716973625493) (lf 101716973625493)) (lf 119311441649815) (lf 16510730430)) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855787295240175770) (lf 738671708118220820) (lf 855787295240175770) (lf 855787295240175770)) (lf 1585320401457315920) (lf 3424565)) (node (node (lf 12148056197) (lf 8265060179407863906358) (lf 12148056197) (lf 12148056197)) (node (lf 12027664485213765386246) (lf 8781478931584518651940) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 15503777959) (lf 3309935))) (node (node (node (lf 13355835527) (lf 131948912050211) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 108863463579718) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 8707836081472738623544) (lf 16040681615) (lf 16040681615)) (lf 16175177961)) (node (node (lf 44531361882121) (lf 14362001424) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 6789140486433576091660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973385289) (lf 3547567)) (node (node (lf 253979) (lf 117659287601196) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 6125057705276382412822) (lf 16980091053) (lf 16980091053)) (lf 1892547) (lf 3293509)) (node (node (lf 15503515783) (lf 688192) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 9002902910864219226148) (lf 57729796874311) (lf 57729796874311)) (lf 109412288176133265261412394) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 8855401037858544992332) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119310502125705) (lf 828753596270444582) (lf 119310502125705) (lf 119310502125705)) (lf 139104127639725)) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 5534689829625983565832) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1044953867785797712) (lf 1728595) (lf 1728595)) (lf 138554908754148)) (node (node (lf 3557007381) (lf 117658213859356) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 6051207674188580175886) (lf 1515577) (lf 1515577)) (lf 1728715) (lf 3440925)) (node (node (lf 10551960965571011592206) (lf 8265105211006091182126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011896) (lf 891795194960723990) (lf 175926223011896) (lf 175926223011896)) (lf 15638241477) (lf 3424599))) (node (node (node (lf 9463472261) (lf 1008900885470511148) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 138552827412566) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 107763951337540) (lf 15772262603) (lf 15772262603)) (lf 9298240007367613317292)) (node (node (lf 112710479093893) (lf 1080958476085461008) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 1098975075229401096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426915254343) (lf 1007723)) (node (node (lf 5838725143) (lf 963857187447930910) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 828740402130911246) (lf 417835) (lf 417835)) (lf 15101304989) (lf 3162407)) (node (node (lf 1368227) (lf 12080283700) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 972874287541846052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798663) (lf 3342691))) (node (node (node (lf 1543626759) (lf 12080021539) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 738675561106538518) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 882806687403638840) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 9961448981879698046982) (lf 918844280247222288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 8707836055084459556872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804116164759) (lf 16980517089)) (node (node (lf 3825393673) (lf 94563637657644) (lf 3825393673) (lf 3825393673)) (node (lf 4362575901) (lf 792724803814735892) (lf 4362575901) (lf 4362575901)) (lf 1843417) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 1135007169977679926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 882795692287361060) (lf 14430052551) (lf 14430052551)) (lf 13282160193960349040712) (lf 3482023))) (node (node (node (lf 1122313) (lf 138549404860480) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 118759067967576) (lf 105015240155303) (lf 105015240155303)) (node (lf 15973564558) (lf 9003083065844430651448) (lf 15973564558) (lf 15973564558)) (lf 7986913395)) (node (node (lf 1225023080250851336) (lf 16912449552) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015777091735) (lf 7969732107153134878732) (lf 105015777091735) (lf 105015777091735)) (lf 123159866687688) (lf 3326217)) (node (node (lf 1269907) (lf 131952938975276) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 7305649325995941199894) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3227975)) (node (node (lf 12416589991) (lf 16107044928) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 1062939679261327396) (lf 57729259986953) (lf 57729259986953)) (lf 16040943787) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 10939432976) (lf 90119) (lf 90119)) (node (lf 15637733513) (lf 112163608428616) (lf 15637733513) (lf 15637733513)) (node (lf 48933166948361) (lf 8707836070477622345764) (lf 48933166948361) (lf 48933166948361)) (lf 62129722712141)) (node (node (lf 13490004103) (lf 1008918479804039244) (lf 13490004103) (lf 13490004103)) (node (lf 7010555477762724118670) (lf 135251742646390) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388905489) (lf 1044942872669454404) (lf 44535388905489) (lf 44535388905489)) (lf 16577880243)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 96766419140620) (lf 100617327796375) (lf 100617327796375)) (lf 778333) (lf 3375377)) (node (node (lf 10478164998020038606860) (lf 100067235512366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 8781388851895389683734) (lf 12819292335) (lf 12819292335)) (lf 7315726437) (lf 3391821))) (node (node (node (lf 1089541) (lf 918823944785068062) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 138552156323916) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906121) (lf 8781623047872106397734) (lf 128107668906121) (lf 128107668906121)) (lf 139104396091565)) (node (node (lf 42332338626565) (lf 16107462768) (lf 42332338626565) (lf 42332338626565)) (node (lf 16308936883) (lf 792716006916276232) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1108013059601662032) (lf 16309182611) (lf 16309182611)) (lf 2023543)) (node (node (lf 83418980840616371454885892) (lf 7895990176750040891422) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 7231862345302922264590) (lf 12416639157) (lf 12416639157)) (lf 6510321741) (lf 3408159)) (node (node (lf 12819095695) (lf 131953073193006) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 7231871364596804927524) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3318163))) (node (node (node (lf 11074117765) (lf 95668451049518) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 85221278613512) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 1107994371796418630) (lf 59928551710789) (lf 59928551710789)) (lf 13503521126143666995246)) (node (node (lf 918828891447050372) (lf 11677319184) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 7969876220142187741192) (lf 134702591025331) (lf 134702591025331)) (lf 103366625961301253300994070) (lf 114852565098911132447113276)) (node (node (lf 118208171532423) (lf 9298167906335885885470) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 675621313334919188) (lf 1548443) (lf 1548443)) (lf 6510338079) (lf 3375405)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 1107982276363206692) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15638257863) (lf 3309929))) (node (node (node (lf 4765048839) (lf 1080963977066709046) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 90170356006948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 9002902921859335503928) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657386792662171728)) (node (node (lf 10671480967) (lf 112155823800336) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 792714907673067532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108003719927611542) (lf 3219847)) (node (node (lf 5973155861) (lf 7896125292435443646508) (lf 5973155861) (lf 5973155861)) (node (lf 4094009373) (lf 1098975076034707476) (lf 4094009373) (lf 4094009373)) (lf 1892581) (lf 3473729)) (node (node (lf 10847144907794593103878) (lf 138550679928886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 9002893903664964468772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257865) (lf 3309943)))) (node (node (node (node (lf 1138821) (lf 548880) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 8855446071655795523656) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 8781713118765142343716) (lf 57729796874249) (lf 57729796874249)) (lf 62129722466349)) (node (node (lf 1006739467) (lf 123151745450051) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 118757658394704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 8707836088069808390212) (lf 62128917192777) (lf 62128917192777)) (lf 68727329415253)) (node (node (lf 14161207443) (lf 10469507100) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7969876222341210996748) (lf 135801968320663) (lf 135801968320663)) (lf 778315) (lf 3522833)) (node (node (lf 12684861581) (lf 7527172397661583638574) (lf 12684861581) (lf 12684861581)) (node (lf 1564847) (lf 882802294054748182) (lf 1564847) (lf 1564847)) (lf 7315693637) (lf 3211601))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 1135030259721961556) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 972878686393663544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307497500845)) (node (node (lf 42334217805837) (lf 85767544340496) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 792723703497785352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 64327403610133) (lf 16577880279)) (node (node (lf 85771907383428) (lf 98966650126366) (lf 85771907383428) (lf 85771907383428)) (node (lf 499755) (lf 8560027918612425900046) (lf 499755) (lf 499755)) (lf 8389369941) (lf 3522847)) (node (node (lf 15033680028) (lf 1008905279020466228) (lf 15033680028) (lf 15033680028)) (node (lf 1613893) (lf 8560036937906308562980) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3473761))) (node (node (node (lf 13221798021) (lf 1135002774548742190) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 738675560569667598) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 130853695766608) (lf 59928820162573) (lf 59928820162573)) (lf 16175194287)) (node (node (lf 25839664226315) (lf 12080021520) (lf 25839664226315) (lf 25839664226315)) (node (lf 103916265447589) (lf 8560181037701221892104) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415315) (lf 2023615)) (node (node (lf 963870386419851410) (lf 95669054717996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 6789140490831622602772) (lf 1466539) (lf 1466539)) (lf 12986944728738600517712) (lf 3359023)) (node (node (lf 12148121765) (lf 7527172402059630149686) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878448541828) (lf 7969822192339821985828) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040911015) (lf 3211631))) (node (node (node (lf 13355786375) (lf 112161125400640) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 101166882185272) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1071957873766563896) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175194349)) (node (node (lf 9346855575561) (lf 117653516222480) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 7969669056758351577100) (lf 65424767508503) (lf 65424767508503)) (lf 6510288983) (lf 3449251)) (node (node (lf 1261056277933637640) (lf 1080958476085788716) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058205) (lf 972858889278717972) (lf 12685058205) (lf 12685058205)) (lf 1876131) (lf 3178821)) (node (node (lf 15503581351) (lf 1008918473160097856) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 8560181053094384680996) (lf 57729259987013) (lf 57729259987013)) (lf 16175145161) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 918841536836894748) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230564) (lf 1008918473160163404) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147973) (lf 882802295128490022) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873101)) (node (node (lf 11476787339) (lf 1080981569252753494) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 792710509358055432) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078755400) (lf 1044943972181082182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 13724904574675183108148)) (node (node (lf 1946329107) (lf 1008892084881096732) (lf 1946329107) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 8707836057283482812428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810643) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 963865983540953134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 1107982275423682582) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6778560549) (lf 3424597))) (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 123159664394326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 1098979475960266808) (lf 7181279307) (lf 7181279307)) (lf 8855504637150434525356)) (node (node (lf 112710479093899) (lf 810742494416699408) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 96766150705160) (lf 31339638464533) (lf 31339638464533)) (lf 102762974726248130400632852) (lf 16577650871)) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 828759097989333006) (lf 516139) (lf 516139)) (lf 8389369885) (lf 3260709)) (node (node (lf 303139) (lf 109963242962996) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 882802294994272292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7047274535) (lf 3162467))) (node (node (node (lf 1543577607) (lf 963869287243235380) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 96766956363796) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1098997068146311256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958119)) (node (node (lf 9961448974183116652550) (lf 12214255632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 1071931485487497224) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415255) (lf 2072817)) (node (node (lf 1543675913) (lf 9297969755648862617644) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 7969732111551181389844) (lf 1548349) (lf 1548349)) (lf 1585320401323098192) (lf 3359031)) (node (node (lf 15369412773) (lf 112162400469046) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 9002839860469435924516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1908841) (lf 3375473))) (node (node (node (lf 11208417415) (lf 131952334995520) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 11812429904) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 8781623057767711047736) (lf 16040648847) (lf 16040648847)) (lf 16175177905)) (node (node (lf 1224988445433233416) (lf 15033171984) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 7231862344203410636812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288969) (lf 3178761)) (node (node (lf 221203) (lf 8855446056262632734764) (lf 221203) (lf 221203)) (node (lf 16980091037) (lf 792723704437309462) (lf 16980091037) (lf 16980091037)) (lf 1892515) (lf 3342661)) (node (node (lf 100617059360903) (lf 1008923970718318656) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 9076689887159191650340) (lf 44535120453641) (lf 44535120453641)) (lf 16040960235) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 117661435084876) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147913) (lf 7969822193439333613606) (lf 128106595147913) (lf 128106595147913)) (lf 130307900154029)) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 792714907404632072) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1062968266563715152) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596)) (node (node (lf 5704491029) (lf 123155772080156) (lf 5704491029) (lf 5704491029)) (node (lf 35737953558581) (lf 675618014800035854) (lf 35737953558581) (lf 35737953558581)) (lf 1728667) (lf 3473693)) (node (node (lf 10551960982613777399830) (lf 8855401021365870575662) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 972859988790345750) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3539287))) (node (node (node (lf 10000343173) (lf 1008913530458210348) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 131956428636256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 972885283463430212) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 112711552835717) (lf 11543085072) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 828737103596027912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 48934106488855) (lf 2072701)) (node (node (lf 5838921751) (lf 10603888670) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 972855590743834638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16980353229) (lf 3227943)) (node (node (lf 1400995) (lf 8265105214304626065460) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1044931881579905060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986798631) (lf 3178857))) (node (node (node (lf 2617368583) (lf 12080930868) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 96767426347030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 7969876246530466807864) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946281)) (node (node (lf 96217938911371) (lf 109956800512016) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 8781623031379431981064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116066455) (lf 16913400032)) (node (node (lf 5972877321) (lf 1008900880973955116) (lf 5972877321) (lf 5972877321)) (node (lf 8389140541) (lf 828759098391986196) (lf 8389140541) (lf 8389140541)) (lf 843877) (lf 3350935)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7969876235535350530084) (lf 15503794375) (lf 15503794375)) (lf 1621353597059760200) (lf 3277173))) (node (node (node (lf 1140924423) (lf 918844288233209928) (lf 1140924423) (lf 1140924423)) (node (lf 131403519221903) (lf 127555161251944) (lf 131403519221903) (lf 131403519221903)) (node (lf 15973531790) (lf 891820483728162884) (lf 15973531790) (lf 15973531790)) (lf 16577896691)) (node (node (lf 1225023080250834952) (lf 86871887822876) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802505339063) (lf 8560027917512914272268) (lf 135802505339063) (lf 135802505339063)) (lf 15034163414) (lf 3244301)) (node (node (lf 1269899) (lf 138550008840236) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 738672807629848598) (lf 4362592303) (lf 4362592303)) (lf 1990851) (lf 3260743)) (node (node (lf 11879637129) (lf 16912449600) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 1071946878650286116) (lf 48933703852101) (lf 48933703852101)) (lf 15772246187) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 123156241842192) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 9298077857433082495048) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 8781623046772594769956) (lf 57729259970569) (lf 57729259970569)) (lf 62129722662989)) (node (node (lf 13490004101) (lf 13691543628) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 972885277557686299) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 1098986069003206724) (lf 62128917192781) (lf 62128917192781)) (lf 16309182643)) (node (node (lf 12013707411) (lf 8264952078723155656732) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 972874285931233292) (lf 135801968418983) (lf 135801968418983)) (lf 761931) (lf 3408145)) (node (node (lf 10537312397) (lf 918829986595995694) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 9076536757075279380502) (lf 12819292319) (lf 12819292319)) (lf 7852597349) (lf 3490125))) (node (node (node (lf 872488965) (lf 89620801552414) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 1008923970718318676) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296258756) (lf 882806693846089784) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057627309)) (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 6789077433839769534472) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 8781695132953935151192) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 65428660084791)) (node (node (lf 99516339626131) (lf 8264925058224903012382) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 7305649321597894688782) (lf 12416630964) (lf 12416630964)) (lf 8389402717) (lf 3440927)) (node (node (lf 855771350710796430) (lf 138550143057966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 7305658340891777351716) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3375457))) (node (node (node (lf 13221601413) (lf 1008901984982138926) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 972862740790706184) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 118759067680848) (lf 42336231399437) (lf 42336231399437)) (lf 16175194347)) (node (node (lf 918828892453707914) (lf 819754091852234768) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 8560172030501967134728) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038939215151126) (lf 16980549869)) (node (node (lf 118209782210711) (lf 131951999451166) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 7969669061156398088212) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3391789)) (node (node (lf 10773348923200854310916) (lf 138550545711156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 7231952429390097743908) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638257831) (lf 3342697))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1044925283906158628) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 972878680488017976) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1657386792662138960)) (node (node (lf 11745222791) (lf 1080976068271767568) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 6051207673089068548108) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 3293443)) (node (node (lf 5973155849) (lf 8265060173910305767468) (lf 5973155849) (lf 5973155849)) (node (lf 8389107757) (lf 828743700665794580) (lf 8389107757) (lf 8389107757)) (lf 1925349) (lf 3506497)) (node (node (lf 10847144912192639614982) (lf 918844280247222336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 9076680879959936892964) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 3342711)))) (node (node (node (node (lf 1204357) (lf 138549404860432) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 123158724870216) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745161) (lf 9076861023945032040484) (lf 57730333745161) (lf 57730333745161)) (lf 59930162339885)) (node (node (lf 9597722763) (lf 1335380) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 118755510911056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 9002983993249698086980) (lf 53331750363153) (lf 53331750363153)) (lf 68727329415221)) (node (node (lf 14161436819) (lf 109961632350236) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 972854491232206860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1007711) (lf 3358995)) (node (node (lf 14832345229) (lf 7896107279136445759534) (lf 14832345229) (lf 14832345229)) (node (lf 1564831) (lf 891809493309505558) (lf 1564831) (lf 1564831)) (lf 7315693605) (lf 3244369))) (node (node (node (lf 1409392645) (lf 1134996726899245086) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 16107044948) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 1044936280431722552) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127393965)) (node (node (lf 81000833945388945089052676) (lf 10469212176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 738665111048454152) (lf 1482805) (lf 1482805)) (lf 64327135043605) (lf 16577880247)) (node (node (lf 98966516703378) (lf 100066161770526) (lf 98966516703378) (lf 98966516703378)) (node (lf 499739) (lf 8781388847497343172622) (lf 499739) (lf 499739)) (lf 6241820701) (lf 3178789)) (node (node (lf 15033680028) (lf 12080119860) (lf 15033680028) (lf 15033680028)) (node (lf 46734412161093) (lf 8707610890496253411364) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 819754099167117364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 96767426281486) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1044953872617767000) (lf 59928551661581) (lf 59928551661581)) (lf 16175194287)) (node (node (lf 25839664226311) (lf 900819985864507408) (lf 25839664226311) (lf 25839664226311)) (node (lf 103916265447573) (lf 972852292208951304) (lf 103916265447573) (lf 103916265447573)) (lf 119311441748119) (lf 1958079)) (node (node (lf 963870385950048390) (lf 810742495222071340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 7231862348601457147924) (lf 1466523) (lf 1466523)) (lf 1585320401457348696) (lf 3506479)) (node (node (lf 11611185285) (lf 109963377180726) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8560118002699601379364) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 3244399))) (node (node (node (lf 10134610055) (lf 10939433024) (lf 10134610055) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 101166881923128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681671) (lf 1098979471933440056) (lf 16040681671) (lf 16040681671)) (lf 16175194345)) (node (node (lf 44531361898509) (lf 688144) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 6125057699778824273932) (lf 65424633159703) (lf 65424633159703)) (lf 5973401673) (lf 3482023)) (node (node (lf 1261056277933621256) (lf 11543412780) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 1044916484390387732) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3195205)) (node (node (lf 12282290311) (lf 13690830912) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 8707755005684329529380) (lf 40136939708425) (lf 40136939708425)) (lf 1080992019110461640) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 89620667334684) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 1080976068271833164) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 110514274869385) (lf 96768163971110) (lf 110514274869385) (lf 110514274869385)) (lf 132507057873069)) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 630578719991365640) (lf 16174686381) (lf 16174686381)) (node (lf 12396644407632368042000) (lf 1107994367903793222) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 139104664576181)) (node (node (lf 3556941843) (lf 10469670940) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 9002983962463372509196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810635) (lf 3375389)) (node (node (lf 1302559) (lf 1008901980485746734) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 828744800177422358) (lf 175926223028284) (lf 175926223028284)) (lf 15906709733) (lf 3359063))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9298167937122211463254) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1107986675215024184) (lf 5167996939) (lf 5167996939)) (lf 9298240007368015970476)) (node (node (lf 112711552835723) (lf 918828887084204048) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 972874285662797832) (lf 64325255864357) (lf 64325255864357)) (lf 102762974726246480931749908) (lf 1112522164304265398)) (node (node (lf 5838659603) (lf 8265060166213724373022) (lf 5838659603) (lf 5838659603)) (node (lf 516123) (lf 96766553358350) (lf 516123) (lf 516123)) (lf 15101305037) (lf 3309861)) (node (node (lf 319523) (lf 112162266251316) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 891809494249029668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927751) (lf 3195235))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 828743699054944276) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 1108004267401068632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911023)) (node (node (lf 9961448981879765196810) (lf 109955995140112) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702591025301) (lf 1098953083654373384) (lf 134702591025301) (lf 134702591025301)) (lf 135804116164807) (lf 2072801)) (node (node (lf 3825393685) (lf 8264961094718503436332) (lf 3825393685) (lf 3825393685)) (node (lf 4362575925) (lf 8560027921910960783380) (lf 4362575925) (lf 4362575925)) (lf 15101305049) (lf 3424567)) (node (node (lf 99517413499013) (lf 1080963973643927606) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9076626836764408348708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282160193960349040712) (lf 3408241))) (node (node (node (lf 13355901063) (lf 1335360) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 118759067680795) (lf 97318524510351) (lf 97318524510351)) (node (lf 15973564614) (lf 9002983986652628320312) (lf 15973564614) (lf 15973564614)) (lf 16175145137)) (node (node (lf 10035389073414974177288) (lf 16107044880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957911) (lf 7305649320498383061004) (lf 101717107957911) (lf 101717107957911)) (lf 12691792317210438565960) (lf 3211529)) (node (node (lf 1286299) (lf 123156845821996) (lf 1286299) (lf 1286299)) (node (lf 1135011022027194524) (lf 6789140491931134230550) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 1990891) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 14362001472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 972867685371740196) (lf 57730333745223) (lf 57730333745223)) (lf 15906726091) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 774708756708950046) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 972868784883367974) (lf 128107668906181) (lf 128107668906181)) (lf 132507057823949)) (node (node (lf 24740152582155) (lf 15033983072) (lf 24740152582155) (lf 24740152582155)) (node (lf 3557187603) (lf 6789068426640514777096) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 1098997064119550032) (lf 5839151123) (lf 5839151123)) (lf 138554908754100)) (node (node (lf 5704425477) (lf 131951865233436) (lf 5704425477) (lf 5704425477)) (node (lf 3825655861) (lf 6125057700878335901710) (lf 3825655861) (lf 3825655861)) (lf 1663131) (lf 3490077)) (node (node (lf 10551960982613777399822) (lf 117659421818926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1107967979624726550) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3277145))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 138553498501216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1925323) (lf 1044942877501489220) (lf 1925323) (lf 1925323)) (lf 62129856929839)) (node (node (lf 112711552966797) (lf 1135001672419213328) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 7969822176946659196936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426915254295) (lf 14020088513050675347516)) (node (node (lf 100615985488019) (lf 8855401012569777553438) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 6051207677487115059220) (lf 1564861) (lf 1564861)) (lf 14832738461) (lf 3260711)) (node (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1062946280089419812) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3211625))) (node (node (node (lf 4764852231) (lf 12080144436) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 96768030367780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 8560172056890246201400) (lf 121509793800333) (lf 121509793800333)) (lf 62129856946257)) (node (node (lf 10671480971) (lf 963880277192015888) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 6051171644292049518604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108004270019068102) (lf 3162371)) (node (node (lf 5973155863) (lf 11543248940) (lf 5973155863) (lf 5973155863)) (node (lf 4094074925) (lf 882802293920530452) (lf 4094074925) (lf 4094074925)) (lf 876645) (lf 3375425)) (node (node (lf 30239724199943) (lf 123157516910646) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512007) (lf 8560172045895129923620) (lf 13490512007) (lf 13490512007)) (lf 1621357445551800392) (lf 3162487))) (node (node (node (lf 1140924421) (lf 13423108168) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 129754184507500) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 7969885260326791331908) (lf 130855441318030) (lf 130855441318030)) (lf 16443662547)) (node (node (lf 1204243) (lf 7895981168451274506268) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8781388846397831544844) (lf 101717107859607) (lf 101717107859607)) (lf 14564376776) (lf 3162383)) (node (node (lf 1286173) (lf 8264952088618760306734) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 7969732112650693017622) (lf 4362592287) (lf 4362592287)) (lf 1990819) (lf 3293511)) (node (node (lf 15637815463) (lf 918844280784126024) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 1098968476817162276) (lf 57729796874309) (lf 57729796874309)) (lf 1071986469458493610) (lf 89620801110032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745310736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 13422461000) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 9002983975657512042532) (lf 57730333810761) (lf 57730333810761)) (lf 68727060930637)) (node (node (lf 109960357789828) (lf 13690830915) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 972885279906660420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 1107993268392165444) (lf 53331750395921) (lf 53331750395921)) (lf 1108019665060905138)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 828739302619283468) (lf 105015642742935) (lf 105015642742935)) (lf 761883) (lf 3457297)) (node (node (lf 12684861589) (lf 1080959575597252654) (lf 12684861589) (lf 12684861589)) (node (lf 1564855) (lf 747680006884605974) (lf 1564855) (lf 1564855)) (lf 7047258181) (lf 3539277))) (node (node (node (lf 1409359877) (lf 1080953531370700830) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 14362001492) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 891813893100847160) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127590605)) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 675614716265152520) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 9003056061838852423768) (lf 64327403610181) (lf 64327403610181)) (lf 65427854778423)) (node (node (lf 99516339626117) (lf 95668115193886) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 738668409583337486) (lf 516157) (lf 516157)) (lf 6510321693) (lf 3473695)) (node (node (lf 15100797085) (lf 8264961099116549947444) (lf 15100797085) (lf 15100797085)) (node (lf 1663171) (lf 747687703466000420) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3408225))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1044920334828765192) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 127555160834128) (lf 59928820162629) (lf 59928820162629)) (lf 16175194343)) (node (node (lf 918828892453707908) (lf 900818886352863248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573477) (lf 891787498379329544) (lf 134702322573477) (lf 134702322573477)) (lf 103367511432038939215052822) (lf 1139544861982818492)) (node (node (lf 819742003734659206) (lf 138549069316126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 6125057704176870785044) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3457325)) (node (node (lf 10773348927598900822020) (lf 918834384642506806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 7305739405685070168100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577847527) (lf 3359083))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 96768164585510) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 1044936275599687736) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1657386792527921232)) (node (node (lf 11745353871) (lf 13690830864) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 792716007184711692) (lf 31339772698647) (lf 31339772698647)) (lf 53332287348821) (lf 3326211)) (node (node (lf 1261038683465875464) (lf 112161729380396) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107741) (lf 7969822183543728963604) (lf 8389107741) (lf 8389107741)) (lf 1990885) (lf 3522881)) (node (node (lf 12282355879) (lf 13422362688) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 891802891542118436) (lf 44535120453701) (lf 44535120453701)) (lf 16175145189) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 131954818023496) (lf 15637880969) (lf 15637880969)) (node (lf 99135164195684672269221896) (lf 9076870031144286797860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68726792233005)) (node (node (lf 11476770955) (lf 688195) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 127553751547984) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 9003056050843736145988) (lf 62127843385361) (lf 62127843385361)) (lf 64329148440629)) (node (node (lf 7748434236364146507923) (lf 7896125283639350624284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1044912086343876620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 680011) (lf 3391763)) (node (node (lf 14832607389) (lf 109962840309806) (lf 14832607389) (lf 14832607389)) (node (lf 1441187619047702584) (lf 96767090229270) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3375445))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 1135039055815114836) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 1062950678941237304) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9298240007368016167116)) (node (node (lf 81000834017446539126980612) (lf 900806791724777488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 828759097586679816) (lf 29140480991253) (lf 29140480991253)) (lf 102762974726248130400632900) (lf 16577781975)) (node (node (lf 98966046916740) (lf 10603724830) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007677) (lf 9002749776382260445198) (lf 1007677) (lf 1007677)) (lf 8389369933) (lf 3195173)) (node (node (lf 1835166) (lf 1135006070465888308) (lf 1835166) (lf 1835166)) (node (lf 55531042086981) (lf 9002758795676143108132) (lf 55531042086981) (lf 55531042086981)) (lf 7986815079) (lf 3514795))) (node (node (node (lf 1105927) (lf 98966985769012) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 96766955577364) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1062968271127281752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1958123)) (node (node (lf 25840603766799) (lf 918834384642424848) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859493557) (lf 1044909887320621064) (lf 134702859493557) (lf 134702859493557)) (lf 135804250415303) (lf 16577847487)) (node (node (lf 963870386419851398) (lf 8264952087519248678956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 7305649324896429572116) (lf 1400987) (lf 1400987)) (lf 1585320401457348688) (lf 3391797)) (node (node (lf 15369347237) (lf 918834385179476022) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504451858498) (lf 8707691955289546227748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16577781927) (lf 3285391))) (node (node (node (lf 11208351879) (lf 123156241842240) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 107763951951940) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13624729743) (lf 8560262128882793775160) (lf 13624729743) (lf 13624729743)) (lf 16175194289)) (node (node (lf 44531361898505) (lf 138546787287056) (lf 44531361898505) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 792723703766220812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288981) (lf 3514795)) (node (node (lf 237595) (lf 8855401020266358947884) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9002983966861419020308) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 3227973)) (node (node (lf 15503646887) (lf 131948912214080) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 8781541981979301953572) (lf 48933703852103) (lf 48933703852103)) (lf 7449976939) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (node (lf 1044936279761125512) (lf 13690896460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668906183) (lf 972874287676063782) (lf 128107668906183) (lf 128107668906183)) (lf 139104127639757)) (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (node (lf 131953275027628) (lf 792711608869699592) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078722576) (lf 8560262136579375169606) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 139104664461493)) (node (node (lf 5704425491) (lf 8855401011470265925660) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 6051198666989325418510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 3391773)) (node (node (lf 10551816850382935736334) (lf 11677630510) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223028280) (lf 7969822184643240591382) (lf 175926223028280) (lf 175926223028280)) (lf 16443580645) (lf 3408215))) (node (node (node (lf 4630814725) (lf 963864889196724268) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 131955757547606) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679563) (lf 891820490170613828) (lf 1679563) (lf 1679563)) (lf 9298226494919463764140)) (node (node (lf 95118293049477) (lf 94563637493776) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 1044931879700856840) (lf 64324987297813) (lf 64324987297813)) (lf 1761367) (lf 1024123)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 1007679) (lf 972874286065451022) (lf 1007679) (lf 1007679)) (lf 16980386013) (lf 3326245)) (node (node (lf 1351843) (lf 1008905279020630068) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 96768029753380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 828743703551475732) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 1108019660563857524) (lf 130305886871749) (lf 130305886871749)) (lf 1958063)) (node (node (lf 9961448981879765196806) (lf 524304) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 8560262102494514708488) (lf 134702322458773) (lf 134702322458773)) (lf 118211661586583) (lf 1974497)) (node (node (lf 5972877333) (lf 100067101294636) (lf 5972877333) (lf 5972877333)) (node (lf 4362575917) (lf 8781388850795878055956) (lf 4362575917) (lf 4362575917)) (lf 1843421) (lf 3359035)) (node (node (lf 125906229502117) (lf 12214501430) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 7305793448880598712356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1621357445551800420) (lf 3457393))) (node (node (node (lf 13356032135) (lf 548928) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 118759068229720) (lf 131403519221931) (lf 131403519221931)) (node (lf 13557612686) (lf 9003074058645175894072) (lf 13557612686) (lf 13557612686)) (lf 1085498367919587504)) (node (node (lf 1225023080250851340) (lf 1135039055815114768) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802102669491) (lf 738667310071709708) (lf 135802102669491) (lf 135802102669491)) (lf 123709622509769) (lf 3293449)) (node (node (lf 1302683) (lf 9298167914032467279916) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 7231862349700968775702) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3211591)) (node (node (lf 12416508069) (lf 15033172032) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 1044925280483409956) (lf 48933166964745) (lf 48933166964745)) (lf 15906726059) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 819744752982736926) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 9298167931624653324364) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 8560262118987189125158) (lf 119310502109321) (lf 119310502109321)) (lf 132507057823917)) (node (node (lf 42332338626571) (lf 1135030262339436640) (lf 42332338626571) (lf 42332338626571)) (node (lf 12282405043) (lf 666607517010395144) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1108004263508508752) (lf 16309215443) (lf 16309215443)) (lf 134706416615604)) (node (node (lf 5704687637) (lf 138548935098396) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 792723703900438542) (lf 4362543159) (lf 4362543159)) (lf 120960373571738) (lf 3522845)) (node (node (lf 10671546511) (lf 123156980039726) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 792724804888477732) (lf 614467) (lf 614467)) (lf 15906676933) (lf 3359067))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 138554572243056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663115) (lf 108863462965318) (lf 1663115) (lf 1663115)) (lf 62129856897071)) (node (node (lf 774704907278172292) (lf 810743593928343568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740197) (lf 7305793433487435923464) (lf 101716973740197) (lf 101716973740197)) (lf 65426780905495) (lf 14020088513050675216444)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 792716007721582612) (lf 1548467) (lf 1548467)) (lf 16980353181) (lf 3309863)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1071953479344177188) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 3228009))) (node (node (node (lf 2617434119) (lf 1135006070465912884) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 828752501791981604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 891813886658396216) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913489)) (node (node (lf 11745222795) (lf 1080973869248479248) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 792711609138135052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 972895731106496662) (lf 3187075)) (node (node (lf 3825377289) (lf 8265042159511796252716) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 891809493175287828) (lf 4094074909) (lf 4094074909)) (lf 942181) (lf 3408193)) (node (node (lf 56628540203047) (lf 9298167919530025418806) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 8707745998485074772004) (lf 15503909063) (lf 15503909063)) (lf 1621357445551784008) (lf 3252619))) (node (node (node (lf 4899086345) (lf 112163272949836) (lf 4899086345) (lf 4899086345)) (node (lf 131403384971407) (lf 130853696135278) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 8560181070686570725444) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 9076536751577721241612) (lf 135802102669479) (lf 135802102669479)) (lf 123159866687688) (lf 3211535)) (node (node (lf 10478020865789331144716) (lf 98967723868206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 8560027923010472411158) (lf 4228309023) (lf 4228309023)) (lf 8929278100447367282850) (lf 3342663)) (node (node (lf 12416508041) (lf 8265060189303468556360) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 1107975676206120996) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 10939269136))))))
set_option maxRecDepth 524288 in
private def p22600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36dc5a84dbf9b7e1d02690c3a50b82105c6904da79b4e2f226f8c5b507a537be0c28041018136466c887409bdb09d412480930465377602a82e903ca1ce43f486f31bba0202184c4570a3d0c16182830906a137ae3ad87e48f6b1fac3da85608fbb1fa43ee4de985aa1a7a6f3c7771aa135562dd8d549bcb1b1431c4de3882617b26f0c39b00560ee26efc5951bad37766de8d8e9bb712dc6ecc2e50299375e33885ec9bab364c3174dc18cf61b1434c4d9597ee36546e08dd11791374e2cc83c89ba3082c5db4dcf89b62dea6e0cdc11b1d371611783509b83170c1d2841707c613442678b7b17fe014c6e286f70f461cfc6e08ba71b9b06d42dd82ed03c937062e183a5082e0f8c2688b7b02b208045e44d9597ee2f9c6ca8dc117ed372e0da85bd03c937066e08dc7174d37263f887a70a95371e0fe8bb69b83015c6de8dc1010137160408dbd804600ac5ec83a30b3210741e44dbb833e2c9a6cacbf51b7a2f9c6dd8ba700ae37046ca4dc38efa36940f14dc18df236fe3ad877f1aa136ee1008dba9b7b056c5bd4dbb97ea36e60b28bc89b6f061402080c69b6b0e742dc84b907a936ce2ac84fa84a3094412383509b63156428044ff8ab213fa6d7c16116a136b609d83d49b5701d46d34da9885214026d3c15916f536963d1873e9b4735843b54da19b0a1b245ff4d9f84a6117c0614d959b2a02026cec5830bb51336266851e9b2f365c2ed4d9b8bb636661e98d979a7e1eea6cac02716a2040c6c18023030a04aa6c9c5750d3136463ad877f07a5363e0b28bf487a30e741e84d45874a10546a24d8d8cf6168c2bf4d8b89520ee26c4c50107b213ea6c3c5a31a8d356602081851ab1361617682e29b0700a40128af69b0316e425f83d49aff1e8c37b43158b9a01ac1f1431386260d1418a4d7d8072356a171c1b505c535ee0da82e903ca353c2ee4d798e7635de3ef8700935f13441f14953801a00240a342e38b66017c0f242df85c60cfc16f494d87b213720a7c14f135e0d944a6414f86b60d541ab89528297053c009814a8d430df42a185048d3b10dc23b46398d42159c34e46358c72159431a4d758d6e14bc0548d2d0c1e09043fac7f50e8f1f643a3409588f611d404a80e88e931da43a44d738b62176a6b8c21f04e135be04680be9adb04f408482e106490bee17d82f706a135ae1c1830c9ad3040c0a44d678b3e117c31c4d6598ce31ac32d8c689ac7167c6744d618fd21dd41e941c5836600bc11c81c49abf040c0974d5d811a03a26adc08d01851f9e0dc81f58b9e07d23aac7e70ea9169e1d185a70795356604680c09aaf0b040944229837608a40104d4b80ae352a6aac2e903c9354e00a857e9aa316f41e9c39d07a51f6e39987cf0fb51cbe024812a8deb020439787eb0de9353e3b387ba9a9b34fc3c44d4b873a0f4c04087750fd21bca6a4c4af0fe61e4e3f387929a8f0e8c20f8d45807e0f226a1c57f0d02147a0e4c1b319e207226a0c37b07210ede1cd83b6879f0e741e74d3f8fd21dd269ec5170a3a118a69dc1b303891af635b86bc9a73019c0434d378d6e0d8435e4d358736161c1fe83b69a6719f428f4d318b0e10042ed40c7820604aa062c0c50016031a282c5050a9934be0b8837f026e066a68dc37b1a3534b61b2860f0d8134ae1ad85250a82153c282c39508ab1eb43d7876488a311442828454997714bc3038cba8dd71314098c6eb0e4904b60b7854d09560602002c12d001a04c2000c0050002112405646e380920f12370c0070dc61b82048c01901220534694c4d90a3d1c4e3f387129a4f0e2c3684d258b320f0a691c5890389348626783e29a3f1aa42af85da9a3b0a9c1a84d1b86b60e5268cc049025d345e3f487ba9a2b040c0a64d13874606dc02580209a23167c22d83ca9a1f342c3de47718f461dc2686c19f028e00640744d0b8fd61cba684c67b0d691cde08283508dd3011c16b812e84f31ba439b409982f60262139c27904e60d423cec7cf0f3933e629a843708c51c8667c87209a0f07d42e585cf0da134160dc81f49a0704240a34d018206051a67fc227051e0a2267ec65719f7039c1444cf98ff61e9267bc1b90ba207d237dc7df0df51c463e7871099eb19ec34c4cf38fd61db23cac7fb0f291d163f887448f331b4c4fd46eb8dd61e62678c7710f461cd2677c53b08d133b62ed8ceb8eda1fac3de4ce98be618c23a8c7510fce1fca673c22705091f5e38e87f68ddb1bb43eb4ccd86c63332672c34b0519338e0dd81bd06a13386113825e99bf10ec28f4cdd86e218b43634cbd8d6e32f265fc379197d336e376870701ed33663af87178fe21c5a66bccc507211c263b280f70ddf1bbc3844cd583960da412c4cd3857a1d7c3a7c7f10e9d33461d383a90a3d333e24d84c48fab1f543334ccd8a6618243604ccb853e3326113836906a1331e0b78533030133163f7875e9987129428f4cc186d2072c1304cbf85360bca65ec5330d7d1ece39687678fd21ce2378c6f10ecd1b7e36f87b30ac11f4e13887d30e971fec3a54cbb8cc61b043eac7d50fdf1fc43f74cb982e20df41ca819d196f1d7465ac7fb0e411ca63d7872899670da412d4cb186f632be1ac816f072a02943b281830e3b1bbc38e43998e2e1fc4382439787320c9c1cb4553887211822a8c5530a061542656c31f06f20e5a655c43d08e9) (q (ReplayFast.packedGroup 6 0x351e1c481ae9a3f06d41ce87390eea07946ed83d499870c2c0a64aad807634e2531c43b08cd28260fd8bb68fcb013c3f585810b0e351a3c8c43708cd1cf603280868def00d46988ceb1a2113e66aa83c99a9e176a184c43708e9013e55687eb009e10145ec83a3081a2fd41fc8be707ca2edc53183090dee012437183c90ace158c2d18bfd09f212dc26784d117fe2dec2d787e50cf21aa43f087cf0e7a0b8c6d044f9998613e237bcaad0fd6013c2068bf507f22f9c1f286f709a213fa37bce1515590c2655687eb009e10145ec83a3081a2fd41fc8be707ca0c2402483c90ac6369c5bd84d11ba10c267008aac848f1fc43c8404f955a355c5d380550fd6355c5d385b314120e9402784b7048e2fd45568dff16a237a45bd84d709b601d45ff8d1f05ca34046c18bd90dee0c226c1c7eb1a621bde3e187a30dee38926abcdc31b7134461cd85871b15282602784b7048e2fd455687eb0ba62f9c216839d0b62015c1ea877d0f461f0c0b08b511ae634c42c08bd90f8b0e8c6d5430980921fac53185db1b3a16045fc83cb1a220c22027c24717ea2edc55687eb1b7237c40278bff0b5e355c0818a0900ea07e468a8ba705ca06d402a81e50e821d6c3e28e0694131fac0278bff048e2fd42e98be7085a12e45044d57955a091c6d78bf4809f37c46dc8bb7155a298c1808dff16a2040c68a814b00220024027807500da06845f38b271c3e360c0c28d571c37094405f4dff848e2fd40b08aac9be337a45bd4ded99b20e3a6f4c24717ea056c5564de3873a37a26dcc24717ea36e45564db39a66147c08584a49acf094c6b34247976e2ab43f582471b6612dc26784d117fe2dec029815917921f9468f8da08fcb0bb46d047e38b5e1f921dcc39b07711b2e0da81e4859f06d42d98dfe848f2ab45f380570fc61fac2d8839d1b6612dc1ea87750fd21bcc3be87a30f861cfc5db8a630d96373c5fe81f9174e06d40f281e305ca099419282cf058615640d7819f03422c9c1a8826b1b06091c5fd866f052d1b2e5568be700ae1f8c5db8b7b0d962ffc6c08da183f22e9a365cb7b155a2f9c02b87e30fd616c41ce8db3096e0f543be87a30f861cfc5db8a631b862e9c0da81e505ca054c5a8832505aa0b041668bfd0b0a17646d08bfb0d96365432d8ce306a22c9c5fc85f71bd9370e0fc8bb69b770db41a84d95836a37c41358dc28fc72f2455680570fd616c41ce85d3042e378c25b83d50efa1dd43d187e90f861f8c3798d9516f6134c0398bff02be35cc5a8855f0d5236dc1728d831b75378e3f585d3042e2f2455680571bc601cc70d875b0df2057c5a88d691c4b067c5938db71b072bdc6c18e2381d602020fac07303720c2c0fa4e218b3a370270fc6f90eb6386e3bf87eb1c2716c41e94d1f8b6606d40f287410eb61f963e287e51a3d15762ae85d89c1306140944e079a62176c5ec858517fa0b5468c40df81be00826fac45f0c5d37a625d83d49ba301d41f14cc38a6a0f8c0098437198537266e487909b9f16146b94d8f8cf6168c6f44bf78cae349a4d7c075135d1fae5fb8dd10fd534861d2807509b60f8a3f5cbc90fd634840358d8f17ea058c70d803b16a1363e5fb87eb1a4201ac4d78b7b1b1e0f947038bc89b5701241e44d2197922ab43f58dab1bea2e9c5e48aad17ee1fac2e183a51b1e0f941f184b71b9e387c5fe8e0917fe34845fa840317b2384c6ee4e0980aa16ec7044e1f8fd6363c1f28bf70b8637d42cb85ed1c2719d41084df597ee080c5568bf70fd601dc6fa8bc88fd71fac5db4dd382fa06a23f5c7eb155a08345fb47eb9c26002400b8be71b1e0f945fb83ed1ba62f623e4c7eb0f91387621b851e8dfb1fa437e47cd8fbe1f3270acb5102a62dea709cbe71c26385270dcd8f1c330f940434e159b1e0f945fa83e917b20fdc70a8aac9c0338045e44e17833e052270ac03f010d384e6c78e1187ca36c2700c15f16a11d5e3fd87570675378e5bd8da7979236560ac8aac9b1f2fdc6ca8d8f1ba201ac55680751b4d37762e18de29a8f351c5ec4d8f97ee363c6ca4dbd86d20b826c7cdd11c022f245f38aad1b1e2f2402780091b4e01cc0368ba7164e057c5a88dbd01d636dc57b4dbd8b7a06d46de80811bba1bdc5ff87a309a61cfc6e580c709f60b940d3814a9c1f16542f986690c6538361738dca9b7736ec6804dbf80c6040c6df814c9c0f381c0434e0b8076021a704cd550cf237ae3548deb0e81381e01d815516a138162af86a89b6b018c6da4d959b2a2ab47008bf69c070e8c1e44e01841a2eda6f3c51909b91db63b687eb00c6379a6e3c039010d36565fb8dc71b2937fe17381e49bf70e8c0228dfa9bfb0b3416083509b6b36d46d28d549bf310dc23c4d55836a35526e7c2e905ce373c5ff4df582b205945bd89af17e9371e6e38be7176e37d44d78bf502ca37e26facb7b02b237e26f9c185035126be2e183a5135d15562aa8500935f105c4d74dc79bea2ffc02b8dc7174e36045bd81b50b7237cc57b80eb164e35443be87a30e7e372c0f182e504ca34326c0c39d05da36046e58da59b4a1df26f9cbb71be637e26dfc2e51b7e372a6fdc45f078d117622e84590a3d37e61058bc89bc716646f14df7833e052a6facbb704162f246c78bb704162f240ac815f16f62d442698df31ad22bdc0cf80eb164d37ce0ac815f16f6) (ReplayFast.packedGroup 6 0x330a6c0cbc516962f343808bca9af70a840874d798cda17b26bacbb907de2ed2691c5b100ba00c46d18cbe970b2dfc5ba8b77170a2dc42c3805b09f12ede2c384f88bbf2edc0358b511a462f6c1fe8c008bbb177c2ad85dc9adb167c3c84d5780d62d426a7c43b013134e6530851e9a4b0b9c1748b84999b11241db40d381a6080c1068d3900ce00340a682e5199a2d4401c803f009e2ed46618b1d19ba236c34e88d8999b019c0698b511a7200fc02784ff176d231e0768aee81a734e401c803f00460034033804f029a0b9406988c716562c9456e8b23197e1dac3b3858d163a32f60fd8b1e918f034c02780671a7200fc01c800d029206540a682e5197a00ec4638cc319ba1a746664cdd81da2bbc0fd8aec999b019c1728cbd1986017446c88db03f62eec2d883d30ef235dc068808b15dd236e57684491745231e0118beb15ea2f5c5a780ed0116112465f876f0df602b408d88da81a7013c0338d39007e00e40068149032a05341728cbd070a008c1f1873916f617242d58479086e034c5958add165a2c8c32f8cbf19d633b2069c06705ca32f406980ed15f62bb457e8af300b61b2c32f8d4f19d9034e03382e5197a23644638ccd0412034a666cbc508922bc2463c319061e0a7c463832111a932f666e8d2501da022c6668cbd17d60ff45eb4ccd87c62dec2d58ccd00b61b2c6a8c73b1a5b35dc0684d2595f60ff45794d23880e0fec5ee4d11973e34446618b491a430b9468a4d1181b20e7458f8b9f15de06d43f58cc3011600b43bf82e50dce03f40a64d0d996a066a069cb1f173e2efc577805b01a5341e081802119ef10fc23c4ced8b0e17622e4c5c907c5337659583fd164533365d583fd1745330e3f58da50b1932fe2248d34997b0fc41f38bdc9977167c1e34bff82c62d525fdc16316912fd65f48163169d2f9e28c847697b316647014bc9889200c42c38ced1a69034e045826b01a635e40f14ba7974e2fa41f88c00976f2edc5f483e717b52ede1fd83ef17ad2e9e20383ef17d52dee2e883e296a3170c1f14b27820635b2048c011012104b6293812c95ef33446d947fb8b6635ea3f8c6b719751fa60208d8489f316cc27c47e18b6a36523efc3651ae9169e02585a68fb301b468647cf8372341a3e3c07319851ee61fa8dce8f6f0e8c6c647af80c636023d6c0631c191e8e0d98d2283031adc696416f82de06020cbc171032d06760b8819c8d871adc36141c78366071a0c1c16f030505fe0b7817e87670e6c1d943b587360ed21ddc39b07751e8618d8cbe833705c40cd419982e206621eac39d07a9078e0da81e283c306d40f0479f8d6e333235fc6b70d7d0f5e1ce83d68d831adc360476988023442395c7690e551c7e3b4871e8e171da438547858f5e1eb23adc7af0f091b9e3ad86e68df31d6c37c46e58f461b923bec7a30ef91e063ec87808e0f1f64383470d8fe21c3219dc7f106751b763f886dc8f071fc43c145f18ff617c2288c7fb0a2104063fd81008ea71fec3a9478d8f9e1f823acc7df0f19001e3f480068be31f1c2f845618f721582387c7b70ac114463cf85108e1b1e84288433b8eb20cea080c70d02011b763878100800f1b7400346e58dca001a373c6e7000d28262ba86308b1b018c6e54315874a0c520e2c58d03891fae0318d508dc70e8c37144a587463492087c179021d08ce0dd8232832705d40c941d9836e07621e2c3a307890f2e1d183ca87c70e941f142ab837a0aaa1d4c3a9094906960bb81a48eeb0d9c65e43c787460f1a1e1c3a307851ce62e68d208def01dc67b42638a76337206cc05d00c62c72027c04f17ce1dd40318d56809f013c50480d883cb062406340d98fd6013c06c841517b210645fa83e5174e16cc13186f71a622d443dd81030fd21ce43f585b3036a013c131806707b22dec0a481e5033e016c59340d981b22edc5e440d9974e0e94027826300ce2bdc18a83e317fe17245fd80d9164e021c0068e1695ef098c2688bf50fd62e9c2d9804f00ce021c01f803b17b22d44380c4010ded0366027826300ce016c1358d550e761f7c3808087001a00e40a48af7032a036268fc4db0b9a0c0468443c98b6606d41e481e496f7013c20a8bd908322fd41f283d90fd616cc172804f04c6019c0a681030dee2d42131c04f16f6360c0348da1179205545a88e0b1b422f245bd815d17ea013c20c8d1f00c22f9a12ec25d0682098a6d3c51508f1368602781ff1b07013c6c18da0976f2edc104804e9b432dec5d3805f1a3e2fd45bd815d1791095e12b83509a2300d46884d85830a04a400c80be9a3f013c3ba84191b61345e2d783c91b092ff620c83a5099e0c525fcc5f30c5d1f960ca81ae8eeb013c3f28bf5176e1dd45a8816304122f223bac04f0eea2dec03387eb17ce1f945fa83f51aae16c401d81031a2e16145fe812f05aa2f246da8d1f17fe1fa43dd8bf89b3706840a34d178eea2dec081804f00ce1fac5f387e517ea0fd46ab85b11a3e345c6b940d9811603623bac7eb17ce1f945fa83f51aae055c0ae87751b022d445e485850b0e2ffc5fe8d8f17b1362e2cf8dfa9b0708245db4775836a16c41ce8d730f761fa439c87751b5a0792665c38319951f9670887eb0fca2f9c2d88d9a9987040c6614d57974e282402747418eb61d025fcc7eb07ea16c46b98dcf1b3a16045fe8dc117f1))) (q (ReplayFast.packedGroup 6 0xf9416782e70e7e1df43f5815d01b210642ef8bd681b3177c5ed408b80b208241f28415083e022c5e38bcb0f5e1fac3f08cc317aa34fc5e882e50b8e1eec3dc8d0917a5022e02c82cf0e7e1df43f58d948003034c04183e5009e00045258b19163a2cac2d9808b164a03640898add19860b940a6814b021236446cc81e30bba0994174411381162c941f2811316461db43e6411384122c840458b2507ca107c59481130f7634fc3f541139b6a2cc42ee865f0d922cb2045c5b3083210545948b230e0234c458b87bd19e61f346db8adc8003082406983e5009e00045bf8b7116ea16cc045855d07ca2de466186c91a49022e5bf8b710b66082452c808507ca106420a8b7d170a2ddc3808d31167a1ef4679855d0f9a11b4572802d805a0344045851e81a31a041d4408b832204aa016c019020e041428f8191017e1b3c12840018412034c041808507ca0004016808b01a2044c5d28ba300ba06862d883d30b0e365a089c04f174e044c5e38bc50fd6161c66187771a7e0b9467987bb029a33b400c81030cc22d2c5e7803504a61162089c05b0342053417281130d95068602d81790212044c36581e31aaa0b94132826b0342052a22cc3b70882030a0d0c1a10fd634fc3dd82e919da2f943648be085d319641c68251052d06865f986c917dd044e39f87670efa1eec3f58bd70b0e176a045c02d0002034c041808507ca022c068ca6517d62eac66182e5029a052c00c81090d3a030c1c6825081170824041808507ca013c0458bc7174216c43f58cc31a7e0b943dd814d0032367c0568bce8117107c1f2808b174a2ea402e85b107a634fc3dd87b90bba36745d7865901a22eb2045cba7011502b62c186610bb1022e04183e501160b94056814c8117016c1e486cb0116161439f87670efa1eec3f585dd17e21964068c6c51acd02b602d808507ca00640bc81090216367c04582e505d2052c05687eb0fc234fc3dd8d9d181a1b2460540ad8342094405f80c3031a116469c408b80b60f2436585830e7e2fb43be87ea805b000410480d3010602141f28419082a00b45d08bcd178a016c2c380310206053417283c880632f342d98d80805b013c0168c0102c636dc5aa402d805a2ea40b18db7168d00b602d85b3005a2f6c2c385df05ca05342ed801902061ef40458b5319e600d469a402d8b66016c0b1802d0bbe00c4698402d805a34845a6408b8882111c0618253180500c617287bb029a052c3b3801902f20424081810b03c609ac5ab846d0a3e06840c68e1a805b0f24016858517c500b62d983c90d9616042c1876717be1eec12985dd0cb2197c5f085f30d8a18c2000c20901a6020c1f2804f000202b408980d1011600b45d28d23174500b60da802d00620e6c5eb408b95ea2bb4579805d0fc2161c57e84f90d922bfa018c08b00b62e9c0168bd7006213fa068c3e5015a020c042841f01a2058c2ad8af515da36fc570455b81da022c2ad8ba5168e01742d883d31ad21de40ca8d2c8ab7016c0168a6117ea040c0a682e5079216042c2858317e22fb40f283cb08ae2bda089cbc7174200b457840d197d22ea40168af8815b2fac5d58afb005b016c04580ed0fd6330c3bc82e51aee052c0ca80d080030824069808307ca013c20c84150b9200040818d69029a065417288af005a03b43fd8cdc805b00b45d58afb00b6022c01880d10dfe35dc679873b076e156c365402d805a2334576402d811600c43e6876f0df61d64056817d0362151c24a4001800223545d08bcd169616cc380400187362ea45a98af9180206d402d802d01da022c3e6876b0ede001c37d8113000123560b18b4715c22d542d98bc88b932f145ed8163169a040c6b4814d032a0b942e448cd80b6177a457c8db08921fee02d8afb0bbf161c1e445c997ba2e8c579805b0b661b2c076808b1aa113fe3e6876b0ece001c36580fd1bb1034e27f8cbd09fe080c02780d30bbe13fc2e4805900d22dec0ff81fb176a2ec40ae8bbb177216c46e383d315de1ddc69f8cf30f761f345d98d87178216142ed47cd806232fa2e4c1fb16e513fe2e485df01a61f3410787fb16e622bc5d0815d09fd22be6c18bb08ff7355c5da47cd841a17263e68b1f0f9a2cac06985df009e2c6458e85c9164a08246c18b208b93017c03583150b922cc4596865f0ff6082459047cd915e177c06987cd16e601645dd8bb5173e1f8466187eb0f5e2efc1728d3f17861eec2e38d0917821ee427fc4ff17711f3645785df01a6233410485df01a6013c3e688dd0072021c00887cd11aa24c44c6c38d034924c6498813b035206144c68cc31b422e824c6cb4f178d235609c80cf11aa263246ec0ed19ba2bd46c18af091ab0a3c34e80c2919b08240278b7916fe2dc45ba87eb0b62330c69f87bb119a03b45728d731b3a161c5c08d8b16ed233618f88d4915f01ac1f185ab0b92177c069804f0aba22bc03585c907c616ac2ae8059062a0c4c6e38087007e23340768cdd15f62bcc57f8bb715e1233646e813b119922be104806b010e00e446387cd91ba04ec09c88cd115e190e1c281a48abb2dfc5b88b8300b609ac32f81e30e761d9c3e687bb0aba190a5a7c155169d36860aa8b469aeb00fc2cc83c68bbf13fc2ef4ba78b6616f45f545df809e177c5d3820d1ae936560ae8be88bbf177c6c6c03f1b0b01ac0434d8385ce) (q (ReplayFast.packedGroup 6 0x29bc234804b14ba08e401f8a410046071439887350df635fc5e38a7b14e6112c078840b015e000c0404bc98cb6175a5e3c41d0a3a145c23384a4978b26bc0a98a5a88d30124528803f178a290212fca4914fa204c2c5844d04be08e452e803d008e29045288469178b058453b4469807a29040118469076e1dac3b3804714a200f4520817902ee054c0af8a5b14d6254c0a481f705ca1344533858d14e111a61ff8a7284bf145c28e83ab08d2292453e844d06860d3c12f89668fa31df43e84bb7874a11f241ac17b02ee03a2419c0e91499204e1a1834f04be147428b8a7d1492204c2338a5d047220cc2258a729027292453e8343069e097c28e817902ea145c0bd81b71a2600842348a6f089a20d440980a510012ebe1f28d60975b17ac2144bab86fa0e4a419c17902f620cc41a8020975310542098214974f0fb46a541998272066230ec0ab0305184e309861d0afd2bfe2928afe974b0de4177875587261d543b04283837606e41414ba3827e050c0104ba18a0213825c2c2d705152e0e116828897031a5434b857e96ff149c5bb4b7d8aa203dc385c70b0f611c8605c819284871c842a6423f84860cac11f4b79819211f25bbc363014a060a5bacc83159e0fb46494549893613a4259434786ae2cf2145c5a503b10a1e1458347050d0606291854903010c4e0f383128e870a240fc828c84db1d0c3a5826c96e3087c3ef4b578942043a596c74b0e851fce59687f296ab30bc3628c3296a710fc04c4b4f8a5e1b023a6c2fd00e63402394c7290e992d3639c847a968f16942d086c6967b087c12046c38c1e14bc3614b318a5e0602597c11109612cb63c984b2965707cc6b54b298dca1c3a592c6ad0d622c8e30f86150afd2c862448662963b0d8434886be9633072c16c4b178b3e380a0f6c1ed06192bfe1c88afd998a1b023a8c3610ea21afa57dc1cb05b52be61ef857e8a931fdc3c2854895eb04640b747518ea20af2579c34b04b52bc6285845295db283c2788a2c95cb04ec179475b8eb61fda570c1e705052b76383872694cb106c6ab41e38b7a078a530c69f0d320a7c6dd455d80de15723b6c4890ed9297e15681c68edb1db41db467f86a219fc1554a59808a0f12525c5a3079524c611983508bf317e411948eb820e0ea246ec5750aca1a7a028c02500a2388a46dc4d108222dea264c4c90a3d2356237851e919b0ad42c881c6915f164c66647fb8b6a00940788d4a8fd710e42fe47af833e37ca3b7c26501d11cee0228bd88dff0da467046fd806e164c37e82b30ee609e40e346fd89520ee2367c4bb07de0f5232fc5bf1af1177e01e80868ba300dc2c485d90f7a33cc68583b71a76110411a8d7c88d716cc0f1446588ca1454235455d8502172c682445f804204f407440d989461a0c087402d80c2378a000c02d197a0002016c001040600b2069c24f015b17dc2ae402d8d9e034c1f2802d015a107c06c8bba8343153438687a681b301740d08bb2815b1b3c016805d009e0f3406983e5084a00fc06c88c7177616c41e98d3f0f7602b45de859f0833117c1e540d98d9e03645dd41e58206346206cc6cf1772013c016805d01a60f942d883d31a7e1eec36785dd01b212e447840d78cbe2efa016c0d3005a106400081fb176900b600081ff0d9e00b45da40d5845e15fa016c0d3010a000403484150d9e2ee427f83a50372013c01688c717762ecc06a80d7178616bc3808db7169103566838bbf169216b4380402d8ba20e94027802d08da035c06a8a65179a2f745ff81e51812129c47641e583ca2bda06ac0d517662f0c2d78d310f7a33cc3e685d59b6e2bba06bc65703e903562ea86ff0b5e2f0a016c1b91a0e177c027873b1a0a05340a5826507120a2400c8195044e11e421b80c3176600b43b586fd01ae000c06a473b8616175437f85ad0b5e303a37fc701169117562ea8bc48d9f07ec00045df97fe2f322eac163169917262fc855d811e08ca2adcceb0ba913fe5b9815d176113e62a381ae88b310dc23042e9870e0d42173c4eb09de23aa167c17d0361044e17a814c805b1da43e68ae08003034c1f280830002108c20d820d041e2e7c5da8bb91762360c6618b7305ca05340818bfa800300045dd80d3000200b41f28113163e2e7c02c8bb50f5e1f84045411387ca106420a8b1f173e01642d98bb91766161c6988d170f762f0c3b381e304d61b245df402d81a6000401640d98cbe022e5df86c9178500b6109808307ca00b458f8b73173e016c2d98bb50fd61f846888d3f177e1eec2ee85db1b3a19642c085850b0e2ef45e08bb30be61b146fa402d810602141f28419082a00b458c8b1d16522c8c2d98701162e040c68a8323025d00b65cf8bb9176616cc02d85870e020f241728b731a2a2d22000c0d307ca0824000802d17562f346c18beb04122f3420c815d180100c60c28004805b000410480d307ca00b458e8b2100be16cc16782e70e7e1df41e483e50b0a161c5978b231b0e10545948de3164900b6000820901a6013c0168ba1011616c40188ba4811708245d0808b1746161c02c83e50bb61eec69f80d907a62e9206cc209174200c620c80308117107c018c15d175100b604580d904122f142c38a5f0b66016404283e50bb6345c3de87bb17aa33cc3b38d3f0f9a078c3f58af104d62f1c5e88419006211b401640d980b2) (ReplayFast.packedGroup 6 0x11d41ed83d90f22147c3b7838d0da21a0435a4beb86b60c641cb875f0e8a2faa5f7c51908e910ee1b58175053e2fba21cc439087608ca5fac5cd0d5e13ec2164bf3871a06ba048c0c31ab602440d24bf192ea2b8448d45179a4e147c2e6868109aa1ad2159c5170a3a0acc2334bef87161ac435680d497db011421740d599c603541a842f185320d2c17881db05192fae4cf8975143a087c3234be386f62f8a5f4c97515fe28725eeccd9072d2c963248387164a1b425e8c9f717ba18945e84be58542049471082e097a317fc1ad8319072e1d7c3f78bd097c70de44c04be185460d425eec29517b92f7e2b385630d692f7632485eb0ced2f6e1a88ce3045615fa029c3a700a507860f08d2e97af33441144bd5803205325e9c06513192f46360852b0a5e284a5e7c09304652f3615f8350978f0e343684bc58a5618243604ba98caa15fa5c2c6ad0afd191e30786468fd708ac3f54b7b8c9617ac1498676969f15140ce4b1d8c76198a57fc35b16621f7c3fc83330de20e5257dc38506a12bd618c83968fab181c24487d515e7181c5a74ae18a662dda56ec79f0a661f5c5bb42c5858a0982323c0a90481191632286470afd29361ec84e091930c7c1c7476d891e1db236ec35b15fd1b3e21b8a4c8d73150446440af8b0a02ba1d1c599074506662a2819882e70d7c57a411386d22bea030c0610d9d04260848112820305cc08045f18d7217c230ec1730db914c6147861c86c70d8c298418386ce060a541c5350f21078e03181e2950314ac58e46c386ca1b0a46dc07511b529fe66b8d368e9b168c3a64a7d884235d203bc07716f529ee0ba83730d8e189c30b851f093e15fa30ec38b0caa07ac673454f8a4612142a745318a62187253bc52b02360d9c0b74a7183ce35aa537c357071d29ae2968b768f6714c43d94a678712039c0d24a5b88ea147c528c5cd09aa0f8a526cd6d08c5190e0a286428dd71bac0cd4a49833a2b7407c4a418a8a04e40cd49af89d61542464c4e7199d22be1c18ae090ff0d2c19f81cb04b521ee1b48af305b5060e29981829067122407b4813826e065a400c1830ff71c7c3fc86c08fc701bc3f3476f8ede11e23f0c049162d1ece05381828edf357403884748ed3115c22d851e88d70154235474d80920f2a398c5991a891bee0338d148deb16746ea46f3840a0b722d5c593006e16aa32fc0630fc1171601b85931a75005e00b8d528b570edc6788d3a8833167c02284188a37047c0e344698d660c5a1e4c7b31a750e8e209865e8693164c01b86f51a750ace28e81750a2e05ec06280bf008a118212fc53306ce1b020f0ccb7072507163a38762835b05d40a8c1770351014e1d28474809700fc58b402f82ea05dc0d6402d808e2e12001c02d009629ac01780030096014c02dc1b70372084a029c00314f600b40258a6b0692014c272817902f600841d183a5084a000c53d802d009629ac1a4808700a700fc01e803b14de297437e8a50809700b40018a7b02f205dc0298149028e0b9417e830114ce2a0c02d82b300960f2405780550f7a2904679815080b7146c27284dd074a2a0c2d984b702f205ec0bb8349004206dc52e858907921f8c02d8741149a1dbc0f04053805a296c0e2805304bd0d262038a72838b071401642b3881a1004520803f14dd071652d81c50076097e0ab8a50838b296c0ad8a4082a300fc01d8a6f0ed22942025c5870b1229bc0258a5c815f16bc2ed402d805a29da029c17902ea04aa016c17502ee15640d640039492000c28e81790a2e05ec029802d00420e8c1d28a6f14e229cc231844907ce21ec0578a77084629040788800815f0e8c53785770b2a19c431786c51502129c43f402f82ca2902016c02d14ee0d0c1a781b704b215e402980030b2a147428b802f08c619c4319402f883a380a016ca49036e29740178343069e09642bc81b900a6000c2ca80af07ca17ac3198a731a7a2ea42108a711482015c01680f10de60202057c1b706860d3c12c85790b2a19c43198e031a7900b60dc8a6700c616f40bc81770ece34fc01683d514b612dc0a882e50b19014e05780030b2a14741a783430a2e071433485f300a6290401e825908d1014e0e280030b2a17cc3348053015e01e453b8a6f149229cc69e82b30df507160298a77015e29bc52481c5148229cc12f82b381e2100c0118177008e297445787730df202040b2815b00aa29ac52d874d14cd097e0b08a50838b02bc537803b007a097c5244053815e29bc0118a49069e0d2402985ab0b7e17142e1828514e20714520803d0076097e5398d3d08920aca0e2c1c5174d014e0578a6f0046000c524834f0686097c01d80471482096452e873114fe29cc07883ff0ff622bc5388773135e1be452d805301011cc62ca851d0a2e19a42f9846988c618ca12fc0af0006165423486690be6097c2118d3d0df701340e6863288d329440578a6f149229fc234803d148229cc1ff87fb178a29c2234c0af0006165402684230bda19c400142b394ba29441a7834306920d340bd81770406083c1428a6b05b203a41598a4d01da2322057c0030b2a00fc0248469083a02bc6eb425f8b2a19a42f640af94a229040bb85ab0b8a170c5338a7100aa054c52d80af096e254c172858d0e7e1df41eb41c582f605dc0758832815f05e40bb81488007204c53e8a4904be)))) (q (q (ReplayFast.packedGroup 6 0x2f45f581af19820b541648127024a0e340dd8cd114c21f3c6ec4251840e1a5c34a81b10a7e05d40e583690d76170418c832305aa0b0c0c981af013627dc1c687cf19c6302c1288cd10afe0e5c3b187071476287424480fb00f201fc10a85e3141917066ed85c094c30e140f6822914c1376e10381b10a7e05d41b4838719c633446ed45c1840e1b144fb82071a461aec0d8853f02ea0e5c3b186ed19a21a5c34a817503960da40d7838d0f9e338c6ec834b04c236445e982170ba628ec50e84890b81376e14f836903de0e1c60545c18cca18ec2e04dd9871a05d40e5836905b236741a88c0b024a15fc1148dd797a6085c6d5c5bf1b551aee10386bb1a592de63c1870708a603dc2188b7883df0e1c14f869717022e140f74dc3844e0a3c12d4c098c9e370a2e0cbc70b8230245c04dd58ba6085a1ccc39901f5372e2968dca9ba3050409e8bd69b9f14b41ac8dcb823605ba6cbc36903aa365a6e1c6531701370605880989b7f0d9c3d94cc786ce331a6ddcb23181215fa6dcc4371b491bae24d86ea9b6b32d40cb4db387d62b1a6d8c47309c11bfe1b386fe9b5f0a7c1864bd380ce2f4a103c20713ed20061b3853310012b7e5fa81a4952f2a5c56f80f11669075e1b481d695272a5c54980ed156536b621b847c9b5717043684da587b211d20ebc1d70b2e0b6a6d1c00b01d136865fa82a106a1367e3fb871d14ed36761b481d5024e0b626c8c0b71b213666033814c9b2f00e412c487b83ae21ea6cac00d029936461b4818501622ffc16c4d83960a2ad40758b369b033144626865b189d176e1f285da9af313ec61541ef83de0c3a0f6c14103d91db62c980370ed9081e10386da9aef13c40b642918522089c2324cc987123322103c2070522089c6bac1af08cb0e242324ccf816e096235fc4e9199d1af60a2831085e704dc1794207947a06c4103835b0d7a1fe43788d1b133d1af6191829f02261a2435f86bd0a5e14ac2ff8a13017a354a103c2ad040e06c45f18d2306b60e4c3b087130ec61c1c1b48a0d00fe35cc0b6816b022204cc0d78beb131a2874064848301f135ce2788a289adb0e1c3598d549ad302f429e879091932f9c26f47db86f22322349c7db0d25359e1c687ce9ac30d2c1704d5d86b61afa6abc6b30da1355632486d09aa30d5c6a84cfb8eba0e5a232c64d19f508ee232823a9aa7072c14a825c9a2f0d641bd852d1a2e05ba6a8c2d906a206fc10e823a845f1b1c5c0822f18112fbe5f784de9a9710f432785fc83e3194c0f886d10b82085a1a3ca6f038a0d1a69fc3d9084d34f668b87b29a73011405f4d3783a20b62670c6a317ed1f3e3e78ce1178d34b63698a3c9a0f0d643d94ced87b211ea675c64b0a2d336e32680e71bf132fe0de8bfe985f113462c46ff8fde1c5c29981830d82026c2ff86fe981b195c6064c0b84560d42377c6ef01f12fae05e8bea8e4f336c3934bf581c633b252dcdf9086e038c52d4b7b870206725a7c7ef0d81037e07280de95cb05e41508cc8887314cc1b3843902dd26660708cbe8e8f1acc1884721840e27da06cc36b0542049416e80d90d311c6e093872088cb06fc16c4461819e0e045a744398fae1dd2134c7470e350916064898c840f06bc60589bf16f61b6c23081b10c922f1c1c6817706d609141038351049617341ec84390d69092e655847b01ba08ca103cd23071a05dc1b58ce317c60d6c1c9875d0ea619245e387cf0d46014c35b829905460a8412586b5133217841ed826908f6038c06e82070042021410b424b87b211d421b8be8848b0dac5f1835b1a460e4c3ae838d0c922f1c02981770d6e2b941a8824b0ade158c2f08ceb048a34b2125c36b06a208ac6718be306b60e4c3af87ef04960944122824905b61a243db8464849708ac1b5864917ea19ec16e82db049a092c6148c2f1602112c0c48bfb14392fd65918d070afd2b961b5829505320e340bb8ce30ea6348c3248bc70f9e1a8c5f18ae50d5e09a44cc4ae585460d2c02986b516460f6412d8cab03ae15fa21cc5670aea10e45f44207840e2fd24ccc99915ca2602134cc3114d2304413487569a5b1a6416d44658d7e14bc2328a1c97a30984339825888c3192423081ae964b13a45144461870e0a7c0bb8bc70d621ab40298b25036205dc1b58ce306d6014c0bb897515fe287421b8df917a214f423080e301ba147c1de83bf00421a6408382dc964b0e1c14f836919c60d44592822b170a179414a86769a4f1a6416e4d25824a049c0104c0b8db60e2c3258c0a8a2f05d421b853d0a2e11d2605c1af1816039c6fc8be89a470c7c4ee4d21996e065a68bccd90729344e5208d11996e0e52683c5e50ced33c61d4851e99db037401047cf83ea1f3c037898c99d7072c109821b01061f3a670c55d0f9e01cc0d24cdd86960d041a780d4999b0d2c1a082da997f036c0104bb7874e2eda65ec0e103d20a32607c2a30d0d20e641c883b0afd30361c58c0b81ce33fa604c43d0bf92ffe150802097e30da46648ce3054615fa5bdcb7b13ed1fee1b285330ff62b825bdcb7b0bfe0d6c18c83970ebe1fbc360852b14512fae29e819288730dac29e8ce319a215fc151868106a210e428f4bd1913222743094b858d622e12377c6ef0ec92dee1ad89bf0db62f4418c864916f62fac159832317c60e3c3af871717f614f45f84bfb886e) (q (ReplayFast.packedGroup 6 0x9cc0f9836d036214fc1178175012e06bc103818505920d2c1c480e717ee195c2e7874303de0242164c6f305c109ce0f9836d036214fc0ba8097035e0e2467182730326049c09286bd19a20b242f1802106962d4a164cbd30dd509ce0f981b1045e081c04b81af04e60d2c146c38919f909ce1b683890b9e1192117c1b102ea07cc1b68097035e0e24671853f040e1a5434b86c519a20b4c117819305aa0b240938125005a03541398dd70bc509d65e98216845f05d41b6838919c61a5434b853f19a209d41a5838906da039c32b822f051909d6668838906a20354116827704ea2f1c4c686af0b9e19363288d9501850b4e0d8817503e614fc0d78cd10d8a1a5c34a836d012e0e2467182d307121932169c1b102ea07cc29f81af012e0e241b682d288cb05d40c2835105c208b40e880c2887705d429f8cd106da0e2414f8dc519c61a5c5c0843b0caa2f1a0f5c2930712119414181eb19b91d6e59d8b0d01d62b3235eccd113310b4e67180e719a20b4c06a465180220024061464d86960db436386970d2a0b0c142822f83d608ba169c2c305a517862f083db0851192e6b98a0c8bf7336453745f988a21d6c59845178cae145a0f9c09703e60a4c36d45cf81ce10dc32b84788adb0f6446441f383e615b40d780970db6192c5e382ff050515b651e80970db606c4103856d012e081c6758be88adb06bc0d8895b19d611944f5821d0fbd0a0e0738282868f04945ab42838c9a0a1a128c5750ada1ad20f9ca3d03620d1c04b8383053e0dac0ba8207035e0a0c3448351043a07cc41d8251110507ce0d786db07060a0c32581f285070a0c14f85cf07060dac0ba82dd024e04940c48cd10bc70084116835085070e0c0dc8283033e36ba2e7c14116550d1e36d8347069635d404b45698b9e1ad21a3c34703620dac0ba80970c96338c1a8822d035e15a416e8127024a062466889990042263403982868ad3025c3258bc706d605d41a8822d19c619ec67a85690ac62fc435a8127024a2e8c4cc81a4868f351c04b41f3868e0a7c1b58bf708762fc409381f2868f06ec0dc828483e70a7c1b581f3024a2fc434c81e70cf60c3a0f9c0df03e50b4e0f58286858719445d442c1828204f401041f3850e2e0c0f9802083df010402182de815b024c2fc409783de0c8c2f1836d036206bc0ba838d0da6267c29f820703de0c644fb837b072e1d743b1874b0dda02b40c9811105aa0b0436383510bfe08742fb82330022024c04b898d0a3e04cc68a84d90da218ec13882c301d603bc1a3866312e50b0e1cb86bd0ec102b60f783190bc60db40d881af02ea0e3410389f7072e1d8c376899f06f6359c36982970a7e026c549807905861b1c2ff80ad068e0d444b982a3057e01fc10a895f0ba617a46d586671072122430b896485872a4c03c81ef0bc60db40d881af02ea0e3467182071ace1b4c14b853f19a20b4c34a8697058608541a88dab0bda17245c086d10bf6369435a4a93813607bc18c85e306da06c40d78175071a081c4fb83970ec61c1c4cf837b0a7e03cc064898d15261b1c2ff834712e92a4e1b6869505860d4404785c904661b442b685fb1a521ad252dc38d0da21d1e4c6871b89b611ea375ca93152e03ac0778b02858f263423d8b2707b22982137cbd3010d09b629e836b0e3508de52d8bc68463043c56f41ef840e178c0d781b1046e25d414f838d06d605d41a8821d19c614fc66881ef0d8e0b6c2ff85f703a62e14368830f0c76076c4fb899f06ae0dec1378b2d0dd507be14f8d3703da08ec1c6836b02ea0d4410e8ce30a7e33440f785fb04622bdc010898d1b5e049406481db0326026c4fb899f1aa20dec136423b871a05143a34237836206bc0ba836b0bc60e3410386d3052e14fc4ba82370d8e17fc4fb835717c63304691875f14d229b43a286eb05320cec10f899e846f081c0d885e30da60a5c0d78975071a0dac0ba868913ee0d5c5f18cc11a461d7c5aa823b043a08dc1a882c7176135be250851e9a6f0dac0938d369a5b04440b6423b94da1a243a2853f06d629a45aa833b053208ec0c98b01005a08e45d84cc186ae0e522f1c5e30db51c86392871302d1178e696899f03620ab439081af0bc6087c3ef81750c922f1c50e853d14b5302e34481110a912be623c847b087a2be2441c17519a214f44414bf185b2169416e4afb887e11f2530c075029908ee1b5809b030a08ea0f6c38503d91fd614f8afa8dd70b6c1a881bf043a08f2361c54509d21baa35ec71302cd01a6109821b00d2341235dc1070255191e00c812a84d309a412041dd83be0774594462380da051a2f1c20712e917060228d6e8a6333143ba4253853e1af2128c3650d861fd4323420786d2081c0d881750a7e094436386290c32094c1c5853119a22fc2129c20706d206c429f82510d8e186431186290bfe098c0ba81cb0b820c6419189f7072e1d8c37681af1ace0e346688ce304a60b841a88127024a09241148bd3042a174c51d866709122872129c1cb06d20a8c15082c10afe064c6d580b70162094c10a8bd3004117061038369036214fc12886c70c3218a40ba81cb02260b7c0de834505460a7c1508111024e27dc69183970ec21c4c0d78d6719a215fc6d5821700f2059c0998ade84a3072c103836904a21b146e14251840e1a5c34a81b10a7e05d41b482510c5a) (ReplayFast.packedGroup 6 0x4940f742c78a8e13ec12580d983a22ad40af8b6080a704240e98347057e0e343248bc706d605d467186d3033e036402982d081b32f7c06c857b17e90afe1c68c0d0f9e19245e3836b03960a5415f898d0ae2085413782c71c4219da2b8c5eb16990afe14a81cb06d605d41c68ce30c922f1c2b882151b5619c415f805310fe1a045fa81250cf62c9c087457186d605d41c68ce30c922f1c10780530cee2f945fa434783a604241b58175071a338c3248bc70da60a7c356834706a2038c19182310f31103e5c88ab502a62d82118c175024a06245eb41eb8f0a15420e9c1090c922f1c1b5812703aa02dc5e8834b05c238846a9410986d605d41c68ce30c922f1c2a381090b9e039c5338bb703a62bec1a38bdf0022030c67384fb079608c40f582838cea11ec217873883d719240738bb714ce2f1c1c6828305121f1c0f5834b0cf60b72125c4eb09de289a118ca67052607ac14182a30cf607dc3e382e083a719240848a67178e1b4c5ea829f0d5a0c045f8410986d605d41c68ce30c922f1c3698109053e0d440e98347049633ac11843478c922edc674424b81ba2f3c2bb856517ea0b0406c423182ea0dac1c6829f06a21ab46718301131a2f3c6ad85770aca08c456f8699024a0b820e9c29f0c922f1c356832317e104263248bc7071a05d4084826d086e14f46fc83471b4a08da084c6130da6042418f895713c6260c4698b7113a504261c68649178e0dac0ba8ce302122edc4c681d315f60944008823317c21ad42e6847a83a71c6c4c641d198562abc0b08b5a82130e343e78649178e0dac0ba8ce30da603740e88109068e092c137840f01ba0dac0ba838d19c619245e386d303a60842207c675042e074e02981d3174603645fa434786d605d46718251179e2f841a886b5054215c45fa410986d603741c6817519c619245e3810900a62e8c168cbf505420d1a15fc36b02ea0e34671864900a62fd409285fc84970dac0ba838d19c619241ec824b00a63682118c36b02ea338c15f82d106a2064c5e7819f0a2615dc118410981c60dac0ba8ce304a22f3c5f083510d6a0a84084857115bd074609380c90c260dac36981d10bc2103c47c88d311ce22ec1bc860f0db917f636986490bce19c42bf8699087a35842fe440f881e01e404287df0ddd103e36983970ec61e043248bad0326013428a83ab08ea36941e6840f131e25845018b711421103e279807f091a103a5d6c09b008a33d41ec8bac8bc30e3409386130c922f1c1b581750da609445e78be10d6a17342f0819319fb145423a46ef8dde0e5a2f0c0c9013635f402285e1072e1d7c3f78cf511f2239c59888ba99eb0e5c3b1870701ee1f7e24684871405184e1b58175071a338c3248bc70da6184c14f86ad06a21f7c0738a67045a2edc1808bf105811f7e30986d319d61f7a674cce9131933ae0ba836b071a0a7c1a88649178e338c136853d1bf233440cf8bcf17ea159419180d899d333dc1604bf186d6049c3cccbf11a4d184e3248bc706d605d41c68ce30da6151c30985cf01ce299c5db8bd515f62f7c12880110c9a18dc27d8bfb11ae1e644ae89ed0152183c5894bfb89d627d25eaca6701ce1c6e3248bc7001a002438d814c8c270dac0ba838d19c619245e387df086e14f423a851f19a208dc1ed86810c262fea3efc8d70f3226244ae821f0fbe27b257dc4db15f62e8a008c01117a9339e32486fb1b4e064a2bdc57b0ae21ad2177c38102e20bba3abc36319b23302390c1390e422902133c26706750bbe65a87530eae065c13382ee99bb16546744ccf86b632e265ec5ff1ad125961ad87d4802f259400b857e97d701946d1808697d316840ec41cd839a333a5d4c3e519852e961808324845f0de4117401d8032004c0744017802e00740744b8388e610925aac9b709d226ea5a9c35b06362a046628d40969f0dbc5f54399814e0e643d94b3980e6340a524c0cf149109ce08c8272813b088404e8240965b0d541ab894e96570d541ca4b0386b61b02328c6511b8d2a5e2e68d429527120c07d4a53823e1522179c29b063a0bca034c5630b4201a2527c00b003204ba4f5c15f0a9125ce05b819285631d1419d82b1047905ce1908bdd02e508be18d822e8d3f168c34f496580360054074495f8c3218a45c248838cae220a4adc57f170a194c368413d86ce04f2489c68509420aaa441c28f03ce0e0c673483b89461a1a3d0c29b06362e923a8c6910a56047c3a8475587b210b2384c3591a791bce1b08af2824304843eb8a808d7b0c846f681728177073405d825c818300e406040eb81d6059a32ac709072d06fe03c81bf1ba90a2e109828b0431178e1c38d568a63126c2584465949e294c19d42d38cae0a12164cd1b19721d7c2818b4e84f709ec14b427f86f229ba056c27f01590a2e01e828a84e7047c489422f8eaa1e82103c53302e504861af852d024205ba0f9c379072504f66df87d715e5025e298838e812307cc1b68097036205d429f81af0712338c048829f064607b453883511a6e04f4116822e812306c40ba81f306da025c0d7838919c614fc0488193024e049435e82070696195c1c48cbd04e509de5838abb01d62ce2139cb53045f33440104207812e07cc0d8817506da06bc1c48ce30a7e02440c98125024e1af41398351045a09dc4c68cd1174607be530847a8123))) (q (ReplayFast.packedGroup 6 0x7c00d80bf014a205c094811915c5016e43a8da30e72016c0dc81b70eda0c7c43e85eb0846108420d88091146372c6618b9f1826305c60a86fd0b261244244877316b1372e0db8c41176a30fc61b8163092212242c98b5f0ee72264442877319f11db639c805b0372003c00a81b7010e17ac210841b1012228c6128c27176230443b68c289b471ce400780151c31335e29f8cd6909b368c4264dc990620c7c417484d909a0c844304dc390d218244314dbf914e223642d86911119000e0078015003605d405f800284b718bc12d4dbb90d62dc44204db386360e5a6d7c75f03071c5c3f781829b530a6c3a84da79b4e2a02428c81502322142407c11b023e203a6bbc07f1aed369e3fc86f11655368e18e831f109d34360ba837319c51f460dc81bd0fa123960678846917b1d742818d0c91731acc5fb40a5902e029441e48b591ca22d445c8607117936861ec869c9a230df46888b7a9b3f12342a84d958e1603e26c9c4eb0a9936462a08d469aeb1abc355857e95fb0d6c57e83948e4b14fc31680bd0f2115262a48725148135ce1ec84de91bf044446f4d6186aa14cc35e4d579bda372a361c1390d851c963c987248793194c327857e84ab00a402a83c90d950936126825506a1354e5f3894c9aa30fc42498d4d1c252dde5ee8b769a8f14842a64d43877e02e423141838306097c04d8d3d8bfe2a0a692c49b0a82130a604c43d0c9e11e2312c04508320f2c2d186c682a3054431242dd82a20b725eac15117a91e660a88798976f05445db42a382a20a8a084c151021115c60a8857097ff0544692495f82a2257a160c1510581256e0a8895a858705441614bf582a2302257cc15115f119160a8864495bf054456f40df82a2037a5d1c15117e926660a8899881ab054406a4b8582a22e12591c151164529ee0a88a7a94bf05445d1445f82a2117a114c151045115fe0a8857e804305440104773806e00e45ff84410b560edc11a87730fd209e452f45d78b5e16142eb47f38a561fca645c03f07892e060818e089653021c01d8192962701ac6e34b0b86422eaa11bc649046d206e1a5834105b11a7e31a859f08c5112e20c869f0d8d111e40d844b161a111c585444b88961134640481b99362c4c2248c8a859f06cc2c98037165105461678150874b12445c041eb892207aa167c2cf0a8e0e9440d42cf8a8e0b3a668c4910aa1156e2c3855a874b0e9466886da9a531c2c2a54d27841a31221a4c0570691348e1f8840b157d2276295849b023e1fca0a8c151113933ee1be8cc097af0dec1ca472797ae15420cec72703392d160af8b4499eb0d6c5794bab979a32dc5d5448b86f61504275850488ff11fc242848a87f30fe45604cf189d604e4121445588aa0e4a524c381149133ae097819299af0dcc0c9436186c2335c5404cd182ea14fc668487f90fe044a66cccd902dd33a61ad87da998b04cc0a981a5019203d20a8cce902a23312674c1750a723342617cc2f1881072601b81c8997f10146d94b199b3e097a3ebc7d7198d0e9e14f836916310e961d283a7197d339e38c8793096133162ab8cd08faf1f5c12f4cbf8c9211d262ac689022210e25f6c03917d930be62a84bf1721156e3e683fd0ab52ffe0c286478c8e37ba5e4c48714412a5e02e8e129403161c2028de091ef0e9454b48e98b062f22472c8e911ee183c47248e98c16182447445cb8b7e172c10a496b897216e435442ef86fa0d5414d838f05de1d72312c3830c4904b63af87650e2e1fbc3c2812d0ee907262c981c891bf1c5c66348d992d6183c50a447f91b2237c23f88e491b312342438a00839307241dd448b8916124446c4bf18a4215046e4854894ff0d543048a7e97cb14e40c94bdb86b6182457e8cc097af198c37687aa83d707ac3b2483b8ca611d23f9ca810d221fca154c2a9107529ee29f8a7a88bf01b422f4bd586d6349465f82e097a736246d4487b8b2e21ea5e8cac307fa2b5a168cb3705a2305a5e6c37d14812dee0678b7a976f15fc1158dba975b158c1f14b818aa211541cb425b836e096a5a6c53f0d8d2c9e03f816a95f7101464047f582ee1fd254acacd1736054c5b5425b8376096a084c36b1a4a32fc0844a058a46148447149e582b22e6a31bc59d1b2618da4c5c487091a13bc4fe4985952a2b442268ac085470db45c086c685430a841518cf085bb0dac65f82dd05b606dc69241f583ea137239cc1b70e711f7e14f87d1870e0c323e7c37d072903a6005800901d11f1e24389e48f330da45ed4781985e31a239cc1b904211c6e1c089848dbb324464c83f915991ad62cf83c28cf70d1419e82e087af0f5c338c7d10c81090e2a18243033518965c286d085970b2c5e642e9853e0ba2309c34b06820b822feccb519f515be1f1856f0751178626a88d48b9b13bc2798a0680a7014c2bdc547036115de2468a048aeb32d4697457186d605d46718bff06a10d1e662839685a309ac62842c78ade158c34c42bf8c4a35a2141c36b02ea15d45e78be083df13bc4f841d386f2260a087c48d090e262a084c1930042144c08740538a8e06bc08481d3068e0afc1c68649178e0dac0ba8ce30a8e014c6fc8bb7131a2bec5ef84fb07960b1c14181ee858f19245e3836b02ea0e346718bb7131a2bec5e98ce7039636420f7c649178e0dac0ba838d19c62edc4c68afb058e) (q (ReplayFast.packedGroup 6 0x17fc37e40d590f20484427401b9a5e32dc65640178a5e2bf2007c00f0526005a007c00f08ca1b6a007c0170716003c232818f002b025c43a400f88ca229c232801f037a15cc00b838b0ad615f40ba80d506a606ec00d8015001e15c40d3883d1146005c08c8325105221d418c8609071606e40dd81bd068e20dc281813319720c5c06486c90e85046643a8829037206f41be883719f62f6c099875d0a0635ac65a8808803f025c408883110e61ffc56e8878802f1ff434d81490252119408c801f002e210200fc69b10c1005e3fe846508d2119409481490d361ff408c87ff1042033c232812902921a6c3fe8119104215f42b585790ae6005c3ff8873002a007c0a381a9031e04dc3668b1b091237e4435411988ba0464401880d109620b443480cf100b32b409b8d209007117408c835b100a140c2958825100634444214809905234bc432480586b60e543af87ef012e2bf42ff884d017a228c57988848ffb04a40d782cd06de06c234dc69b0ffa06c234dc69b02511ff6094846508d206a434dc17506de1a6a3fdc5b304a91a6e1c38ce288d3117443a418f82ea0dbc6714149852a04a614b857d0ad615e42b98149002e003c00d812910b6030a094c2970dae04a20a4c00f00360524234818f0ffe20c4420886f16e2069c4358811017e14d434d87fa88d3119443c4149831e119422e8149100a21140488d1b10aa1d7c3f78a81111111760d38096829305240d3889e831f151c14b8673001e006c09480bf031a11740614129852e19cc3378465035e2024094880d031e2012094c465052e19cc09487fd107104a63c8853d08d204a2404c02f0ffe21e4418884116e221ac6fc8791034614f4671846906e91ff600d800f018611943f287fd114e063c3ff8dbb1061063e232829700a60b341ba818f10a6202457f883c8ffb11943fe8821105a15f42b585790ae6005c14b881d15fe208c42dc6491bf1214e3398791110920e62bc85730ad615f4402889f108a20e45b8888090a30da4174445d88b210dc0bb801f0afa08dc324845d1b4a0ea2426c1bb036e0dbc13048478a4a2bf2183c30706060d4202cc0ff00b2001a37ac6c50de917e630785f88d830dcc5a6414d801a00240a6434786ca0d1c360483786fa330445e8bda905f2d9c0a98abc846f05dc11b482789ce349240fc53d1a85205e1aa8b0a902b05dc664480f87fa32fa400c5ad11d119a63348cdc8fd701045c047df87e22a5a3e8c61b0fd50ac61ae82b083bb06d40ee434f869e3742178c34505e11936008864c8f6719145db42a1869a0a82117c355045d1e861aa87a08eeb0e1c4ad40698b2a01a23b9c59510f50bce1bf82f288ab11542a64751814e200237ec09b017a20044084121824221b235ec38b06a117ee28c846d09b911a6029809088cb1b540d886d517e6343221cc35f0f650b7e27b8a4c83e70f646a9418b85aa0c920a4c097113d04ae6d88bc6812f052440b812b114e062c09481b9037a10e437e82df036e025c41785fb0dae218a04bc35906f207cc3a88096887311a40dc81bd0dfa0b7e19e86b3061d04a64538129102d062e45388170252229c09582df102d04ae0c588170252062c40b856b001e007c2be81bd036e04ac34c82e10dae10e20c5c3190292205c232837d06f220b40c5886888cb09fc448443986320da445185fb10790b7e1b486fc8293205c453814905be0b342998439107a0da40b9885a887314cc5bb880885bf0b34190885b06d220f436b88a315ba20220a4c6d7003e00540a482df08720c643e8884c887314cc1ac882906fa2eac35e885285bf10e4663811105be1a243ba87f90de20e5c00f8015029206e418c87df19d2219221cc01f002a05240dc871f0ff2097c5ee83190fbe1bf41b4846485bf06dc16f8773063210e41be8827103a17ee1a3879e887314cc1ac83930ebe1fbc2fd8bab104e2f6c40e4129911a04a421c4773837a06dc6de47518d121d7c46f82de8dfb06f40db863185b6315416c45fb906e1e7c449448b86f217ec5704469863e2192232cdc9063e370a198cda706621d42166c177091509fe1ac8d5683170e140dc81bd028a11a20bfc0530db504661be8379103d000e001880881d714942a640a584d6305202dc11f08c9000e02d83190232062c43a8631059a0444001883d10ca0d5c13f83790eba1d7c3b08cb50e2e1c4c05281850916219400a801f028e20a409b8ae701d6065a052c0a502fe205a36cc4ef1a8d18c643a805b0316000c18c856b0afa06f40db86fd107a18c41cb875f0e2e1b6434c82e106d61dcc53588168ee7205457088908c63016c18c8875072e1d7c3f7818b00061bf42bc856b001e15f40de81b700361dcc34c863105c20dac05f8a83107a229c59888848ee7062c00186d50df91db6213820f08491ce61b58be48dfb06c40d7836b09170e34671418b82320c9402d4119823221d2094c80f10a1046602d832300060c6441e8357023204a4351818b10520df4537875d070e20a41be8cb5179a22540dc81bd062e04cc0cb88b911c9062e0dc81bb037a0e140d38d0d062e2264453819f028a149445788950916211a094c1bb037a0e1c1a88d0d0316063c4538129034e2264292839715fe1d7c44287ef16061a6e2ff8790825315ac2be869b10520df4537875d196a2f3444a86b31b7e315a08cc85b001e) (ReplayFast.packedGroup 6 0x1b9438742c9877e0132148c37d100903ae51c829113ea0b24075835b0c121d7c3f786d7071e28da075c76f0b9e03aa3b7c9f505920a44478835b0dae1dbc3e988110c1318241ca476f8dae23c43e981a7101620821e0c32113790b2607582c90b9e06a4161c38b044e05d41b780bd169e0d44082851710a20a9c3b782c307811dbe3158261008e04ba1e0c7d102a10b264fa82c905220f04304c37d127d0f0650d835b072a1d7c3f786d715e628da164cc0d01d70a4436b881d078227d414880eb0fe20b244cd894917b614ac4c942c991e20b244788d1b0eba1d2c65a84370fe225bc49e821f019e2dec13885030c762bf43b78d3c85931fc44b88bdb0c1214ac164893881d72074478829101d6266c4a48add0f6d20264048e02903b267407583c113ea23c40d48d1b0ebe1fbc1ad8d690bfe2c0c281852b1a2224e2075c9f507820a440758daf1a3503ae40e829080b303ac02c42cf81d60b3a0eec0eb03b91b9e07586e6800f03ac003470f81d61c3a3dac0eb0f69158607585608dbf03ac36f46e581d61b92370c0eb0dc10f0614886d7078120864878aff11f90bee10e82fa903b069c48c4819863e276a1e0c9f507820a42164c35b019e0b223e9ca1915fe25ba1e0c3c10fa628dc3f8835b072a20463af87ef15e6286a3f8c37d06f6248a1e0c8f1078223c409e8a1a8fa71f4c0d389168fa71f4c1ad83950ebe1fbc57981a7121d1f4e1bd87b7834e24021e0ca190782266a35bca83162e33e2195c60709121fc4331832b064e1f4a283c07f15250e3e4b88a2706ca2f121b0cbed0186356c67b40f7819e03dc3818705196a1e0c5788b7a86631edc5e34291852223c451a89f3012226ec190833114490ac61ad837b071e1d7c35b8bdb0c12087c53f850705610a4651c81af13ea1b6c478829115fe0d8466d8a1a85230d841488970869f0e141a781a486c3014c4ce89bd06f60c841b08a26869f0b041a7880d887e3702405cadd027a258a0f0c31f03c1202600683a88c630da40e5829f0c61201e1f1801307511ffe3ff8bc690070d643ed47ff88e62632386c3870d660f12367c59900051ab61c386ad0da1144624f8c0e87830dec38440eb878203ac44d43a182ea10dc6d0851f103e12840dc439f86420cc21cec12103490e6e095898c817302cc05c8020866f165c2ca86c0866b14f421b8da1103e369403680210006023436740eb81d613bc447424391aa138a075c7ff073a03ac19b88a910ee223c1cf882b06fa150c290839b0742090c19a8d470f4e091c0aa84b0873f21dc40586d3114a0e9418c8321063e1c3442e4337873a225a075c897073e03ac4058877073e20ac288885d066e223a288c51106320c7c386c86704a70e3435982528a230e9402988a4878b1b4432486da873f0f04403809110ae0cdc4454171894204fc0928d7a81d7150c0b8839f07421adc292870d0f4e03aa19bc52b07890cd61d0839f0a9a0cd43d2832f065a144219ac3a1073e115419a833703410e761ce888e8c4b0dcc29f862519ae01243a683cb0b3e1b02257c06b175a35121cec3c1036212bc401852b078a0e6c1d0839d0962091c3d38d910782215c1e08091100d0e763ff85411a8e14ac35b83a1073a0e7c3d287b10f2a144437884c3066a0cb40aa839310ed200e1e0839b074222842a085211a8e1e9c12384b1023e05fc42f44af8ffe150425b852106e614fc1e0839b07420e7c6a384fb0f4a1e9c12384b1095e044434481930d8210645438a850a211ffe1e0889a8ffb0f8404347f38a562bf23dbc5ff16391dd63718a5917c90f161cd83a115021a446a443c3878a0f0c0048bac896b04ec11743c18daa22a43ba87f310ee14cc1e0877507360e84415888f0236373c38c87170f261d7c25a869110ba0e3468d8ce91092219c35985e3053e190c0a28281062d0f063ba87f3112e223c27487b6837b0f6426f8bef1192127c250866d170606f41e081b88fe720ac0d388188f6f14cc1cd83a10236339c53b47758daa1dd23d9c5ff0d811dd645487b30a0621dc0ca81a906fa1b5c1ad839515fa1d7c2ff87ef114a1dd45ed8d69107d1ece40588770dae0d6c1be8d11199e03241ad88490cae0e546fc875f0fde1dd64528af3110d1d0e24f80028dfb10f4234425f8c0e097a36cc1b7034915de2bb8a1e8d370f3434e46938c2e025a284c4ef15021fcc3fb85090f0a1b62323c31d063e26b2038c07116a1191629b86c68aff26fc5148691147915f601f842117b115e602086468ae70a3c457456b82c62a6a1a2c34519c9005e303801687930adc34981c68007000c1e44469800635d20a8c00302a111960018bd488bf000c3d942a380060a8a084c003021111760018bfe86a7000c47b43478006257a160c00305810b3600187748587000c161429380062fd212dc00315f106f600186448377000c56f40df8006037a0dcc003174506de0018998831f000c5c2414980062c8a094c00314f504860018a5e8233000c22f40d580061eda04bc0030afd00860018020803f017c6e6401582ae058c5c4400f82ae05845514003800600540d84003801e000c1b78015059a06ba00ac4650dae003c0018015003e003c2bc856b06de02f412d4015801e000c0dd81b704b20dbc00a401f812e119440880d510e61ffc23288791022003c0dd81b7003e04f466a8cb310d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1af2095c3d91b4a34fc367842c821304ac5a7404d82120134369805302db23e44768509119504262a381af0a8e06f42808109029314f41d041098a8e05240de81d50d5e1aac359850107ca36244c680e3009a05d4084818d038635bc0b88471087a0c94308883108d218941e083370d822f4c2d2848518be013c6358c5918ce35942da85d0821306f42a3814903aa1abc35586b30a020f944c680dd01c6013411a816d02120c9430888310c4a18641e084690d821694242804f160e1e042d58c5882db151c0a481bd03aa1acc4c680e3181a1f9c26580dd02ea085c0c4845d0076011c28f8325087a05b436d42178a8e335c36d41d59b122634071838d178e0f14271864f0ca61c9431281d5093e128404b86410fe106f60a4898d01c60134188839b04ba06f410b84df0942070a12ec7251061085e1cd86b3131a01341b78175037a137c28984a1103a064c13b812707ca085a0dec17509aa235429f8830829306f40a484d304ba35b4231425d8a8e06bc0a484d30a8e14041f28d89037a040c0268235071a05142b083c5024e00ec02380490e4a0c943088485009e2aec62f834918b105260a483d907ca06f4081804d0622151c12e86b3035e09de11a838d0ac2049c01d804700920c943088bcb18b631841a48abc84bb05240de81030a8e06bc4a6849f07b20e342b08bc7078a049c00183370db105260de804d0622151c13b8d6d057e1b8c23186ab0d5e117c0a481af0da6040c1c687c70ac2014c023863904ba19d42d444638c922f1c68080530e9109de55681030a8e06bc1c68c0d028a15846b382770046049c02484db064a184460d8c5b18c22af42de8ba684ef151c1c68bc7028a0f140ea8725042f0c94308847f18c906f62a381bd0a7e085c26d88310c9233f210bc547037a14fc5f983c4837b0dbc3f08192825714f405e843708c503d66518ca116da320c256858f0cf20f2204ccacf15a6196c568404d8a8e06bc0de804d0c3214fc0ba80f509ca3034095898d0c861f1c04c83251ace335c405804702da085c5e385fb066e09863a1851e8257303429f8175033e207405b880b19ae098402383251ace04ac0b6c469066e085a07ac1bd0da61c9441f804d037a03d44c686430f8e02643088325101609da07ac5510f561c1c0de87250c4a013430c853f02ea151c06480e3033e05b404d80b7038603d440e84a100f2090c5e9833708d105b602681bd02da098666b819f071a14fc1b781750bc61acc41086530486158424f8047078209820b6c19f0aa21ea43928625181a186429f836f02ea151c30883251ace05b45e382430ca6127c40c809718ca1906405833717a505b666b81110e261aac357846907820cdc36085a5042e01e40b646198c32144646e86c0809b151c02681ae83ab0a4c32986c107821b24288404d837a0e340b887250c4a158405b81d5024e202c02645618ac206ea30acb9b198a2daa308c7c10c8e27220dec547035e05fc34881ef106206f46b687c0837b20c430a838d02fe18e434888410cb213942a38235181a19246b683c51ace0c9435586af08be16043a38611037a262a308cc6d18d231ac60c85ef0b6e06d432087cb0f921ed4308868d0d1626e2420c2bf10611ede3db893a907f12445e447c18c8e21022ebc7c10bad1a462a381af0a8e0e34348817f107e191c1e286b310830c844d4483f82fe1a4441882bf072e1d943c28551107b121c41cca23136a142450b48318a8e1b6a416c98319d22692415c31f13c520a618f89828d2305fc4d689fb0a1227c230fc9ad13f61a444f8417f8a8e05fa30ac6150c3e11a43358bc6837b067c0de481191f21a4446547e18f8e06ba188c4ef11d90986130825d06960c5c0fc8310858b0d2c162461b8c56186c04b46e99022008212cc227051e0962233c62d04c61ba4130446388c61f8423348259b2a15421fccb75101e0fe463d47c781621f1a411c321072d20860ba84a1054a090c0c48b56903b06e4250881b91aa137a40cc513094233aa36ccd19007610aa1c4c3890db1142608f85088e17154438580fa902308a46a7480d8a42148c50b4099828604fc11480988f8f02dc0904515891a1f1a04cc13f06de048409780b10326145404c41cd844e0a3c0e6480b816e201601d8cd68fe304bc01080b119ad0c36152830c839b0dbc0e647d3893e25320e1c0b103851f465118a11075a28c23dbc69112551216473848511e91e1e18e8da88ac306e40a181210452203213cc2790ac11d260098009025d041600c810512611a0e1258a328b83170422c46219a5a335a118cbdd1b9d03ae11886d501d5112e31086c106e605d429d8791086e116469980530895153e1ab8504846303ac3698230838702dc01041c18382070c1c74231946606bc4fa82310d0628dc47889710a16173c50d450b86ae124429180a90c161f442a7850b08a61e1c37887490f6d1f461ab87a70f621d1437887b784820ccc660468393ea23c41188a37133a25c41bd8cc10eca1e141258cd08d03047c0b442418152182c12045698d02042c1d44231846206c21e0c6290c32025a118ca3313ea23c407581af146e0dc434181ed078215a20f6c1770646072c14f82e9103607b46ce82308edf18f430186628d0720642b4c24b07490c1618286830ad11c3e2b38a088dcb147c34283a88c1326f43488a26871f) (q (ReplayFast.packedGroup 6 0x7b468d89c4800f01a427c88d7090e148c01780eb17f615042a887a50f4e1e543c181810da6001c5338bf702661a8c26286b90a1e256405484530c1627ba003c02f11ae01a40758bfb03021b4c003863b0231001e01788d709f201a40758bfb03021b4c24385510f4e1e0c3d287950a82148c5e386a3012e02a42428b7d0e16032403e807b131a04cc35c84c50a1e1274229844f0c1618341dc8871130e1dac0658006812f13e45e386a3005e235c034857b01d62fec0c086d3052e121c2a887a7048e1e943ca85410a46151c31284fb12b230ec53c8a75093613040d083cd091a110c04b4181890e15040c04119890e27e44ae860b0e4d01a61b183710a46235c1b384eb090e15042a584f9071a05dc01785470da601a42bd853f0232194c32786c9088a0a4c00582a307820aa45f081b903763664127824909f6360a222c63b0f561bb43d382470a0d0466243836709d6148c2a0854b0f4a1e545e386a3139204ec35c89f080d313e460683630a46235c1b384eb090e15042a587ab0e0e1e9c123838d005e151c0d8853f0c4a13ec03486530d922a245468c810232111c58686c507821114153851d0d0d046604d80b7016206141a781190c29141e4fc85070d121ecc3314069871a05dc5e386ad0d620d1c36086890a0e0a7c34b87988017002c00480b700d10d8e46b802f0a8e1b6c243805306ce13ac2a3861f09f618e464e425191560d8c45b40ad815a09422b9c8d9145d09461288bc685b30c841d240af896216e433c80ae839b0a7c19181cb05b2302c08941b7839a06dc16e456182ea332c0f68926891b026c222848c837f02a43058667047e06fc07d454f853e0c8c69b82c114e1147624c81a0830325740c089fa8a0f26b452989f08517047c145402f805e141c27c41e186fa078228ac31d0d0102ae30580aa8a0f195c0738a5a86670c7c46940ab86ae1d5c19980aa895f0c7c496448d965e335a134c9c516622542055c363015609a2242c4f31a52141a231c0ad19562f3a22fcadd1221029662580a5166907b61b481ec87af20fc24243b1828a118a162c36905890ebe2738d90871f13a444e430386062ce21b3c04d01d50c6e20a84ae85df10546c642dd844e15ca166c31b05dd04b61b3812c851713ac5f842838a42153a0ecc31f13a5068e1bd837d124d05b62918521142902be1d883af071d00be27c80af0a8e1c3401740af871a05dc2a3804d0af60dcc01781450bc61acc321839b0c9e02b431280af17a6347419b82cc820b0dec660409f86ae350204bc7a716f21eaa028c18d1b0900be2a381af00a2014c017406988ba335a017c02f00a2027c2a386db071a06c41ec804d0a7e0a0c057862502da36ac19b80691956025a017c05100a6014404f83d90a8e013436d838d036226343128143020a00bc23d847708520a4c21f808505b9041629f8dab066e01a423c86fd178d01a63278e0f054500be2a3898d0db606c4026802f013e0f640288177071a359c0a1853f08f611dc6048653087e08cc15185710596383c0c6821480a3151c0d78325013e00bc0348050815f14fc1b98177031a35f40dc8cd704ba10f4082406987b219245e38cab08d21794034867680a30144192809f0a8e00bc02686db1ace06c40bb819f0a7e18940578337008e0844211818d103902be057816d87b210a2028c98d013e0f642a3802f009a0144324847a80a304fc0bb832507b20f9425b86db071a359c0d88051066e011c10884230ad5011e0ec80470086335a028c373064a0144057c18d0516084c5f486c080a30c943088b33185a309c5578c1100ba0f4432f877f0efa30c437c87c30d92014461a8b01015e1fa42e4867f0d21027e2a381af02da014c04f418d8072201204fc16d013e19b40d18547005e06342808bee831b0c94308845f0b9a30aa04fc18d01c6068c017854707ae027c3f18ba087af1bdc1f0809e83471f640c6c18d02d9027e192809e831b192452d416d8a8e06bc2a386db02ee0e340b681a5036214fc280839b0d9217845f7416d8a8e1f640bb86db036214fc280856b09ae136c28f846d178d043e6d586aa813f084c2ef821880bf22d4624402f809a0a5c029804d052e19bc01784750a3a14642468cfd064a184433986590a8e06bc3ec80e304861f9c36984b700be20f40b6405f98d230646358b9518be17bc2db805f07ad00be02682970da6151c017804d052e19bc24681b1035e068c3ec83d90dee19d43398d550bc206340c4816d064a18440878c691832319c6358b95160e2d940da880100be20e404f80a301fe1b843de448d8a8e2fcc02682970a8e06bc337847b034a136c6aa410f8a8e121c2468515021e15dc4d889fd16a6272a26fc5610a3d07d637b84df0dee07d2355c3370bd91a4655c8c3302be2d8a346c4ef142d191e36484e28c8301b468145fb8bc61acc6d845d18bc61acc3e980028ad711ec23b86c91bcd074636484e081b303640e881650ad516ae0bc87368b5317d423c45a596c230ac0aa8b90803b0074074812e8ac3244c1a845139ae61ff426f44d3881a100456044cf84ba037a265c37906f6230223fc3d917dd118e359839a88bf133c3ff43cb9a362a044bf43a1807e32ea1a4c81111d90afe23684c884ef06e410b425d82f235ba026c04d0af5085e37480b5004107562168427038716641e541bd844e) (ReplayFast.packedGroup 6 0x251c13a89fb06aa0c841bd83930eca1e142bd826f128e03b400388f905b2052450840ed800e03b413ac5cf134903b64fd8a3909d615041bd80ed08a909be4fd83550a8e150c40b81e114721c344f141d386f6074a066c07b019a2092136c097068909a6313861708d1094e2fb851082330dbc08c422b849608aa128c4e5054504362e6864a805f00bc4be4011821a00420e3c1771039070e36c812e812f0d2c18240338066025a0ddc3dd08ed05fe5b582b7193905c65ce8c9f097632520a7c29f14e105065fb865702531a8c178410584a2238a076c5211461038e65b8cfa805300a40e340dd886e133a05cc3f3192d02ce5cd84bf192102b65a28aa880a70234010404d87b234fc0e1842c805f13e4005c00b020a2622008c6850555002e00581051359002e0828011009a151c0d88007071a05dc21b800b0a7a2d3c1e2851f024a0342008c0070a8e06c4017801109f605dc1b582e90a7a014c14b86db015a0374071819f179e117430b8bcf0aca118c2a98d45001d02b62a3829709f610dc0bb853d0a3e03ac275898d0282042c05c88d7160a2cdc0768c44802310dc0bb853d0a3e09b41b5838d0022037407180ac80230e340bb898d0022042c5308dad0c9e08cc5f083a8805f014c14b838d02ee151c0178171029207bc13684370a7a06ec280826f0372048428f84d901660f146c18128825b0ca43b24105820a25fc08288c3020a05fc1b1894b0a8e04b44818007065a112c27d824b13460a5c197412d8a4e2dfc6578b770e2e0de418c80530f4e260c4d1825319a203ac2738996820b04140a7812c83db0c94615414f91960dec003814f120e112c39289c312a2124466087650f0a0b644d781ec829f232c293835919622f5c4a882e10ec904b608288cb020a0dec0a78367025a27144238d2b0bfe121c6b489b4825b15044e289071a3604b44dc414f820a15ec0a78bd70eca1e143af87ef04d227144da852505b200b40f6c31713650416082817f0af607ac1bd81ed025203ac2a082e711760a0c4764129852e151c0b8802f02920c4413684370a0206e43218d6705a20a4c329812883db112c003400b80160db40bb862d04c602f45a786950d2e0e3409282c505aa0b5c0f6879908ce359c6d5827504510416082817f06c715ec0f5c725000d04160bf80070af6151c2258297065a03ac2a0824b09f60dec1b1852112da28b40f5810486c714141ab8979065f1244622432d88960a5c136854702e205240dc85cd0a020e341ce826f0166360a194c785075d0c5e0a480ea85c31e14016836685b313cc6cf42a98a662f6a124c2a3049101be037847a85470a8c26980e685470fec20384091589093e56786dd07ea2b1a124cbd1159908b6081872e801f103c0078b3f02b62a6a115cb250d05089625c84bf02d107c6274851483b31ca46b841c586a209f418b41b78eba14342ba41a18642334c595409f86ae027a023c3730a7e2d1c023419d8456352a0cac4330c7a180c11285f0831f0d943ea409f967a071404f418b88f211ec21f83dd08b906060c786d082db13dc69f410186e218a42cb86c681cf320c64c8403159d02be281819c80d305d41b781bc800f04040348007005e03ac27586d3015e27b418f88e7074a2882057c9c703b202ba056c571015a08ca057c9c70552233a04bc591079101a6073857b02ea0e1c003802f015e0dac14f87f501d60404369816d0f621bc44f68097087620546e2822d0d8218cc2d082e1024e04940344097932207b404b410182fe02be003802f02021b4c07584eb015e27b20b6c4eb005a15440b68491140904660ba81bd054a06da080c007107102be0578a2081cf001c01789370d1a286c073880d0272150c2a68cf10f4a0df43ca89e919c21afa073c0e7196a1e94406802c81cf2f3438d8a40815f239c16c89b4812f04144b3406985820e22016c5411b25001e04b84f90af601a43698523005e001c07584eb0a8215343d886f10f4a1e541c680af0202299c5fb865701ce04cc35184c70d7e0f3423e843f087a0464326814d17be335c31981030df61b040108d09031600b40f841198da60dcc1518a2c8203093c4d140af812e13e403486d30af60dcc291802f000e03ac27585410a9a1ec437887a7048e151c132837b020a0a5c5958cad072a25444ab832f065a1fd431284fb12da30ec24d81a1091a110c58280d3189d025e27c8c0d0af601a4369802f000e03ac275819507ae025c4d181810491025e29f852301d613ac2a0854d0f621bc43d3824706f62cac1cb8cad072a0c641978329065a025c469861113ae126c0d08431091a0a8438581130d1227aa04bc119012e07b429184eb0a8215343d586ed0ede1c1c3d382470f4a1e5442c89b90936068421a848d10661c2c066815902be27ac2628101015e209a04bc1ed119501a62a386db00d2001c291802f01d613ac2a0854d0f621bc43d387ef00a6208c1344069800e13e4291802f0af603ac27585410a9a1ec43788c0d012e065403481811059025e606802f01d613ac2a0854d0f621bc43d387ef00a6025c4d283cb132d0aa61d289e085470e5c19082a90a160a8c4a842a991960a8e3fa822d0a9d093e4a5850b1185092641483a5118506064d188c3074a1584190897e823307b44e1409789d615042a687b10de201a60348d1b195a278a034c37b1656))) (q (ReplayFast.packedGroup 6 0x1b5c36a8a0f1422238409a8a03027a030a06ec0e1126603744f340e193ce05444998dd3121a04244b08a07022a038209ac1510b9e263c0d3890d13ce0dec1ac83950ebe060c070411586fa05442958bdb0dae283a003c0070526094206ec0dd1405038636a8a1081bb05441be86d70daa283c00b8a1081b70df41ad8d128187069c486407381b60bf406180731ace07d408581468187036c061819f03f22fdc26d80dd04fa04fa06ec38b0d920a22061c0dd05fa01cc4a98d01028e042c1c58ae502f200640d781a90e72064c06140dd85fa0c9206dc2fd01b607dc0fc86f717ee347c5fb807305fa34540a5828d0c262e9206dc20103fe10b406d82fd026605440a586d503f2076c6b381a7139a0c6450888e1121a279c1ad848b06f20e443d089610ebe1bfc4d940db840207fc05c40cd826a0a7408a849d0c3902ee1ae86d70c3e036c066837d138a270c4dc852b01762f6c4a8801715fa32f44da40db86ba069c05dc9071372187c6e7871f0ff21c5c3af8715196a046c1ac89c51386346c12f879f0fae1f6c4bf89b512a217fc4d4828f07060b740f380bb01ba18245e6892b01b6038457a81c681bb0d7429a80dc84232ccc0cf8b8883d700b414141c785820c3401041c5805a10e414540b9849e0e1c05c83931591070e06b8bba832714d470e40158b4a005459f815d16b5052608d83a4828b085410d82ff0fc5050e4b3845f144504fe021847b033e043a090c33311ad043e2ac8bee821b0dbc4b940f389e22c9a021c36304e612dc021870d0db60d7431c83250cb2192463c80f307ca0f646318c330ce631dc2f785b50ce20f3a079c501021a31d2021c38d029206c41b1824704e61b4c31280430a02043408783b1064a0e9c63281c5091207aa021c1b10292189429f8373071a09cc0bb83d901e6051409f81430086048426684df0856070c0c68193011e0082090c3d9087e04840c68428808706c41398145064a067c09986d30a7e0dcc07e8363066e071c28c843f087a0484234818d17ee0f146b383970ec21c4c0b4811103261f1c0218210838f05dc28f874308f903ce0d881490c4a03cc0e34211852e08420e3c98d07b214fc0bb8429066e071c1308474838f146421e8469048503ce0d880fd06c6091c1cb87610e261d8c383898d019214fc03c818d01e6071c04d84e50c4105260d88149036209cc16783250a7a0d8c280810d046e173c36d8725052e30aa167c643028a14042fd402f805e0b3a1e4c7d90dd50a4e08d8292878b13944a6810c878317a428043af8c4e1a4a1d3c3a718b2316c2038c5c874f0e9c63283fd18dd0e9e20083fb18cd0e961ac8cd917ad0e7619183a687330df42fe8a4087270e1c1f88ad6870f093c05c840707de2b2a05cc40b081202e2127c24f0dba10341fb8c9284f319e413c4181870e0602080c53702010db61b683f9101e348a1c4c5a30c890db61fc836d07fe0f9c565436d958a0fcc63f41cd86d20732166c4a1025d06de09b8db3036e0b320a7c323029d0d9e244839886cb14d42e08a82865b14d422c41d98702033c0ec8460815b0cb4056816502c62a62196caa5172e05845a0402f865a0c143c3802e86c703f4190828304e700b41234007800e09ca1aec0070afd0d2e0038d50868b001c5aa4331800e2f8a197c00712490cb600389a08653001c24a4317800e2872189c007092d0c4600384f4860b001c4c042f1800e269a173c00713a10b8600389dc85b3001c4ef42d7800e284a167c00713290af60038a288577001c51542b7800e24d2155c00712510a8e00389408533001c4a74293800e26da145c00713550a0e00389be84eb001c4e0426f800e2552136c00712ed09a6003896884c7001c4ba4251800e2412125c007123509260038492848f001c479423d800e267a0f7c007147507b6003894283d7001c50541c5800e27fa0a8c007141904b623784c881cf0924128812d01ce0ffc644412d88162bea07ec00713ed03b60038b2c80df1bdc0378d04819b1edc4a340918a562f6a016c0070121002e2a28d10800f00b427c8007001502765fb865704d9001e2e78006805b151c0d8809d06420d54003802d0da6033451688f50a42047c27783970d421d843b289450e261e146bb83af062e283a066c09d0642001c01686d3055a07ac27c80cd074a092c0a485cc819b151c18888ed038a0e5c09680ea813b235c003802d0da627e40f6895d06ba1244156854703de27c42a8811f0f4e1eac3d4874f0dda1c4c0d7809d131203344e486110536145415e813b0d1227d4360826906610336003802d0da627e424885510f561bb41b980cd0d821a2414580ed13e903362ff86270c2e198c31d8150813b151c01688d70da627e40f6895d092207bc2a887ab035e27c437687a7048e1d1410f8491019a047c290835d000e00b436981750a760ab42a38e1d093212c425986890d1e1b042ff809d0cc608f431d863f0c7a0ad45e382cf038a03f406841ed91ae001c01686d313f212441b382630d120a2c4f841c58b9e052414b8501076207b2076c35d092215443d586ed0f4e1d3c1c68177028a190c35985e3038a0c4c064863b05320c645be866304720aea016c57b01da13e401680070b9e14244f88007132e23b468d87650f0a0b640a48a06805b03b4284852501d600b43d886f1104627c2076c00704de) (q (ReplayFast.packedGroup 6 0x2ed42108bbb0b6200c400f8bb900e62e7c03183cb00bb1df43e187b8800b000401f801f17722ec40ae816316e62d2403381030e5e357c0028d01034e09ca002cbb1000a007c5dc8163169205745b98103000205142108bbb082a2ed42d880770ef61cbc0c4818700ce00fc6af8db70efa1f0c3c68021009e0b9414f82db0e9a110453180830be60f545e1896b0abe176a002c01f1772058c5a4815d16e6040c0008145082a2ed43978187007e019c0108a5d00c601745cf8b1f033e024c1838d0080032ecc0188145003e2ee40458aef00022ed400280770ef61e7418884a9169236dc3b684fe80ef00c41e28144800b007c0a28bb301162bbc0008425176a16f41018b9e8003051400283d9000100160a2841b177601dc2c38145003e2ee43808d3116921ef43d78d59030a33cc5b98441076605742538bb102a60012045cbb3009e051400f808b163e023420d8bbb0f9a33cc3de83ad1706070a046cbb301162c7c00f814500622ed4212876d04062ec45cf80630b7a0f2c3bf87410b1a078c3d682e504ca1f645b9408b809e112404d8031028a0324463808b00020f645da408b80ba0fa41d8403181ae007c0458bb1011a2dcc0398b9f096e00040c880c1176a16dc01840d7811a2dcc0a2808b176212dc0008415176a035c6fb40c1896e00040278145176603045778191176a106c239813f177506460458bb1028a007c1e6876c818302345b9808b176212dc000801f17721ebc5a4820f0e022eea046c145003e2ee425d8bb508362eec20a8bb30b0e022c5d881ff173e16cc25b804f000211cc0e183cf0f761d9c09d82e2811712dc0008065009e051400f8bb914ba022c5da841b082a11cc5dd8bb3177e070c2c381630b5a156c1e78b4915de1efc01d808d0eb2008408388d50492064422080c08117051400f8bb9097212ec5e18b7303ca0c2c0458b9f0e7e018c2de83d683cb007c5dc84bb16e612dc6fb800082a70b545e040d7803e2ee425c84bb01ae2f0a0a2c01f177205145da82dd009d0516027801f177206dc13f8bb30e622eea09fc1c30ab5022e172830b0115035e1808b72811716345cf4085975e1eea00fc559003d020e06b834a80ef16b4018c473177d007e00f8d891769007e27d807701160f3409f8bb3009e007c5dd84b701060214123803102a61ddc67987cd15de02340a2802082a716c41e241458942007c0458bbb0b620f342c387770efa33cc3e183cf0386122469a80351692040c3234031848e022c5dd85b10b0e007c58f87df118e09cc3bb877d006233cc3e18b49079e00d42448d3480ef007c20f8aab00ee2ec40ac815f16e62d2413981e480ef007c20f8aab0822022c27d807704260854140855d028a0bf41918b7302a62d2402482cd09c5084e555804f163e03bc1234077803e107c5558411176a015c0458bbb0b6212dc1e587790eb2013c06b81ef0cee0c4c20c80f115dd007e0458bbb003e2aac144804e803f01dc5d8808b1776013c1c182f317662ed46c381ff17fa2f045cf8bc30cf20c6c0458bbb0b6612dc2688b73003e0bb46f5407781162eec18c804f07060bcc5d98bb51b0e2ff45e08bc30cf2084c2d7807711b612dc6a28b730b3e0bac5de86a90cc21e342eb408b85f22ed40458aab0846013c149857d1765022e027855905f22ed418683e7083a2ecc015805703de091c244802d01160f1c3bb8cf3076e162c2c78bbd1bca2f02045c5b90b6a022a1f4cd4d06510f9e17c8bb50bd60c3217cc559082e140212dc2f91bf903a6074825a87cb0ba41918ccc87af1df41e343d58b8e03520ccc545027232d43ca81990986032434d43d3828227c21b3c35906cd0f4664781b7194d02061f28080879f0f942ec432987ca0ca2189c3e506250ece1f283b287730f941dc43b587ca0ed21dbc3e5076d0c461f2831087970f941ea43c787ca0f4a1e2c3e5079d0ec61f283d0875b0f942ee424987ca0922061c40301850e9e20280c28727100406143918906030a1c4c48f01850e1e1ff80c287070ff4061436d8812030a1a6c4ed01850cce1fb80c2863b0fd4061430d87e6030a179c3f101850b761f780c2859f0fb406142c187d6030a14ec3e901850a4e1f380c2851b103406142898816030a13fc407018502761a6809c838b341c0e24097869a025a13ec4d90ad1078636a8272837f12240df41a186aa06820e0c1b3038106de1fd80c2828313c406140f393f209f451f835b063e04dc1bf8ce903c22eac3ae875f0ec2140c51b8cb50ea61fbc3898197160609fc48e80f3138606dc1798ce1134503ce0648137145a05044bc860f1442368447a80f3018505060ba80c906fe0da447a80cf134605040de427f84fe28b213ec6d503dd098661784bb09722e4a127cb8d185e12f4621407f80fe030a0aac4d70ed102b612781550159097e46b83211195076e01f81da84a3046c4f8424f815a20bc0ab815b153907d60fa816513c9090e54a824302ae0584553424396d62d0c0ad8a9e81cf039c21780c2846f071c4fa41f98902030a0fbca2d023624720aac15502ba056455041f5959a057455341db99760e241e341c789d227c20a8c2e1063a0a0a05cc42d0172030a0a3c679006504fe214836d018504d61d680c2822b2c342bc8b6a81cb10dc32b8bf7061211e40728a5081c30c8c31840dd8c162c82061c0dd02a2) (ReplayFast.packedGroup 6 0x1d7c3a287630e0e1bb413180430b9e0c5a021c24105f606fa018c09303de09cc0d880a5046a02cc1b18619006218ec5e385e303020d1c11584fb0b020cdc0e78d8100860824638865b18dd010e172804318de300456b82ff183e16dc12a404385ca196c2d68c7118062b6417f8255184100c605280b304e606c430c8363046a0b940188bc70bc6060411584fb0b020cdc0e78c7318a2329460282ff0412308c3fd8ada8063024c0f786c9014a02cc0d8853f048e010c39280eb045613ec18b848900620d3c0c680b70eb500c60cf8473006102ce04986da814b024c36d827303620e140bb83730176335c0598351011e0292059c093052e06c41b180b3178e0a9c152853f02ee010c1d4822b09f6147c615847105ea263205dc1b106c6024c0f7824701fa0e5c3b186ed04e6011c1b98297070a05dc527818504c6029468e85ab06a204bc68c818d01662f1c31d85cb01ba0c5c21b83af19dd02ce35982f7045635e2052c2530465024e0d7804304e606c4369863906ba0d8c27d822b18ea024c13a82bb023e2dbc0c28c53162a0a54339820504da32a411c8c06812709cc14180eb071e0af2042c4e911d9020e130824e806b00d43de8cf31a16146c1dc405f86860d0419e82150596086201bc38907222882002c0c10ab203042cb85950daa0014042859b0b32179c2f48581065a00dc049805f014a22d40418c9a80bf0cb436a820d00bd024e2c085e90bce165c2ca85990b36021400280c1006e1b54049820d0ee60d2412f8c6c812717a42cb8599010a024c2cd8581000a02942f38595018200dc36a834903ae0a7c0904037865a1b5405980c3190200dc5108135145900de02782350b8a1cd43b8872d18ca327415a803719362a2c0d980c50776288c05d86010d1621fc1b483e50dbe07f414789d3183a077c4c840c58c0e1f42061c32d0daa174c576814107a628c44b28a1681670cb436a80b315da288464d8c81026a15ca059c04f00fe02cc0618d2715a102ce64d8c81159a02cc3288b0c818317a400280850b320f041b180c0818705045188607142d0306052820d185102ce226823912cd029662c8c6501862aea049c0b3190902266128c27053a30aa015c02b19022b041998c7a805700ac06182cf192100ae563829d15990016105820f010a16642f48c39000a29cc62280890aaa031410580850b32083c2f48005188a29cc61c808904021554060802b014a0a1c11e80931321031615f84fc81831664105820f0bd200140428c450b2a155422c40938bd2083c0428093088216642ca8337020203144c280c30ab2111a049c5e90bce0214107820b012502ce56a80c31939024e049807f1565024e47a81350b2a23bc3038c4881132acc1678c3e810b02142f385e901120236510839111e9022e2ac8c3a811316542cc85e7010a0cb40f740858bd207e41c488e70bd20e2412385990b2a0cb2041c16515a102065458289152101de4b38cf512f501d64fc895d0c1627b2038c3950ebe1c5c6e7896d055228c2033c2511215018e0028c3b188a0e1c55a4061869a01fc0b5405d823e0af2003c007048e07ac170824b057a0d7c296816f0e2e1d7c3ed80fc80af010c1514055886e369436482de807f09cc178403182e202cc25e84b9173100ae0968070804f050409a8ac2804b2c2458783931619007e2e18dde800b00141b681b71561001655980c3187100060008aab000a2dcc00f815b17710016000801f17722aac0028bb30186109c00f8bb900022aac0028bb314ba01d4027816102ca2d245d8802715de11240788024804f040c02087eb0042023c6fe825b1b3500960008aab003e2ee40028bb3018605945d88073173e05845a4804f00ea00ac0128d1505ca0c041948bc30f161e242dd8cf30fba0ed41db84e91c0900960008aab003e2ee40028bb31a7e030a002c02517760004555801f1772166400287c5007d001600280011556013c00f8bb901e203bc5778b1f0f5e00fa002c0251776104c5da80011556015c00f8bb902c205945a48bb100e62e7c2de80270efe1be40028080804f00045558057078d009601380310f761f0c3b3802500a900c602e802700022aac00f8bb9051a00c42e98a5d0bb616142c18bc1177a10b40aa845708b62bda013c001003e174c2d98b9f00e6086a012c0011556009c01285d5169101566bf805d00aa2e7c0008aab003e2ee40b28073176101560008aab003e2ee4146805502c211ac365808116920994172822d030a0f22018c03100bb174c000801f01cd00c60008aab003e2ee4018874d007f05845a4403180022aac00f8bb9178216140188165176100c60188bb500ea0004555801f17720a340398b9f00aa16cc2ed87bb0ece1b2c0b082e516920124680819f018e36dc37581a7048d00c60008aab003e2ee414680570b6202142ed4005804a1752000c005028a000420a8bb508422eec2d8803f0062013c00f8bb914ba01745a4815716e6019c0398077173e1dec3bf877d036a018c3ce87c3062212ac08b811d17821b9c52580890042042c1d686610ed22ef202ec001007e01746af8005028a000420a8bb508422eec2d88031009e007c5dc8b7300c21df43e180eb09c21ee46c78bc080bb00140a28001082a2ed42108bbb0b62013c00f8bb905aa2f040418b7300ba0182041c00505aa2f040a28001082a)))) (q (q (ReplayFast.packedGroup 6 0x170c002403b820e1aec3978041007d00de030843706a60c22019c92f03b22622017c35906b6247a012c3c3011a03340228e030ace158c40340238b7e001200fc047003e00bc2528100803f008c362801f006600ea00fc01f008e00f41ef806b004a008c362859d00fa011c2ff80371c16021c33586730d3218e431b80511b2e04341ce81ad0cfa089c03788d505a203ba012c03b00d6009401180518d8a01f42ff86390c6e0da402180f48077007c023803c806701ac16383e2804b011c01286731889009637a8023816600ec2b18047003e167c073806b07c603042d0858100fa17fc01b80871b8e382c0278033004a008c0288635046a043469d872d0e661c4407a84db03662a2c6408b9b16d605fc2f084ad039203fc0918b3b01420162059c03b008e007c2cf8673016503d60a0810e81df240c4d28b19132d00ee023801f007619cc01e83a1016500ee00f8047007600f635a80e6807700dc1d0806b003e01f4023803b062a136c52885131b8e00f4028863501de17841a182591069014618a804709b601ac5288513007a382c03e8051035205dc2f08643034a19ec3088325023d03be3178bf90b5100ee00f804700d603d4317863306e203bc04380338182008c01e803b006503d603585f50be611e439e8e0b05de008c01e80c10067013c07a8c9f16d6320433c84ad006503d60a080f50726321c0a38b68805f011c02a83a1005d04060158055041a0402081c1350282320202ac11900a904060818100823b00ac01c802b018b1cf434e402b80560314015811d15860a4c564411d80560c341c38c7c8233047413f8118823b047416e81b718fd047608e8c82823f3164633839318c9047614e8c928233015418e839318f5045e030817b19bd030606083d104fe0e0c646410f922a285c518875111d9040e08182dd036e30da081cc3f053a30e2080cc41188a0a4c61d405580aa320463e82f31911015602a8c910582326202ac2930706325a000c055000103a6074800081fb0cb40004015802a0002077c1db000103b60878000819b064c00040cb86ca0002056c16d000102960c18000813f1dd4000409785be0002049cbe5000102365418000811713dc00040898dae0002041c1a7000101f62ab800080f714e400040618a6a000202ec4a30005016e6f980ac8023000402d81e706de069c0ba838b037a00441818bf7012e195c67f8559000214e40ba881a80b7089c147838b05a5015e36a8000808f15640004037806e0234473403f99f20002017c0010ab202e2000c001048d00b65ed852b1275001e0d9859104f22332002c0050bd9000604987e501fa00b402b80eb00c20e5c3af87610fde1c4c0f58001000e00fc1cf802f010500fe0d781ef05761bcc2e782d6806301fc1c480fa800f00040f5802d00c2001c0d7402f827607c2003c05d006200b41928101007e0e5c3af805701d603341aa87610e2629545ad8a57051e011c5a582e104c604ec14d8379096a059c19d86a50d4e01ec1118221038100060d7802d0062001c018802d007e01841cb81eb00fa022c017832506620d543af8b4f052e011c000823d1ace2d6c5368a69042230441578266805f00b403081ef072e01f40f5875f007e06bc0188089000e00bc14d81af00620cc41aa81ef169e0a5c07682b1043e016c15d40898662022404180a50562027a045c07d03d600b403081ef007e015c075813b01120dec0458083035e02941588031013f2d3c137408b80ae03ac09d8089026601f40168061035e0dec0f783970eba1d2c01f8031131a06c40648b4f19ae09bc04d809f1ae2197432a407d83de00b403083970ec61c1c3af87ef0e2e00fc02b80eb00fa04cc09d808b038a33d4125808319ae06bc04d82451065020e07781ec80fb0c5c03e8031035d01f6016806103d608f436d81ef072e1d740ca875f0e2e0714125848900ae03ac06687630dda1c1c01f8cd70136195407d80cb00fa0b8425a87a10d4a09ac0ee86050cc501860a8832100620aaa01fc1af022200b402b80eb00620544030828b007e0e5c09d87610e260d140b4406180620b8408b8101030a00b401881510222015c07581ef01fa0a6c09d898d072e0de4117875f0ec61d8435186a70e9e1bb43898bc700c2059c0b482250c7611cc03e84e515d2020c078827b0cca08d40814117805a00c402b814d1abd040e1aa81a1057216443d18d0f0bb5040601681ab0062001a077c03105b1015e3f2805681db09b414c878704d101566d0819f00a903a65418e1d086e33e435b870f0d3e03946b180e9101102360fc808c81c70a3413f8ab281af2adc623836d189903066508c8507263272059c0c1016503161b682dd036e2afa040c081018a2a3c1468a42818b0db413f8a468103020452240c386fa038c0cd40bb86fe204a045c2b700620b9a044c32f00620c1200ac08b14fa02ec00a820f0112058c0ae80c3155a2e2c14e8b8c81872d7c14e8b5c8117022c64580c1818206dc1c98c46818330e413f8c3c81173134622838305e6022c1778c40817729f461d801518820a4c622401580d6299470581a7010e371c107820317ca005419f833d12a6136c18740b3987631341c18c44814b092c6b081ea8087371c59440318062010c3648bf68087024c0f782470db60d8c0d88373006203f41cb8bc702ee079c139811901da) (q (ReplayFast.packedGroup 6 0x3ac27086c901d90206023800b010204e409b80eb010a00e44e985fb00190216003804703ea014c064800c8103011c003800b126e00e40fa83970ebe1fbc03fccf500fb18944a340038286000a03ac367000500c6018800280e70374001406f8712000a032c07f0005017e120800280bb1c2400140559a0e000a029c6ef0005014609e8002809f2bfc001404b95ba000a022c0891bb9010e07c80028083033c001403f8152000a01ec0a7000500e62448002806f022451f403381f6000a015c0f10005009e04489f8804b02244bc401d81122472009c0891441002e0448003000e25141be8dd3123a01ec07989e100ae28fc1ad801306de003c4d183951a22002c067875d0a0603ac65a8afd0d66065c2ff8047026635a42708097144228b41f0807f0086027c01340138006022402b8a3f06b60df44bc839515fe1d745108cb5179a03ac004c02b000b011c0024007811227e44978089000600944f68489000e257403a80a90012015c32b89fb0c6a011c0c785f91622326c2e98361072500260018989003a033c1c080ae800f015c00181a9004a27b424489fb0a5e181c003807f0012004c4c480cf14920cac07c85450c761c0c07585e3196a02ec4e4401386de024c0ba81bd0022007c162400993da026c05b80b1003a0e2c32b8011044e00242b84007800606a401289ed13f6181c297836f091205d4003809b016e004c00e838b037a004457280df0139007600180f71311004e0d4836f004a05d404583d903aa007432b81bd001e11ec320847e800f06a401289fb06de024c003808b07b2004c092812703aa007432b80df03150076001802513da26242b580cf0656019431d80948027004400e856a800f0dbc049811113da03ac009800301d604e42a286070a5e12244f8823709360e3c35f84c3135a1a8c2dc8bf71312033c1c080f706561c842a480a30c7a001c0e5804e804b06a40ba8025017a2d3c02b811113f60334084803f093200ac1d589f1046e03ac29584b103321e3a012c089000606a44ae8175019a00941c480e500fe262414b80cf15662fac59a4025835200ac0d480eb02ea033424c89f1046e066401287ed064e015c5e289fa804b15145208131004900ae0ba80cd086e01ec07f86b304ba127c19a8096804b000c4f88139038e1b0c26186a3079a2fdc184863b0065003e0ba800e8047285c4f689910a5a0522010c089145a07dc48e89f91a2e268a00cc9c512f6288c1cb8529039a20aa009c0890f2e1e6c3f7872b179a29044fc89ed064e015c57989fa8007235c02b8089002623e41ad88f50006239c67a87f90de200643e7893a8033004c080808911ea000c47388f919ea1fe437887f70e3a004c0be8803040e006406080e10209006604488f50006239c47c8cf50ff21bc405588031a3622cc4628883117d004e04488f50006239c0098dcf0e3e1fe467a88f8802722b447c801306fa035a009c0890006239c00b88f4801f332c0084009844e07a414782848007011c002800301fa0ef41df80091ad206740d48177001e017401b8bc6801f10dc13b81b9037500260448047000a000c07e83bf077a023402b8061086e22ec1598009019634e40d48df908ee36844c68019011e0e342e78d450746031c3728351052e0dd4028805e8013011c002800301fa0ef400980eb01ea03fa001c089008e001402b84370012000c45d870f025623c400981a90112001421b812b00c2173c077803b052e0ea4085800e800700240238005086e018400183d907ba0f6c30d807d0042008c0bb838d0b9e03bc13b86e500e6093401d82c88047000c023800507b20f741ed861b00fa06a4010c8f1008e0014030843702ea020c40f80bd169e0dbc3728085045200fc0888d1906a20ba41bb88b102421c82001c62b0012235c023800500c210dc34e83090056195c366800300ba0efc0dc81ad035203346998b4f06de127c34281111a3223c4126811307ca021418c88b109961c82004c047000a015c21b80090d3a0c2441d80650cae1b340d680cd004218ac30d805d0d0a01cc01f83bf045206e40508350804302243348d6300a900260448047000a015c1ec83dd07b61054478803f0072002445d870f002602fc00c803c8027235c041806f1161002605a861b00fa0082002c025000a012c01f8b130239001604480050612008c05c40058112015c030800501ce02046c58b17019a002426b8013093e0f7c1cd861b01d1009604480fd011a1cec02280c5010202e4066802501ca12841f08053042e0a5c02040c5811a2c4c04680fd008a0312080c083115503fe0458061086e36846dc83d90002097431181d081a3034449540b3816622c2038c35900e100d62c9803480130efc004405d82f2017207ac08b0ba1004e26a801280ab109402a40ef82ee147a071c08b129901f60bc807c80c719f44754015802a018a06cc09f008e040a06bc083116102ce059892e81a70c844e240d1873e205c49d40c191a224244ec89cf027a2752059c94715fe24da050c36f03510036045856c80130034004856e80a701140294087846e14c44fa407d8946033202ec06100ba3872039c0d304ad01be2a2806b8272030a02cc14b0c46042c26e40418082035a015c427005500a62c4802880a3003c03980d88083038c55a82891889004e528801301a100f61d48116800b) (ReplayFast.packedGroup 5 0x1c0058011125a24dc1bc801700510046003800b00220a7c00c8937003e23ec02b89470166005c49080690345007e005805100510066003837d0056003c00580170072004415681ad035200341b5805712f6007c381875d0f1e220c4d280411462010c06c801900f202b4075401f800e0df465a874b179a03ac45c85e305d2007c4d2402b800e0df4008805714460d6c3e7875d196a1d2c5e680eb035a06a41b588b90bc60ba44c8801f8c7608740208270802300ac0038011136a0d543e7875f0fde015c5118a81142d0046003802b06fa007c005803900ba005c02b89c5123e003400889a5102e0c8402080eb00a601e405680648057007c49b8029000e002c00b80510346004447d401f800e007c49b8921009e00a602b8946803f007c4b389b5000e0df40058cc10eba32d45e6832101d6015c45c8a230562264200fc00706fa002c00b800f00ae25ea007c00b0072001c1ab8cc10c1600fc3af87630e8a1e0c38386ed047e017c228803300e6199c0d983390446161c1d385ad0bb61ef401a8cf31a161ed450080290d1e0682006c00d003e052c00380eb0266002c007862501120df41cc8bcd0a8a005c18c80d30e46030c14f87ef00ee044c3a6839c801f003400f814b026624dc312800e803f003409980070016007c01c806f126e022c1ec8057001e274c14880c903e61b2423d401f808e007c03c80650056146424f812a80571d542cc817500f6147c37e80e2803f001c006817500f6002c015851f0092011417783d908da007c04c404980f605d428f843f087a13742d386b30d5e1b244a980d508f60324036805308ca1842015c007001a04cc26b84d917ce1894064805900860224381837d1b69003603e807900ca011c01580eb009200ac075807d00ca002c01c8937001a1acc04b402b809a011c03e8079000e002c03f8039005624dc1cc831902ca016c575407f809a011c03e8079000e07d45cd839909d224ea026c07d000e002c0ac83970ebe1fbc02680eb027201fc49b404d80fa019403c800b009a00e449b83d901090136045804984860124026407d8016011c03e806f19161b8c121407d800e002c03e808106fa02340068625011d003600389d3063e0a441cc80c9001a03aa047c039002e2a9c5c7882b04122e52046c00b00fa0204312800f00720232007c00706fa002c511835b106e0e544b3875d001e32d44c88041032d02361728aa7171e0bbc0fd8b9917522e1a040c007001624dc01c8aa7171e08245ca808d095d01f6003800b01020bbc042807d011b1894044c937000e002c4a380b3002e248400781a280fb24dc4968379002e01f2042c0470272))) (q (ReplayFast.packedGroup 4 0x2c001800906b2265c5eb875f014a0032007c011001e001c00580090236373c29682310e320e940b983190f2625fc0e6829f047603aa008c0070106002c01080090022046c29683a502e6252c4bf804b03c22692008c0070106002c0108009132e0dec02b8070801f002c001800906b2074c1ca875f0e2e02946e7800d80ae28c2005c0070b9e000e0238009000e020c00180210016008a001c009000e020c001800b00ae303401b804f0049002e02a87170ebe00f401c8075072e05940af81148007001c041801300ae30340014009800e009c041890b001227b4028800a80130024005c05713f500260038083121627c4296806700c2009c0528a770fae1c1438c85ff0f2603f43c883ab0136021c0008030800f06a402b800f128e0034003800901d605d406680111242002c5fb851704fa053c068400b8016001c0d1802c802300340038d69058617fc49d81a30fe5003e003800d001203ac0ba80cd0a8a003c00d806b102e0e644f1897b138a0c64428839d0396018c666400f81b6001a006c0070016004400c800f13a606a400681370522006c06480410a8a264407580570cae288c0238ced106e00541478966801f06a4003801906fa003c00580170022015c4f1882b12f60a4465680c900821d744d28bf70cae1d4c09480688033) (q (ReplayFast.packedGroup 2 0x2400e8057123e013c00b88ff06f6303448140018012001c04180030016240c0008bd700ae00ba000c75f0fde001c04180030002015c48f4001800e05dc0018083019a00ec48a801d00160004004890306f610dc030839f0a5602446ae890711fe1a240e582a11b79000600080048017173c0034003801e) (ReplayFast.packedGroup 0 0x6001c04180011222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22600 : (runProg 6 (evenMask 217) (s22600,get4 s22600 0) p22600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22600 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4016 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1024 84),Z5757,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1832,Z7546,Z1832,Z1832⟩,Z2736⟩,⟨⟨(R Z164 u20 20),Z4602,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1193,(R Z6482 u24 24),Z1193,Z1193⟩,⟨Z2042,(R Z7741 u104 104),Z2042,Z2042⟩,(R u113 Z2933 113)⟩,⟨⟨Z429,Z5109,Z429,Z429⟩,⟨Z1396,(R Z6971 u24 24),Z1396,Z1396⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3385⟩,⟨⟨(R Z694 u16 16),Z5527,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z7315,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2522,Z3656⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4210 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1860,Z7613,Z1860,Z1860⟩,Z2774⟩,⟨⟨Z256,Z4703,Z256,Z256⟩,⟨(R u93 Z1286 93),Z6757,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z7805 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z478,(R (R Z5219 u60 60) u124 124),Z478,Z478⟩,⟨(R u12 Z1425 12),Z7084,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2330 45),Z3460⟩,⟨⟨(R u80 Z756 80),Z5579,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2555 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4378 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),(R Z5982 u24 24),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R Z7653 u24 24),Z1924,Z1924⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R Z295 u72 72),(R Z4814 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,(R Z6840 u104 104),Z1336,Z1336⟩,Z2210,(R Z3182 u64 64)⟩,⟨⟨Z555,(R (R Z5304 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1486 93),Z7177,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2383 45),Z3506⟩,⟨⟨Z900,Z5645,Z900,Z900⟩,⟨Z1754,(R Z7509 u24 24),Z1754,Z1754⟩,(R u113 Z2603 113),Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4470 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z6366,Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z7698,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2852⟩,⟨⟨Z343,(R (R (R Z4865 u60 60) u72 72) u124 124),Z343,Z343⟩,⟨Z1358,Z6903,Z1358,Z1358⟩,(R Z2240 u111 111),Z3319⟩,⟨⟨(R u12 Z580 12),(R (R Z5470 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),(R Z7231 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2505 49),Z3616⟩,⟨⟨(R Z958 u20 20),(R (R Z5702 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1809 103),Z7527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2660,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1032 84),(R (R Z5776 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1836,Z7554,Z1836,Z1836⟩,Z2749⟩,⟨⟨Z194,(R Z4654 u106 106),Z194,Z194⟩,⟨Z1198,(R Z6601 u104 104),Z1198,Z1198⟩,⟨Z2046,Z7748,Z2046,Z2046⟩,Z2946⟩,⟨⟨(R u65 Z446 65),(R Z5131 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z6993 u104 104),Z1404,Z1404⟩,(R u45 Z2302 45),Z3397⟩,⟨⟨(R u80 Z710 80),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R Z7332 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2526 49),Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4242 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),(R (R Z7635 u24 24) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2778⟩,⟨⟨Z263,(R (R Z4723 u60 60) u124 124),Z263,Z263⟩,⟨(R u93 Z1299 93),Z6772,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z7824,Z2151,Z2151⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z506 u76 76),Z5242,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1469 29),Z7088,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2334 45),Z3465⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z5595 u60 60) u124 124),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2574,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4411 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z6054 u24 24),Z1125,Z1125⟩,⟨Z1937,(R (R Z7662 u24 24) u104 104),Z1937,Z1937⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z300,(R Z4829 u72 72),Z300,Z300⟩,⟨Z1343,Z6849,Z1343,Z1343⟩,Z2217,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z560 u76 76),Z5425,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R Z7203 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2456 u64 64),Z3534⟩,⟨⟨Z908,(R (R (R Z5660 u60 60) u96 96) u124 124),Z908,Z908⟩,⟨(R Z1762 u106 106),(R Z7514 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2613 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R Z6449 u24 24),Z1161,Z1161⟩,⟨Z1975,(R Z7707 u104 104),Z1975,Z1975⟩,Z2867⟩,⟨⟨(R Z347 u72 72),(R Z4874 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,Z6923,Z1369,Z1369⟩,(R u12 Z2246 12),Z3328⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5489 u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z7249 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3620⟩,⟨⟨(R u84 Z968 84),(R (R Z5718 u96 96) u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,Z7532,Z1820,Z1820⟩,(R u84 Z2670 84),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4146 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1036 84),(R (R Z5786 u60 60) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1846,(R Z7567 u24 24),Z1846,Z1846⟩,Z2756⟩,⟨⟨(R u65 Z227 65),(R Z4666 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1231,Z6630,Z1231,Z1231⟩,⟨Z2050,(R Z7769 u104 104),Z2050,Z2050⟩,Z2965⟩,⟨⟨Z459,(R (R Z5162 u60 60) u124 124),Z459,Z459⟩,⟨Z1409,(R Z7011 u104 104),Z1409,Z1409⟩,(R u45 Z2312 45),Z3417⟩,⟨⟨Z715,(R (R Z5556 u60 60) u124 124),Z715,Z715⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7336 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2531 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4326 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R Z7639 u24 24),Z1871,Z1871⟩,Z2782⟩,⟨⟨Z281,(R (R (R Z4781 u60 60) u72 72) u124 124),Z281,Z281⟩,⟨Z1316,(R Z6819 u24 24),Z1316,Z1316⟩,Z2158,(R u127 Z3043 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5271,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),Z7093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2338 45),Z3491⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z5608,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1730,(R Z7501 u24 24),Z1730,Z1730⟩,(R u49 Z2578 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4442 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,(R Z6186 u24 24),Z1135,Z1135⟩,⟨Z1947,(R Z7669 u24 24),Z1947,Z1947⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z322 u39 39),(R (R Z4842 u72 72) u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1347,(R Z6858 u104 104),Z1347,Z1347⟩,Z2224,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z564,(R (R Z5440 u60 60) u124 124),Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7207 u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2460 u16 16) u64 64),Z3566⟩,⟨⟨(R u84 Z923 84),Z5675,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1787 u39 39),Z7518,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2617 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4537 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z6458 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),Z7713,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u128 Z2877 128)⟩,⟨⟨Z366,(R (R (R Z4891 u60 60) u72 72) u124 124),Z366,Z366⟩,⟨Z1382,Z6948,Z1382,Z1382⟩,(R u12 Z2257 12),Z3339⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5496 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z7307,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2513 113),Z3639⟩,⟨⟨(R u84 Z972 84),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z7536,Z1824,Z1824⟩,Z2705,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4179 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1040 84),Z5803,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1853,(R Z7580 u104 104),Z1853,Z1853⟩,Z2769⟩,⟨⟨Z244,(R (R Z4698 u60 60) u124 124),Z244,Z244⟩,⟨Z1254,Z6748,Z1254,Z1254⟩,⟨Z2083,(R Z7797 u104 104),Z2083,Z2083⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u12 Z471 12),(R (R Z5180 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,Z7054,Z1413,Z1413⟩,(R u109 Z2322 109),Z3454⟩,⟨⟨(R Z746 u16 16),Z5572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7362 u104 104),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2551 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5860 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R Z7644 u24 24) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2786⟩,⟨⟨Z291,(R Z4809 u72 72),Z291,Z291⟩,⟨Z1328,(R Z6826 u24 24),Z1328,Z1328⟩,Z2197,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u12 Z519 12),(R Z5292 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),(R Z7120 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2359 109),Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z7505 u24 24),Z1736,Z1736⟩,(R u49 Z2589 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4457 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,Z6238,Z1142,Z1142⟩,⟨Z1957,(R Z7689 u104 104),Z1957,Z1957⟩,Z2840⟩,⟨⟨(R Z326 u39 39),(R Z4859 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1354,Z6864,Z1354,Z1354⟩,Z2231,(R u128 Z3304 128)⟩,⟨⟨(R u12 Z573 12),(R (R Z5457 u96 96) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1503 29),(R Z7215 u24 24),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u128 (R u80 Z2480 80) 128),Z3591⟩,⟨⟨Z934,(R Z5691 u106 106),Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z7523 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2651 u20 20),Z3830⟩⟩,⟨⟨⟨Z141,(R Z4546 u96 96),Z141,Z141⟩,⟨Z1179,(R Z6467 u24 24),Z1179,Z1179⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z7727,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4901 u60 60) u72 72) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1392,Z6952,Z1392,Z1392⟩,(R (R Z2290 u76 76) u106 106),Z3359⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z7311,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3645⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1828,(R Z7541 u104 104),Z1828,Z1828⟩,(R u113 Z2720 113),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4022 u72 72) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1025 84),(R (R Z5758 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,Z7547,Z1833,Z1833⟩,Z2737⟩,⟨⟨(R u84 Z177 84),Z4604,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1195,(R Z6486 u24 24),Z1195,Z1195⟩,⟨Z2043,(R Z7742 u104 104),Z2043,Z2043⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z5112 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z6974 u24 24) u104 104),Z1400,Z1400⟩,(R u45 Z2297 45),Z3392⟩,⟨⟨(R Z695 u16 16),(R (R Z5529 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z7316,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2523 49),Z3672⟩⟩,⟨⟨⟨Z35,Z4218,Z35,Z35⟩,⟨(R u29 Z1051 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1864,Z7614,Z1864,Z1864⟩,Z2775⟩,⟨⟨Z260,(R (R Z4710 u60 60) u124 124),Z260,Z260⟩,⟨(R u93 Z1287 93),(R Z6767 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z7806 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2999⟩,⟨⟨Z484,Z5229,Z484,Z484⟩,⟨(R u84 Z1441 84),Z7085,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2331 45),Z3462⟩,⟨⟨(R u80 Z758 80),(R (R Z5581 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7491,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2556 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4394 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),(R Z5998 u104 104),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1930,(R Z7658 u24 24),Z1930,Z1930⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4823 u60 60) u72 72) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,Z6841,Z1337,Z1337⟩,Z2211,Z3183⟩,⟨⟨Z556,Z5305,Z556,Z556⟩,⟨(R u93 Z1487 93),(R Z7180 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2386 45),Z3527⟩,⟨⟨Z901,(R (R Z5647 u60 60) u124 124),Z901,Z901⟩,⟨(R Z1759 u106 106),(R Z7510 u24 24),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2604 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R Z6370 u104 104),Z1147,Z1147⟩,⟨(R Z1972 u104 104),Z7702,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u103 Z344 103),(R (R Z4869 u72 72) u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1359,(R Z6905 u24 24),Z1359,Z1359⟩,(R Z2241 u111 111),Z3320⟩,⟨⟨(R u12 Z581 12),Z5475,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1508 29),(R Z7235 u24 24),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2506 113),Z3617⟩,⟨⟨(R Z959 u20 20),(R (R Z5705 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,Z7528,Z1815,Z1815⟩,(R u84 Z2664 84),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1033 84),Z5779,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,Z7557,Z1837,Z1837⟩,Z2750⟩,⟨⟨(R u1 Z195 1),(R Z4655 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,(R Z6602 u104 104),Z1199,Z1199⟩,⟨Z2047,Z7749,Z2047,Z2047⟩,Z2952⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6994,Z1406,Z1406⟩,(R u45 Z2303 45),Z3399⟩,⟨⟨(R u80 Z711 80),Z5542,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7333 u24 24),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2528 49),Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4243 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z5845 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,(R Z7636 u24 24),Z1868,Z1868⟩,Z2779⟩,⟨⟨Z267,(R (R Z4761 u72 72) u106 106),Z267,Z267⟩,⟨Z1304,(R Z6794 u24 24),Z1304,Z1304⟩,Z2152,(R u127 Z3037 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5244 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1470 29),Z7089,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2335 45),Z3467⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5603 u96 96),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1712,Z7495,Z1712,Z1712⟩,Z2575,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6114,Z1127,Z1127⟩,⟨Z1940,(R (R Z7663 u24 24) u104 104),Z1940,Z1940⟩,(R u127 Z2822 127)⟩,⟨⟨Z303,(R (R (R Z4835 u60 60) u72 72) u124 124),Z303,Z303⟩,⟨Z1344,Z6850,Z1344,Z1344⟩,Z2218,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R Z561 u76 76),(R (R Z5428 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z7204,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2457 u16 16),Z3536⟩,⟨⟨(R u84 Z920 84),Z5663,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1763 u106 106),Z7515,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2614 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4518 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z6450 u24 24),Z1167,Z1167⟩,⟨(R Z1976 u104 104),(R Z7708 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u128 Z2868 128)⟩,⟨⟨Z354,(R (R Z4883 u72 72) u106 106),Z354,Z354⟩,⟨Z1370,Z6925,Z1370,Z1370⟩,(R u12 Z2249 12),Z3333⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5490 u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1532 93),(R Z7265 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113),Z3632⟩,⟨⟨(R u84 Z969 84),(R Z5720 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,Z7533,Z1821,Z1821⟩,(R u84 Z2673 84),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1037 84),(R Z5797 u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1847,(R Z7568 u24 24),Z1847,Z1847⟩,Z2763⟩,⟨⟨(R u65 Z232 65),Z4678,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1234 84),(R Z6719 u24 24),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2051 u39 39),(R Z7770 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u12 Z460 12),(R Z5173 u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1410,Z7017,Z1410,Z1410⟩,(R u109 Z2314 109),Z3434⟩,⟨⟨Z722,(R Z5566 u106 106),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7341 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2532 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z5854 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z7640 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2783⟩,⟨⟨Z282,(R Z4800 u72 72),Z282,Z282⟩,⟨Z1321,(R (R Z6821 u24 24) u104 104),Z1321,Z1321⟩,Z2159,(R u127 Z3044 127)⟩,⟨⟨Z512,(R (R Z5274 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1474 29),(R Z7107 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2339 45),Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,(R Z7502 u24 24),Z1733,Z1733⟩,(R u49 Z2579 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4446,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,(R Z6187 u24 24),Z1137,Z1137⟩,⟨Z1948,(R Z7670 u24 24),Z1948,Z1948⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1348,(R Z6859 u104 104),Z1348,Z1348⟩,Z2225,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u12 Z567 12),Z5441,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,Z7208,Z1500,Z1500⟩,(R (R Z2461 u16 16) u64 64),Z3572⟩,⟨⟨(R u84 Z924 84),(R (R Z5677 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1788 u39 39),Z7519,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2628,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4538 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,(R (R Z6462 u24 24) u104 104),Z1175,Z1175⟩,⟨(R u103 Z2022 103),Z7714,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 Z2881 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4895 u60 60) u72 72) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,Z6949,Z1383,Z1383⟩,(R u12 Z2260 12),Z3351⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5499,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1536 93),(R Z7308 u24 24),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2514 113),Z3641⟩,⟨⟨Z979,(R Z5738 u96 96),Z979,Z979⟩,⟨Z1825,Z7537,Z1825,Z1825⟩,(R u113 Z2708 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4180 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1041 84),(R (R Z5804 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1854,Z7581,Z1854,Z1854⟩,Z2770⟩,⟨⟨Z247,(R (R Z4699 u60 60) u124 124),Z247,Z247⟩,⟨(R u29 Z1255 29),(R Z6752 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z7798 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u12 Z472 12),(R (R Z5184 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1414,(R Z7060 u104 104),Z1414,Z1414⟩,(R u109 Z2324 109),Z3455⟩,⟨⟨(R Z747 u16 16),Z5573,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7370 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2552 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R (R Z5863 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),(R Z7645 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787⟩,⟨⟨Z292,(R (R (R Z4810 u60 60) u72 72) u124 124),Z292,Z292⟩,⟨Z1329,(R Z6831 u104 104),Z1329,Z1329⟩,Z2198,Z3158⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R Z7145 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2363 109),Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5638,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z7506 u24 24),Z1737,Z1737⟩,(R u49 Z2590 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4458 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,(R Z6246 u24 24),Z1143,Z1143⟩,⟨Z1967,Z7690,Z1967,Z1967⟩,Z2841⟩,⟨⟨Z340,(R (R Z4861 u72 72) u106 106),Z340,Z340⟩,⟨Z1355,Z6865,Z1355,Z1355⟩,Z2235,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u12 Z574 12),(R Z5459 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1504 29),(R Z7227 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨Z936,(R (R Z5695 u60 60) u124 124),Z936,Z936⟩,⟨(R u103 Z1797 103),Z7524,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2652 u20 20) u60 60),Z3847⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4556,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1184,(R Z6470 u24 24),Z1184,Z1184⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z7733 u104 104),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5070 u60 60) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1393,Z6953,Z1393,Z1393⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3375⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5506 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z7312 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2518 113),Z3647⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1829,(R Z7542 u104 104),Z1829,Z1829⟩,(R u113 Z2726 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),Z5759,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1834,Z7548,Z1834,Z1834⟩,Z2746⟩,⟨⟨(R u84 Z183 84),(R (R Z4610 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1196,Z6541,Z1196,Z1196⟩,⟨Z2044,(R Z7745 u104 104),Z2044,Z2044⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z440 65),Z5122,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z6975 u24 24),Z1401,Z1401⟩,(R u45 Z2299 45),Z3393⟩,⟨⟨(R u80 Z708 80),(R Z5533 u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z7318,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2524 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4226 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R Z5838 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u104 104),(R Z7633 u24 24),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2776⟩,⟨⟨Z261,(R (R Z4711 u60 60) u124 124),Z261,Z261⟩,⟨(R u93 Z1292 93),Z6768,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u106 106),Z7819,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3015⟩,⟨⟨Z491,Z5230,Z491,Z491⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z7086,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R u45 Z2332 45),Z3463⟩,⟨⟨(R Z776 u111 111),(R (R Z5584 u60 60) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2557 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z6002,Z1122,Z1122⟩,⟨Z1931,(R (R Z7660 u24 24) u104 104),Z1931,Z1931⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z297 u72 72),(R Z4826 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,Z6842,Z1341,Z1341⟩,Z2212,(R u128 Z3195 128)⟩,⟨⟨Z557,(R (R Z5307 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1489 93),Z7181,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3528⟩,⟨⟨(R Z906 u20 20),(R (R Z5650 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1760 u106 106),Z7512,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2605 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4502 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z6378,Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R Z7705 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u103 Z345 103),(R Z4872 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,Z6918,Z1360,Z1360⟩,Z2242,Z3325⟩,⟨⟨(R u12 Z585 12),Z5476,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1509 29),(R Z7240 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2507 113),Z3618⟩,⟨⟨(R Z960 u20 20),(R Z5708 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z7529,Z1818,Z1818⟩,Z2666,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),(R (R Z5780 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1838,Z7559,Z1838,Z1838⟩,Z2753⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R Z6603 u104 104),Z1200,Z1200⟩,⟨Z2048,Z7751,Z2048,Z2048⟩,Z2953⟩,⟨⟨(R u65 Z452 65),(R (R Z5154 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R Z7009 u104 104),Z1407,Z1407⟩,(R u45 Z2304 45),Z3401⟩,⟨⟨(R u80 Z712 80),Z5545,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7334 u24 24),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2529 49),Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),(R Z7637 u24 24),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2780⟩,⟨⟨Z269,(R (R (R Z4765 u60 60) u72 72) u124 124),Z269,Z269⟩,⟨Z1307,(R Z6798 u104 104),Z1307,Z1307⟩,Z2156,(R u127 Z3038 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5255 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),Z7091,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2336 45),Z3488⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1723,Z7496,Z1723,Z1723⟩,(R u49 Z2576 49),Z3762⟩⟩,⟨⟨⟨Z87,Z4422,Z87,Z87⟩,⟨Z1128,(R Z6122 u24 24),Z1128,Z1128⟩,⟨Z1943,(R Z7667 u24 24),Z1943,Z1943⟩,(R u103 Z2823 103)⟩,⟨⟨Z306,(R Z4839 u72 72),Z306,Z306⟩,⟨Z1345,(R Z6856 u104 104),Z1345,Z1345⟩,Z2219,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z562 u76 76),(R Z5432 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z7205,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2458 u16 16) u64 64),Z3542⟩,⟨⟨(R u84 Z921 84),(R (R Z5669 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,Z7516,Z1765,Z1765⟩,(R u113 Z2615 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4526 u96 96) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),(R Z6451 u24 24),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2015 103),(R Z7709 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u128 Z2871 128)⟩,⟨⟨Z357,(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),Z357,Z357⟩,⟨Z1380,Z6946,Z1380,Z1380⟩,(R u12 Z2251 12),Z3335⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z5491 u60 60) u106 106) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),(R Z7266 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z7534,Z1822,Z1822⟩,(R Z2675 u124 124),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1038 84),(R Z5798 u106 106),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1848,(R (R Z7570 u24 24) u104 104),Z1848,Z1848⟩,Z2764⟩,⟨⟨(R u65 Z233 65),(R (R Z4682 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1240 84),(R Z6723 u104 104),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2052 u39 39),(R Z7774 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2979⟩,⟨⟨(R u12 Z462 12),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1411,Z7019,Z1411,Z1411⟩,(R u109 Z2315 109),Z3451⟩,⟨⟨Z724,(R Z5567 u106 106),Z724,Z724⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7345 u104 104),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5855,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z7641 u24 24),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2784⟩,⟨⟨Z283,(R Z4804 u72 72),Z283,Z283⟩,⟨Z1322,(R Z6822 u24 24),Z1322,Z1322⟩,Z2161,(R Z3049 u124 124)⟩,⟨⟨(R u12 Z516 12),Z5280,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1475 29),(R (R Z7110 u24 24) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2357 109),Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R Z7503 u24 24),Z1734,Z1734⟩,(R u49 Z2587 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z6189,Z1139,Z1139⟩,⟨Z1950,(R Z7671 u24 24),Z1950,Z1950⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z324 u39 39),(R (R Z4849 u72 72) u96 96),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1349,(R Z6860 u104 104),Z1349,Z1349⟩,Z2229,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u12 Z568 12),Z5449,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),Z7209,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u80 Z2474 80),Z3575⟩,⟨⟨Z926,(R Z5689 u106 106),Z926,Z926⟩,⟨Z1789,Z7520,Z1789,Z1789⟩,(R Z2649 u60 60),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,(R Z6465 u24 24),Z1177,Z1177⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z7715,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1389,Z6950,Z1389,Z1389⟩,(R Z2263 u60 60),Z3352⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5500 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u96 96),Z7309,(R Z1552 u96 96),(R Z1552 u96 96)⟩,(R u113 Z2515 113),Z3642⟩,⟨⟨Z988,(R (R (R Z5740 u60 60) u96 96) u124 124),Z988,Z988⟩,⟨Z1826,(R Z7539 u104 104),Z1826,Z1826⟩,(R u113 Z2713 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5808 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1858,(R Z7605 u104 104),Z1858,Z1858⟩,Z2772⟩,⟨⟨Z250,(R (R Z4700 u60 60) u124 124),Z250,Z250⟩,⟨(R u29 Z1260 29),Z6753,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2096 45),(R Z7800 u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u12 Z474 12),(R (R Z5187 u60 60) u124 124),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u12 Z1416 12),Z7082,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2326 109),Z3456⟩,⟨⟨(R Z748 u16 16),(R (R Z5574 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7375 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2553 113),Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4358 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),(R (R Z5866 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7646 u24 24),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2791⟩,⟨⟨Z293,(R Z4811 u72 72),Z293,Z293⟩,⟨Z1330,Z6832,Z1330,Z1330⟩,Z2199,(R Z3180 u64 64)⟩,⟨⟨Z550,Z5299,Z550,Z550⟩,⟨(R u93 Z1484 93),Z7174,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2364 109),Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5640 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z7507 u24 24),Z1750,Z1750⟩,(R u49 Z2591 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4459 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R Z6354 u24 24),Z1144,Z1144⟩,⟨Z1968,Z7691,Z1968,Z1968⟩,Z2843⟩,⟨⟨(R u103 Z341 103),(R Z4862 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1356,Z6887,Z1356,Z1356⟩,(R Z2236 u111 111),Z3317⟩,⟨⟨(R u12 Z575 12),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),(R Z7228 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2491 49),Z3614⟩,⟨⟨Z953,(R (R Z5699 u60 60) u124 124),Z953,Z953⟩,⟨(R u103 Z1798 103),Z7525,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2653 u20 20) u60 60),Z3850⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4578 u60 60) u124 124),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1187,(R Z6474 u24 24),Z1187,Z1187⟩,⟨(R (R u103 Z2029 103) u111 111),Z7734,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u113 Z2927 113)⟩,⟨⟨Z406,Z5096,Z406,Z406⟩,⟨Z1394,Z6955,Z1394,Z1394⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),Z3382⟩,⟨⟨Z671,Z5516,Z671,Z671⟩,⟨(R u29 Z1556 29),Z7313,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2519 113),Z3649⟩,⟨⟨(R u84 Z1022 84),(R Z5754 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1830,(R Z7543 u104 104),Z1830,Z1830⟩,(R Z2731 u125 125),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4031 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1835,Z7549,Z1835,Z1835⟩,Z2748⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4611 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1197,Z6543,Z1197,Z1197⟩,⟨Z2045,(R Z7746 u104 104),Z2045,Z2045⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z441 65),(R (R Z5124 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R Z6984 u104 104),Z1403,Z1403⟩,(R u45 Z2301 45),Z3395⟩,⟨⟨(R u80 Z709 80),(R Z5538 u96 96),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7324 u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2525 49),Z3679⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),(R Z7634 u24 24),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2777⟩,⟨⟨Z262,(R (R Z4722 u60 60) u124 124),Z262,Z262⟩,⟨(R u93 Z1293 93),(R Z6771 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z7820,Z2150,Z2150⟩,Z3019⟩,⟨⟨Z502,(R (R Z5232 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1468 29),(R Z7087 u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2333 45),Z3464⟩,⟨⟨(R u80 Z807 80),Z5593,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7493 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2558 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4410 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z6006,Z1124,Z1124⟩,⟨Z1936,(R (R Z7661 u24 24) u104 104),Z1936,Z1936⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z299 u72 72),(R Z4828 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1342,(R Z6848 u104 104),Z1342,Z1342⟩,Z2214,(R Z3209 u125 125)⟩,⟨⟨(R Z559 u76 76),(R (R Z5310 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),Z7202,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3531⟩,⟨⟨(R Z907 u20 20),(R Z5654 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,Z7513,Z1761,Z1761⟩,(R u113 Z2612 113),Z3801⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4503 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R Z6402 u24 24),Z1160,Z1160⟩,⟨(R Z1974 u104 104),(R Z7706 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,(R Z6920 u24 24),Z1368,Z1368⟩,Z2243,Z3327⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5478 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1510 29),Z7241,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2508 113),Z3619⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,(R Z7531 u104 104),Z1819,Z1819⟩,(R u84 Z2667 84),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),(R (R Z5783 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1840,Z7562,Z1840,Z1840⟩,Z2754⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1228 84),(R Z6606 u104 104),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2049,Z7756,Z2049,Z2049⟩,Z2956⟩,⟨⟨Z455,Z5159,Z455,Z455⟩,⟨Z1408,(R Z7010 u104 104),Z1408,Z1408⟩,(R u45 Z2306 45),Z3403⟩,⟨⟨(R u80 Z713 80),(R (R Z5548 u60 60) u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7335 u24 24) u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2530 49),Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z5848 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),(R Z7638 u24 24),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2781⟩,⟨⟨Z270,(R Z4774 u72 72),Z270,Z270⟩,⟨Z1315,(R Z6818 u24 24),Z1315,Z1315⟩,Z2157,(R u127 Z3042 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5265 u60 60) u96 96) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),Z7092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2337 45),Z3489⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z5606 u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1729,Z7498,Z1729,Z1729⟩,(R u49 Z2577 49),Z3763⟩⟩,⟨⟨⟨Z88,(R Z4426 u96 96),Z88,Z88⟩,⟨Z1131,(R Z6185 u24 24),Z1131,Z1131⟩,⟨Z1946,(R Z7668 u24 24),Z1946,Z1946⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z308,(R Z4840 u72 72),Z308,Z308⟩,⟨Z1346,(R Z6857 u104 104),Z1346,Z1346⟩,Z2223,(R u127 Z3255 127)⟩,⟨⟨(R Z563 u76 76),Z5438,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z7206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨⟨(R u84 Z922 84),(R Z5673 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1786 u39 39),Z7517,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2616 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4534 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R Z6454 u24 24),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2016 103),Z7712,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u128 Z2875 128)⟩,⟨⟨Z360,(R (R Z4887 u72 72) u106 106),Z360,Z360⟩,⟨Z1381,(R Z6947 u24 24),Z1381,Z1381⟩,(R u12 Z2255 12),Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z7275,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z3635⟩,⟨⟨(R u84 Z971 84),(R (R Z5734 u96 96) u106 106),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1823,Z7535,Z1823,Z1823⟩,(R u49 Z2682 49),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4178 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1852,(R Z7571 u24 24),Z1852,Z1852⟩,Z2768⟩,⟨⟨(R u65 Z239 65),(R (R Z4683 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z6736 u24 24),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2055 u39 39),Z7776,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2990⟩,⟨⟨(R u12 Z463 12),Z5179,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1412,Z7039,Z1412,Z1412⟩,(R u109 Z2317 109),Z3452⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5569 u60 60) u106 106) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7346,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4346,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R Z5857 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7643 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2785⟩,⟨⟨Z290,(R (R Z4806 u72 72) u106 106),Z290,Z290⟩,⟨Z1327,(R Z6823 u24 24),Z1327,Z1327⟩,Z2189,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z518 12),(R (R Z5282 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1476 29),(R Z7111 u24 24),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2358 109),Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z7504 u24 24) u104 104),Z1735,Z1735⟩,(R u49 Z2588 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,Z6191,Z1141,Z1141⟩,⟨Z1956,(R Z7685 u24 24),Z1956,Z1956⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R Z325 u39 39),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,Z6863,Z1353,Z1353⟩,Z2230,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u12 Z569 12),(R (R Z5451 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1502 29),Z7211,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3589⟩,⟨⟨Z927,(R (R (R Z5690 u60 60) u106 106) u124 124),Z927,Z927⟩,⟨(R Z1791 u39 39),Z7522,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2650 u20 20) u60 60),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,(R Z6466 u24 24),Z1178,Z1178⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z7724,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R Z2889 u104 104)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4899 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1390,(R Z6951 u104 104),Z1390,Z1390⟩,Z2273,Z3357⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5501,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z7310,Z1553,Z1553⟩,(R u113 Z2516 113),Z3644⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,(R Z7540 u104 104),Z1827,Z1827⟩,(R u113 Z2714 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z5809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z7612,Z1859,Z1859⟩,Z2773⟩,⟨⟨Z251,Z4702,Z251,Z251⟩,⟨(R u93 Z1281 93),(R Z6756 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z7801 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u12 Z475 12),(R (R Z5190 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),(R Z7083 u24 24),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3458⟩,⟨⟨(R u80 Z755 80),(R (R Z5578 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7489 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2554 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4359 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),(R (R Z5869 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7652 u24 24) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2794⟩,⟨⟨(R Z294 u72 72),(R Z4813 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1335,Z6839,Z1335,Z1335⟩,Z2209,(R Z3181 u64 64)⟩,⟨⟨Z551,(R (R Z5300 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z7176 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2365 109),Z3505⟩,⟨⟨Z883,(R (R Z5644 u60 60) u124 124),Z883,Z883⟩,⟨Z1751,(R Z7508 u24 24),Z1751,Z1751⟩,(R u113 Z2602 113),Z3795⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,Z6358,Z1145,Z1145⟩,⟨Z1969,(R Z7697 u104 104),Z1969,Z1969⟩,Z2846⟩,⟨⟨(R u103 Z342 103),(R Z4864 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,(R Z6889 u24 24),Z1357,Z1357⟩,(R Z2237 u111 111),Z3318⟩,⟨⟨(R u12 Z579 12),Z5468,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),(R Z7229 u24 24),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2492 49),Z3615⟩,⟨⟨Z954,Z5700,Z954,Z954⟩,⟨(R u103 Z1808 103),Z7526,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2654 u20 20) u60 60),Z3854⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4596 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1190,(R Z6478 u24 24),Z1190,Z1190⟩,⟨Z2041,Z7735,Z2041,Z2041⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z5099 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z6957,Z1395,Z1395⟩,(R (R Z2293 u76 76) u124 124),Z3384⟩,⟨⟨(R Z692 u16 16),(R (R Z5518 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z7314,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2521 113),Z3651⟩,⟨⟨(R u84 Z1023 84),Z5756,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1831,(R Z7544 u104 104),Z1831,Z1831⟩,Z2734,(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22600 ok22600)
