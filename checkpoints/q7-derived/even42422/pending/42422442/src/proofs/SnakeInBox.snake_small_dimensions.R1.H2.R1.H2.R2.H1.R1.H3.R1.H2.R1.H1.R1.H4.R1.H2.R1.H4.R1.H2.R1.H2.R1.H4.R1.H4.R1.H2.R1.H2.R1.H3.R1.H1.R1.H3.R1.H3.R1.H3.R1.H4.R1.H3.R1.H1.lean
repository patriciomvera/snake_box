import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s36346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1843393) (lf 828759099599880230) (lf 57349)) (node (lf 57727112241161) (lf 107215269249088) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 8855256905078282829868) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1044926383417786406) (lf 15101305045) (lf 15101305045))) (node (node (lf 900812293645844612) (lf 3359031) (lf 9076861041537218084932) (lf 900812293645844612)) (node (lf 129754184655012) (lf 6715326497336932417564) (lf 129754184655012) (lf 129754184655012)) (node (lf 48933166948361) (lf 9298113871936450363438) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 7969786148149640167432) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3244399) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564863656) (lf 7527028273677414498334) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 925793) (lf 9298167919530025418806) (lf 925793) (lf 925793)) (node (lf 132507057873101) (lf 828744804337893390) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15101075615) (lf 774711505823563816) (lf 15101075615) (lf 15101075615)) (node (lf 9076626847213796245654) (lf 9298167906335885885470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1080981565829988430) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 828753600967917590) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 972878686393663536) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 954873085252239432) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 134152767569947) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 3178821) (lf 5167751181) (lf 5167751181)) (node (lf 105015240155303) (lf 7895990175650529263644) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044953874296258756) (lf 9298023803242437673012) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (node (lf 64324987297813) (lf 783713201815928862) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1080969471202017344) (lf 64327403610133) (lf 64327403610133)) (node (lf 8855504637150434525356) (lf 828753600431046670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88255274414894044227608610) (lf 900814494413422636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1007677) (lf 8855247895680004816936) (lf 1007677) (lf 1007677)) (node (lf 6510288983) (lf 698139315229851656) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 8707908120375079010326) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 882795696851320965) (lf 3522845) (lf 8781695110963702595632) (lf 882795696851320965)) (node (lf 3154485291) (lf 1080976068271767619) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 6051171642093026263048) (lf 942147) (lf 942147))) (node (node (lf 122893) (lf 3391829) (lf 122893) (lf 122893)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 7315496973) (lf 1080962874132250676) (lf 7315496973) (lf 7315496973)) (node (lf 132506789404873) (lf 101164599328780) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1261056275651919880) (lf 85767142006812) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1098979476296319140) (lf 7896026205547059920926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 1008916274136858696) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194343) (lf 9002983963562884136974) (lf 16175194343) (lf 16175194343))) (node (node (lf 8412526037914533249156) (lf 95668451000366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575901) (lf 8855355982071061905448) (lf 4362575901) (lf 4362575901)) (node (lf 778333) (lf 12349300748) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 8781442902787499622436) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 1071975470918910040) (lf 11208417415)) (node (lf 59926672416805) (lf 1080980466318344259) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 8265042160611307880494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 6493992579054663139336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161436819) (lf 3514795) (lf 14161436819) (lf 14161436819)) (node (lf 7583834161) (lf 963856087936253980) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644899552838074382) (lf 9298059833138968330294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 101166881308684) (lf 16040943819) (lf 16040943819))) (node (node (lf 10478164998020038606860) (lf 918821190502998046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015777091751) (lf 7896125284738862252062) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907479) (lf 1135019264605536332) (lf 65427317907479) (lf 65427317907479)) (node (lf 7584161841) (lf 972878684514615316) (lf 7584161841) (lf 7584161841))) (node (node (lf 127005875314855) (lf 963869282075697204) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 1826971) (lf 1062934733740933134) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 9076680879959936892964) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204357) (lf 138554573062336) (lf 972878685722574886) (lf 1204357)) (node (lf 57727649128457) (lf 1008911876090232867) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581241) (lf 864785691690139692) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 101166882185264) (lf 16980353237) (lf 16980353237))) (node (node (lf 80396297311661228071944203) (lf 3522871) (lf 8707908156658962727000) (lf 80396297311661228071944203)) (node (lf 61026184060943) (lf 8264852999531353325596) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028745) (lf 9298167915131978907694) (lf 7047028745) (lf 7047028745)) (node (lf 9003074085041038983332) (lf 891813890416492552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087519248530) (lf 3252619) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7717953587) (lf 9297915704756752678942) (lf 7717953587) (lf 7717953587)) (node (lf 5839151123) (lf 8265042170506912530496) (lf 5839151123) (lf 5839151123)) (node (lf 130307900154029) (lf 9076473702282449567758) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 123158188507292) (lf 918841537642201128) (lf 123158188507292) (lf 123158188507292)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 1135039055815114830) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566579) (lf 8560081966206000955414) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 1098979475960266800) (lf 4630585349)) (node (lf 128104447385737) (lf 1080973869248479299) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747322053) (lf 9298077842039919706156) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111))) (node (node (lf 5301985295) (lf 3342661) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221903) (lf 7527082315773431414812) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044953874296258696) (lf 8265042163909842763828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911047) (lf 8707836055084459556872) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 711654507528044572) (lf 118209782145159) (lf 118209782145159)) (node (lf 11363716799950764670996) (lf 9297942726354516951070) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 7969786151448175050766) (lf 1957999) (lf 1957999))) (node (node (lf 99517413531813) (lf 94568939372588) (lf 99517413531813) (lf 99517413531813)) (node (lf 1007679) (lf 864783492666884136) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 101165472743432) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 7969741127546529169444) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 891820490707484740) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 117653516173379) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768226848834) (lf 810743595673223214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 7969633025762309292040) (lf 1990885) (lf 1990885))) (node (node (lf 3288440841) (lf 3359063) (lf 3288440841) (lf 3288440841)) (node (lf 35737416622121) (lf 900805692616146972) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062970472097464516) (lf 8265105214304626065460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 128108474212521) (lf 972859988789870604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 237595) (lf 1008892084880957468) (lf 237595) (lf 237595)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 8265096218100487585864) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040911023) (lf 6493929535256949604372) (lf 16040911023) (lf 16040911023))) (node (node (lf 30239321546759) (lf 1008901980485435427) (lf 30239321546759) (lf 30239321546759)) (node (lf 8389107765) (lf 1080956277062484008) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 118757658394636) (lf 761883) (lf 761883)) (node (lf 1112522164304265398) (lf 891813892295540772) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 73735) (lf 3391789) (lf 1071984267011932264) (lf 73735)) (node (lf 90673421238059478307651620) (lf 1135024764781297750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 7822338317239982850094) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 7969732104954111623176) (lf 7047258149) (lf 7047258149))) (node (node (lf 3556941843) (lf 3309923) (lf 3556941843) (lf 3556941843)) (node (lf 132503030849709) (lf 8265096193911231774748) (lf 132503030849709) (lf 132503030849709)) (node (lf 647245) (lf 8855355989767643299894) (lf 647245) (lf 647245)) (node (lf 1941613) (lf 108863999754252) (lf 1941613) (lf 1941613))) (node (node (lf 10551816850382935736334) (lf 107212987547678) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 135802102669479) (lf 954849988058923038) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9298113888429124780108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194345) (lf 8707908119275567382548) (lf 16175194345) (lf 16175194345))) (node (node (lf 127005338427527) (lf 864791194952532022) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 999920077649821850) (lf 1044920335634071572) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 16980549869) (lf 9002902910864219226148) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1098979475289178150) (lf 1204359)) (node (lf 92919941079177) (lf 1080969474624847936) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 972874286937866288) (lf 16980353181) (lf 16980353181))) (node (node (lf 909820593553129611) (lf 3350935) (lf 9003074076237361938520) (lf 909820593553129611)) (node (lf 91276186993368266130636814) (lf 7527028272577902870556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1071957875511640072) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691175955) (lf 3449251) (lf 3691175955) (lf 3691175955)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091565) (lf 7231862345302922264590) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 319523) (lf 1008898681950724136) (lf 319523) (lf 319523)) (node (lf 105565532897460) (lf 7084333443002902364200) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076770979996205891734) (lf 9298167936022699835476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 972878684648833046) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 9002893910262034235440) (lf 4630683653)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111478853765) (lf 1080958476085739564) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 1062977065811017832) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 783713206178758790) (lf 3293511) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 7527091322972686172188) (lf 131403384938639) (lf 131403384938639)) (node (lf 99740291179273090748661770) (lf 7822338320538517733428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 7896017198347805163550) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 9298167925027583557696) (lf 119311307530437) (lf 119311307530437)) (node (lf 61030076637231) (lf 9002803819577788989454) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 125906229469349) (lf 1008900880973791267) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 729161) (lf 1071941932593037320) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 1098986073566904388) (lf 4765048839)) (node (lf 11745452171) (lf 123158389325902) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 9297969756748374245422) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 828743704423596040) (lf 1990887) (lf 1990887))) (node (node (lf 1225005487863463944) (lf 3359067) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737416605737) (lf 9298059818845317169180) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472097464516) (lf 9298239976024551850036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855486620552901755048) (lf 882795691481792524) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1286299) (lf 1134992876326379548) (lf 1286299) (lf 1286299)) (node (lf 11437260579116744491030) (lf 7527172388865490616350) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 8855401035659521736776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211053) (lf 7231862348601457147924) (lf 7584211053) (lf 7584211053))) (node (node (lf 88859811120685952419553314) (lf 1135002774548742190) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 134150821412876) (lf 679963) (lf 679963)) (node (lf 7852597337) (lf 1071957877390688292) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 598025) (lf 3457327) (lf 1108015263054217324) (lf 598025)) (node (lf 97318390292645) (lf 1080987068958376032) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528713) (lf 9298077843139431333934) (lf 4899528713) (lf 4899528713)) (node (lf 7852564549) (lf 828753600028393480) (lf 7852564549) (lf 7852564549))) (node (node (lf 3556941829) (lf 3228009) (lf 3556941829) (lf 3556941829)) (node (lf 106114751766697) (lf 8855401011470265925660) (lf 106114751766697) (lf 106114751766697)) (node (lf 794703) (lf 1008906378532208694) (lf 794703) (lf 794703)) (node (lf 68727060930661) (lf 134152767569932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86441664369572064459407374) (lf 963857187447791646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135801968418967) (lf 1134993975838097438) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 8855446073854818779212) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 828752501456273430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8486322021408760414342) (lf 1008906378532118582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564831) (lf 7527082324569524437036) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 792723704772952100) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 8781623046772594769956) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8707908129171172032550) (lf 1335435)) (node (lf 128104984289447) (lf 918844280247222307) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 1098975076504469552) (lf 6510338079) (lf 6510338079))) (node (node (lf 1946263557) (lf 3473729) (lf 9076861061328427384936) (lf 1946263557)) (node (lf 91277957943850287122137102) (lf 7527046286976412385308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906181) (lf 864790089736650804) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 7969876220142187741192) (lf 7986798663) (lf 7986798663))) (node (node (lf 5838921751) (lf 3375485) (lf 5838921751) (lf 5838921751)) (node (lf 16308920467) (lf 6715398556030482104350) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 9298077853035035983936) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 8781388847497343172622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1400995) (lf 878297596391964716) (lf 1400995) (lf 1400995)) (node (lf 516157) (lf 8855220874082240544808) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 9298239994716249522262) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 7305793441184017317910) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8781623053369664536624) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 1008918473160097827) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7822338331541218279556) (lf 9298113870836938735660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 101164196659208) (lf 876645) (lf 876645))) (node (node (lf 95668115988614) (lf 3457359) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781442908838841073806) (lf 7379562406379015110684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 9298077846437966217268) (lf 1679437) (lf 1679437)) (node (lf 7584161865) (lf 9003074032256896827400) (lf 7584161865) (lf 7584161865))) (node (node (lf 5972877333) (lf 864776894858919964) (lf 5972877333) (lf 5972877333)) (node (lf 134702591025317) (lf 7084369466302363254814) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 8265060189303468556360) (lf 134704470319253) (lf 134704470319253)) (node (lf 13503521126143666798638) (lf 1098979473678565390) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 125906229436549) (lf 1080958479508570156) (lf 125906229436549) (lf 125906229436549)) (node (lf 1400987) (lf 918826688195428392) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 90170355646476) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798700558169410289718) (lf 7305703376888051138596) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 1098987173078532166) (lf 13355786375)) (node (lf 1417261) (lf 138551552344142) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 864786791201767470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 7969669054559328321544) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 8265060165114212745244) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 8855301946572114755638) (lf 7449731143) (lf 7449731143)) (node (lf 7449976939) (lf 1062939679260966924) (lf 7449976939) (lf 7449976939))) (node (node (lf 1286173) (lf 810737553727979550) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503480342) (lf 8265042151815214858270) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 954875276826361932) (lf 1761367) (lf 1761367)) (node (lf 7584210993) (lf 828759098391920660) (lf 7584210993) (lf 7584210993))) (node (node (lf 100617059377319) (lf 918833285130780707) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 9298167911833444024360) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635)) (node (lf 206715971502168) (lf 7969876235535350530084) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 110512261111941) (lf 3391797) (lf 9076689904751377694788) (lf 110512261111941)) (node (lf 96768634470564) (lf 1135030264486920288) (lf 96768634470564) (lf 96768634470564)) (node (lf 5973286981) (lf 1080959575597367342) (lf 5973286981) (lf 5973286981)) (node (lf 15638241477) (lf 8707610875103090622472) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544936) (lf 6346436652957855711262) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 794701) (lf 8855392018564662329398) (lf 794701) (lf 794701)) (node (lf 68726792429613) (lf 1108015258624950284) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14966579343) (lf 1080950779504255006) (lf 14966579343) (lf 14966579343)) (node (lf 135801968320663) (lf 9298113863140357341214) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1008922871206674510) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 22542605918217) (lf 918839888039215168) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028284) (lf 9297969755648862617644) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 2072801) (lf 8781695104366632828964) (lf 2072801) (lf 2072801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16980517089) (lf 7969786164642314584102) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 954868685058244672) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581247) (lf 9297978762848117375020) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 1062940781927301158) (lf 15101305037) (lf 15101305037))) (node (node (lf 109962438189190) (lf 3408183) (lf 8560262136579375169606) (lf 109962438189190)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 756691604051656734) (lf 1466419) (lf 1466419)) (node (lf 12396716473472877428808) (lf 9298239977124063477814) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 132507057873069) (lf 7305586271203111387150) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15101075613) (lf 864783498371137576) (lf 15101075613) (lf 15101075613)) (node (lf 9076653869361651826838) (lf 9298239963929923944478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1135024762163740750) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 828759098526138390) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1044936280431722544) (lf 1089541)) (node (lf 128104984289445) (lf 963880284506996808) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 891820488761327684) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8264925057125391384604) (lf 97318524477583) (lf 97318524477583)) (node (lf 972888033719779464) (lf 7527172400960118521908) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 3506557) (lf 100615985488007) (lf 100615985488007)) (node (lf 11363464594523139899412) (lf 7895990176750040891422) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 51132995510293) (lf 1135012667535769664) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368015970476) (lf 8560036925811680657422) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88255274378863047984037892) (lf 918828887084204067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516147) (lf 9297969753449839362088) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 738675560167014408) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 6494001601647080685604) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8781713125362212110384) (lf 2617319431)) (node (lf 3020251147) (lf 1135019269370642508) (lf 3020251147) (lf 3020251147)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 6124958618387998687240) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288457225) (lf 3424597) (lf 3288457225) (lf 3288457225)) (node (lf 35737416622125) (lf 8855301932278463594524) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1135006070466002996) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 738671705165299724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 153937533648916) (lf 954848888547205148) (lf 153937533648916) (lf 153937533648916)) (node (lf 1098979476296319124) (lf 8264961087021922041886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704738771093) (lf 1080973869248528456) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058031) (lf 9076770939857856561166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8412526040113556504708) (lf 95662746656814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 9298077839840896450600) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 12349038604) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 9002803831672416895012) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 1098997068683182168) (lf 13355901063)) (node (lf 59926672416781) (lf 1008923970718318659) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191848) (lf 1008892084881047580) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5302231113) (lf 918834384776822838) (lf 5302231113) (lf 5302231113)) (node (lf 16040943787) (lf 972874282441244684) (lf 16040943787) (lf 16040943787))) (node (node (lf 14832345237) (lf 918841536971112478) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091735) (lf 8265060166213724373022) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 7896161338824648720460) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1098979474081218580) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127004935774343) (lf 1008905283517022260) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575583) (lf 7527055302971760164908) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 7969885242734605287460) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1044936279760633894) (lf 1335429)) (node (lf 10920940892388331913224) (lf 1008911880586788928) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1581233) (lf 7822284272944942678060) (lf 1581233) (lf 1581233)) (node (lf 14832803997) (lf 101166881923120) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476787339) (lf 3359035) (lf 8781695132953935151192) (lf 11476787339)) (node (lf 25841409253391) (lf 8855148809891132719132) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 9298239972726016966702) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455))) (node (node (lf 954862087049461892) (lf 3277175) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405331) (lf 6715389548831227346974) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 8855337980866691924032) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15033958558) (lf 92369916117032) (lf 15033958558) (lf 15033958558)) (node (lf 106115288719529) (lf 8264916056523206393896) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571270) (lf 8265105231896812109908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679253) (lf 8707655918795945803798) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409392645) (lf 3391763) (lf 1107986675215024176) (lf 1409392645)) (node (lf 101716705222793) (lf 112155421147171) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907840344261) (lf 954857684640317484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975))) (node (node (lf 43433863667727) (lf 3162439) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 8264952078723155656732) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296242312) (lf 8855337974269622157364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 8781623031379431981064) (lf 16040911015) (lf 16040911015))) (node (node (lf 819742003734659206) (lf 756694358065217564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740197) (lf 7379508364282998194206) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929839) (lf 8560081961807954444302) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95119098552453) (lf 107213927071788) (lf 95119098552453) (lf 95119098552453)) (node (lf 417835) (lf 7822284270745919422504) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 882790748243132424) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 8560036937906308562980) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 972885284000301124) (lf 4764852231)) (node (lf 11745468587) (lf 117660831105102) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 7822230230848925761582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 8559928836122088685576) (lf 1876163) (lf 1876163))) (node (node (lf 106505) (lf 3408215) (lf 106505) (lf 106505)) (node (lf 3288719401) (lf 7822320292945868685340) (lf 3288719401) (lf 3288719401)) (node (lf 120960038027460) (lf 8855401024664405458996) (lf 120960038027460) (lf 120960038027460)) (node (lf 132506789159081) (lf 747687700647411724) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 253979) (lf 1008913529384468508) (lf 253979) (lf 253979)) (node (lf 30239992635415) (lf 864777995108745246) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 8855392028460266979400) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 828744804740546580) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30239724199943) (lf 1008901984982138926) (lf 30239724199943) (lf 30239724199943)) (node (lf 4094009373) (lf 1134999473396236328) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 127553751547916) (lf 778323) (lf 778323)) (node (lf 7986913385) (lf 972878685588357156) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2751537159) (lf 3457325) (lf 1099005864776204392) (lf 2751537159)) (node (lf 90673421184014633310388236) (lf 1135024762163740739) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 7896125293534955274286) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946329093) (lf 3342691) (lf 1946329093) (lf 1946329093)) (node (lf 106114751783081) (lf 8855392004271011168284) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510207049) (lf 9298077847537477845046) (lf 6510207049) (lf 6510207049)) (node (lf 68727060930667) (lf 118759604551692) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10551960965571011592206) (lf 954852741804097566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802102669463) (lf 963857187447881758) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 8265105227498765598796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192074417) (lf 9076861015148939018260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715398561535624495238) (lf 100066497511478) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 8264925065921484406828) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 1071941933398343700) (lf 1810525) (lf 1810525)) (node (lf 139104597410012) (lf 9076689887159191650340) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 8560262118987189125158) (lf 1335431)) (node (lf 128104447402149) (lf 1080969471201927232) (lf 128104447402149) (lf 128104447402149)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 1044931880975925296) (lf 1826911) (lf 1826911))) (node (node (lf 1946263563) (lf 3375425) (lf 9076861052532334362712) (lf 1946263563)) (node (lf 91277957943850287122169894) (lf 756690504540028956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906183) (lf 8855256909476329340980) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1098979473275912200) (lf 7047274535) (lf 7047274535))) (node (node (lf 5838659603) (lf 3539321) (lf 5838659603) (lf 5838659603)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 7305649321597894688782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 352291) (lf 1008913530189774888) (lf 352291) (lf 352291)) (node (lf 101717040857256) (lf 783718699374067752) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798002144061472918) (lf 9298239993616737894484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 1044936278686892054) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 7969885249331675054128) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 963882476215304227) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377247941) (lf 1135001672419491884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423))) (node (node (lf 86871016292486) (lf 3342663) (lf 86871016292486) (lf 86871016292486)) (node (lf 131404458745999) (lf 819740899323330588) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 7896125296833490157620) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841))) (node (node (lf 963870386419851398) (lf 810733699330375708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 9298239982621621616704) (lf 119311307530389) (lf 119311307530389)) (node (lf 61029808201775) (lf 891813890819145742) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 125905424130181) (lf 1008900885470511148) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564827) (lf 7527172394363048755240) (lf 1564827) (lf 1564827)) (node (lf 123709622509781) (lf 85221680726028) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896983) (lf 9076545771971115532324) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 972886383511928902) (lf 9597689991)) (node (lf 15772016811) (lf 131948912164931) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 819750794927980590) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 8559955857719852957704) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 918820091125661724) (lf 3288703017) (lf 3288703017)) (node (lf 129757137707204) (lf 7379562420672666271798) (lf 129757137707204) (lf 129757137707204)) (node (lf 1049465172316979368) (lf 891802890870751244) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1302683) (lf 756694358199435294) (lf 1302683) (lf 1302683)) (node (lf 11437512784544503578662) (lf 900806792127774750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 8855446071655795523656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 7305649324896429572116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88859811084653856798556166) (lf 819754099167117364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 8265105207707556298792) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 738668406630473742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206716105818216) (lf 1098979475154960420) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 4899282953) (lf 3506479) (lf 1108019661100728436) (lf 4899282953)) (node (lf 130304007577771) (lf 1135030259721961507) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 954858784151945262) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 7231871349203642138632) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704687637) (lf 3260777) (lf 5704687637) (lf 5704687637)) (node (lf 132503030833321) (lf 8855446047466539712540) (lf 132503030833321) (lf 132503030833321)) (node (lf 925775) (lf 1080963973643878454) (lf 925775) (lf 925775)) (node (lf 68727060930637) (lf 1098997064119549964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546511) (lf 1008895937332641822) (lf 10671546511) (lf 10671546511)) (node (lf 105015642742935) (lf 7896161313535881281566) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 7231862349700968775702) (lf 16175177905) (lf 16175177905))) (node (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 882795697320525860) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 9002983975657512042532) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 9076861025044543668262) (lf 1597579)) (node (lf 101716168335497) (lf 918844288233209928) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728707) (lf 8855337969871575646252) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 1107982275759226928) (lf 6376054863) (lf 6376054863))) (node (node (lf 3020005381) (lf 3506497) (lf 9076870070726705397868) (lf 3020005381)) (node (lf 97318524510375) (lf 774704903049543708) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 7822284277342989189172) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (node (lf 8929043885775664726162) (lf 7084333437505344225310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 954868679756595264) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127393965) (lf 9002749776382260445198) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 7084360464600666636328) (lf 499763) (lf 499763)) (node (lf 5973401685) (lf 9298240000213807661152) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 7969876227838769135638) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 9002983982254581809200) (lf 11074183301)) (node (lf 8560118009301034123400) (lf 1008918477656555596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 8265105209906579554348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 972852292208394248) (lf 827459) (lf 827459))) (node (node (lf 783713206178758790) (lf 3178833) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 7527136358968959959068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315497029) (lf 954862082686828596) (lf 7315497029) (lf 7315497029)) (node (lf 7584161833) (lf 9076861008551869251592) (lf 7584161833) (lf 7584161833))) (node (node (lf 5972877321) (lf 900809546141335580) (lf 5972877321) (lf 5972877321)) (node (lf 134702591025301) (lf 7527091324072197799966) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 9298077857433082495048) (lf 121510599237829) (lf 121510599237829)) (node (lf 13503521126143398363182) (lf 8707745986390446866446) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6641602578041397330052) (lf 1135001675037114412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104465551409306) (lf 7822338313941447966760) (lf 104465551409306) (lf 104465551409306)) (node (lf 123159866687700) (lf 91269867290636) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880279) (lf 7969786163542802956324) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 1107994372333289542) (lf 10134610055)) (node (lf 24741897609229) (lf 963886874261880899) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 8265006131814288850990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 8559964864919107715080) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 8855355975473992138780) (lf 4362477609) (lf 4362477609)) (node (lf 5302181903) (lf 900819986267308086) (lf 5302181903) (lf 5302181903)) (node (lf 16040960235) (lf 1071946878649925644) (lf 16040960235) (lf 16040960235))) (node (node (lf 10478020865789331144716) (lf 819744752982736926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107957927) (lf 8855337962174994251806) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 963882476215320652) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 7969786154746709934100) (lf 7584194665) (lf 7584194665))) (node (node (lf 96218610196615) (lf 918833285130903604) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309023) (lf 9298239969427482083368) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 792718756098211854) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 8560172045895129923620) (lf 1024123) (lf 1024123)))) (node (node (node (lf 92368171745412) (lf 3424565) (lf 8560262135479863541828) (lf 92368171745412)) (node (lf 1062946280693907620) (lf 1135039055815114819) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7047028805) (lf 1135002771931119662) (lf 7047028805) (lf 7047028805)) (node (lf 15638241445) (lf 828759097586614280) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328744) (lf 6420223629252828135454) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 925773) (lf 8265105215404137693238) (lf 925773) (lf 925773)) (node (lf 68726792233005) (lf 6051198666989325418510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8191210140077751713934) (lf 1134993975837745182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7010591510958326464662) (lf 8265105202209998159902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1080980466318344270) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 8781388851895389683734) (lf 16443662547) (lf 16443662547))) (node (node (lf 57727112241189) (lf 918839882200670272) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 7379517379178834346028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 792724804284579878) (lf 8389369933) (lf 8389369933)) (node (lf 2072769) (lf 9076861023945032040484) (lf 2072769) (lf 2072769)))))) (node (node (node (node (node (lf 1106053) (lf 16980517057) (lf 8560081975002093977638) (lf 1106053)) (node (lf 57727649128485) (lf 954868679756505152) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526449) (lf 7379562415175108132908) (lf 12953526449) (lf 12953526449)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989))) (node (node (lf 109962438189188) (lf 3424567) (lf 9002983994349209714758) (lf 109962438189188)) (node (lf 26941189316623) (lf 7822131141761518780444) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047159881) (lf 8855401021365870575662) (lf 7047159881) (lf 7047159881)) (node (lf 16443547813) (lf 8781442887394336833544) (lf 16443547813) (lf 16443547813))) (node (node (lf 810733704834072708) (lf 3342703) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 8264898036627138740254) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 7969669057857863204878) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12886196380) (lf 900812295390167080) (lf 12886196380) (lf 12886196380)) (node (lf 9076653868811560468630) (lf 6420241649148895789096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1080987063388209230) (lf 122609976533143) (lf 122609976533143)) (node (lf 1108019665060905138) (lf 7305703369191469744150) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1062950678941237296) (lf 872488965)) (node (lf 101716168319113) (lf 1008916274136809539) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 972885282054144068) (lf 15101321375) (lf 15101321375))) (node (node (lf 3154370575) (lf 3227973) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221927) (lf 8855220867485170778140) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 900818886755680308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 8781541966586139164680) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 3539325) (lf 118208171532423) (lf 118208171532423)) (node (lf 11363716799950764785700) (lf 8264925058224903012382) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298226494919463764140) (lf 828759097989267470) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88255274414891845003001860) (lf 918828892922937388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 747682759421771784) (lf 5973401673) (lf 5973401673)) (node (lf 134705544077493) (lf 828753601907441700) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 9003074054247129382960) (lf 4764803079)) (node (lf 3154468875) (lf 116553870327875) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 7379508373079091216430) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 6493893499862860808200) (lf 1892581) (lf 1892581))) (node (node (lf 122889) (lf 3490133) (lf 122889) (lf 122889)) (node (lf 3288719405) (lf 9298023790048298139676) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 8265096207105371308084) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 101165002031116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 153937533648904) (lf 1008892084880695324) (lf 153937533648904) (lf 153937533648904)) (node (lf 1098977826827436180) (lf 8855256897381701435422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206597) (lf 1135017065582280776) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194287) (lf 8707908115977032499214) (lf 16175194287) (lf 16175194287))) (node (node (lf 1368103) (lf 954858789453594670) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 954855485617061928) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 107762541953036) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 9076590807967389319204) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 1108004267937939544) (lf 13356032135)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 9298059828740921819182) (lf 4899528773) (lf 4899528773)) (node (lf 7315726437) (lf 7231862342004387381256) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 1080949679992717340) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510207053) (lf 7896125297933001785398) (lf 6510207053) (lf 6510207053)) (node (lf 15772246187) (lf 1107982273275625484) (lf 15772246187) (lf 15772246187))) (node (node (lf 120956816408724) (lf 89620801503262) (lf 120956816408724) (lf 120956816408724)) (node (lf 135802505339063) (lf 8855355976573503766558) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 8265096220299510841420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194349) (lf 1107986673335975956) (lf 16175194349) (lf 16175194349))) (node (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 783720898397323308) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 8560181053094384680996) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1062950678270148646) (lf 1597573)) (node (lf 97318121824421) (lf 1008911876090257472) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 882802294390292528) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624270987) (lf 3391803) (lf 9003056061838852423768) (lf 13624270987)) (node (lf 61026049810471) (lf 9297870667660967264284) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125765) (lf 7527091336166825705524) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1044936277747367944) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087519248516) (lf 3408249) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7717969971) (lf 7379472335485979164702) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 9298059838636526469184) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 6493992582353198022670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15033958556) (lf 954855485616971816) (lf 15033958556) (lf 15033958556)) (node (lf 106115288703145) (lf 8855211866882985787432) (lf 106115288703145) (lf 106115288703145)) (node (lf 8191327264458147414166) (lf 8855401042256591503444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 8781442895090918227990) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 7969876242132420296752) (lf 2483134469)) (node (lf 128105521225897) (lf 112155421147203) (lf 128105521225897) (lf 128105521225897)) (node (lf 112713432342661) (lf 963864884029276204) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 972886381565771846) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3211591) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 8855247889082935050268) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9002983960264349253640) (lf 16577781959) (lf 16577781959))) (node (node (lf 963857191810515078) (lf 774708756574732316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973740181) (lf 7527082316872943042590) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 8855401031261475225664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856897071) (lf 8707655914397899292686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 125905692598437) (lf 954857689941966892) (lf 125905692598437) (lf 125905692598437)) (node (lf 94905178124558540946620442) (lf 8265006128515753967656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 729173) (lf 1044920334828765192) (lf 729173) (lf 729173)) (node (lf 1103514964915290292) (lf 8707610890496253411364) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 1044942878038360132) (lf 2617434119)) (node (lf 11611234443) (lf 123156241842254) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 8707502788712033533960) (lf 1876131) (lf 1876131))) (node (node (lf 401421) (lf 3424599) (lf 401421) (lf 401421)) (node (lf 4362477615) (lf 8265042150715703230492) (lf 4362477615) (lf 4362477615)) (node (lf 129756131049668) (lf 8855446060660679245876) (lf 129756131049668) (lf 129756131049668)) (node (lf 1080992019110461640) (lf 792723697592205324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 221203) (lf 1080949679992627228) (lf 221203) (lf 221203)) (node (lf 65424633258023) (lf 8265006123018195828766) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 9298113886230101524552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 6493992585651732906004) (lf 1974385) (lf 1974385))) (node (node (lf 56628540203047) (lf 1008901980485607470) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107757) (lf 8265096200508301541416) (lf 8389107757) (lf 8389107757)) (node (lf 1007711) (lf 129752774836236) (lf 1007711) (lf 1007711)) (node (lf 7986913369) (lf 1044936279626416164) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 40134925950981) (lf 3359023) (lf 1108013064030961768) (lf 40134925950981)) (node (lf 90673421238059478307651596) (lf 1080987066810892384) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 8265060175009817395246) (lf 5973286983) (lf 5973286983)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637))) (node (node (lf 3557007381) (lf 3178857) (lf 3557007381) (lf 3557007381)) (node (lf 132503030849705) (lf 9298113862040845713436) (lf 132503030849705) (lf 132503030849705)) (node (lf 647241) (lf 954863182198456374) (lf 647241) (lf 647241)) (node (lf 62129722712109) (lf 127555697704972) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10551960982613777399830) (lf 954849988058832926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100617327796375) (lf 1008893184392675358) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 8855401037858544992332) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194289) (lf 6125057705276382412822) (lf 16175194289) (lf 16175194289))) (node (node (lf 8486322024707362447522) (lf 100060793167926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 6510321749) (lf 792718756635082774) (lf 6510321749) (lf 6510321749)) (node (lf 2023663) (lf 8560262117887677497380) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 8707836071577133973542) (lf 1597575)) (node (lf 101716705222823) (lf 1135012670153392192) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 900814488709169196) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1062946279485440048) (lf 6510338135) (lf 6510338135))) (node (node (lf 3020005387) (lf 3408193) (lf 9003083083436616695896) (lf 3020005387)) (node (lf 91277957880799342247591950) (lf 8264898035527627112476) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119310502125705) (lf 7379562419573154644020) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 1107986672530669576) (lf 7449927751) (lf 7449927751))) (node (node (lf 3691241495) (lf 3187075) (lf 3691241495) (lf 3691241495)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 8265060184905422045248) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590605) (lf 7969732108252646506510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1351843) (lf 1134999476013858856) (lf 1351843) (lf 1351843)) (node (lf 105565532897448) (lf 7822203205952626606120) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 1098979474215436310) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 8560262124484747264048) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 963882476215304259) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 639585914816921608) (lf 1843421) (lf 1843421))) (node (node (lf 95667109314694) (lf 3293515) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 8264961085922410414108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 7584161895) (lf 9003056017858387312648) (lf 7584161895) (lf 7584161895))) (node (node (lf 7896026205551422750854) (lf 819740898585133084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322573461) (lf 8855247890182446678046) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 918844280381472840) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503521126143666995246) (lf 972878684111962126) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466539) (lf 8265042157312772997160) (lf 1466539) (lf 1466539)) (node (lf 119311441764553) (lf 85222083428364) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1044943977549987910) (lf 10134560903)) (node (lf 15771984011) (lf 131954482479182) (lf 15771984011) (lf 15771984011)) (node (lf 127007083520135) (lf 8264961095818015064110) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 6493929528659879837704) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477613) (lf 7822338307344378200092) (lf 4362477613) (lf 4362477613)) (node (lf 5302214727) (lf 864791189248278582) (lf 5302214727) (lf 5302214727)) (node (lf 1080992019110232232) (lf 972867685371379724) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1269907) (lf 774708756708950046) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578646) (lf 7822320294045380313118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 9298167929425630068808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 8781388850795878055956) (lf 7584211049) (lf 7584211049))) (node (node (lf 88859811120682653817520134) (lf 864790095440904244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 8855401018067335692328) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 738675560569667598) (lf 1827037) (lf 1827037)) (node (lf 206716105818200) (lf 1107986674409717796) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 4899282953) (lf 3244337) (lf 7969885260326791331908) (lf 4899282953)) (node (lf 130303739125925) (lf 1135030262339436640) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964745) (lf 963865983540903982) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 7969741112153366380552) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 9298167905236374257692) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510190665) (lf 1135007169977630774) (lf 6510190665) (lf 6510190665)) (node (lf 68727060930605) (lf 1108004263508508684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12819095703) (lf 1008893184392585246) (lf 12819095703) (lf 12819095703)) (node (lf 135802505322663) (lf 8265096195010743402526) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 9298239989218691383372) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175145137) (lf 7305649325995941199894) (lf 16175145137) (lf 16175145137))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 8264952087519248678956) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (node (lf 135255903944894) (lf 9076770951952484466724) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 882806693846089776) (lf 1335443)) (node (lf 128105521160359) (lf 109956397858883) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 127555698122856) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020136461) (lf 3522881) (lf 3020136461) (lf 3020136461)) (node (lf 97318524510351) (lf 8264916049926136627228) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 8265006135112823734324) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 8707745983091911983112) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 7379481342685233922078) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 963875879145553984) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167116) (lf 9076536752677232869390) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1351717) (lf 819749701120606252) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 7822230227550390878248) (lf 499755) (lf 499755)) (node (lf 5973401685) (lf 85221278056456) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 9076680872263355498518) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 9076770958549554233392) (lf 13221666949)) (node (lf 8560118009301034107016) (lf 1008918473160097859) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670170696942895236) (lf 8855401020266358947884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1044909887320064008) (lf 876647) (lf 876647))) (node (node (lf 1006739465) (lf 3211601) (lf 1006739465) (lf 1006739465)) (node (lf 8781505959783715618958) (lf 864776895597117468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167947789) (lf 963869282075787316) (lf 5167947789) (lf 5167947789)) (node (lf 7047028777) (lf 738668406630367244) (lf 7047028777) (lf 7047028777))) (node (node (lf 5972860937) (lf 918823944650850332) (lf 5972860937) (lf 5972860937)) (node (lf 134702322458773) (lf 819741998834958366) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 954873077803106376) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194347) (lf 7969885230639977381902) (lf 16175194347) (lf 16175194347))) (node (node (lf 8412526040113757855906) (lf 864786796906020910) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575925) (lf 7896125290236420390952) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687688) (lf 96767425511436) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577880247) (lf 8560081973902582349860) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 1044953873154637912) (lf 11208351879)) (node (lf 59926403964965) (lf 1008922871206674499) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 8855301942174068244526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446953) (lf 9298077833243826683932) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731087) (lf 8265042165009354391606) (lf 7449731087) (lf 7449731087)) (node (lf 15906726091) (lf 1107975676205760524) (lf 15906726091) (lf 15906726091))) (node (node (lf 10478164980977407000588) (lf 864780749256523806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107957911) (lf 9298059819944828796958) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1008918473160114252) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 9002803822876323872788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 127005338443943) (lf 918841538447507508) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228243487) (lf 6641611587432091074604) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 101164599435278) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 8707745998485074772004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109960357789828) (lf 3506485) (lf 9076770969544670511172) (lf 109960357789828)) (node (lf 129754184655018) (lf 6198817663272125448220) (lf 129754184655018) (lf 129754184655018)) (node (lf 4899512329) (lf 8265096203806836424750) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 7231916385199915925512) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626117) (lf 3342701) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080969475564880044) (lf 7084306415907579953182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794697) (lf 8855401025763917086774) (lf 794697) (lf 794697)) (node (lf 110016824881924623630630988) (lf 6051207674188580175886) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12953313437) (lf 1134996726899245086) (lf 12953313437) (lf 12953313437)) (node (lf 9076653869361651925158) (lf 8855401012569777553438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1135023662652096590) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 9076536757075279380502) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940786663433) (lf 105564055650368) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028272) (lf 7527091331768779194412) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241755165) (lf 101166211096614) (lf 6241755165) (lf 6241755165)) (node (lf 1974497) (lf 9003083054849314373668) (lf 1974497) (lf 1974497)))))) (node (node (node (node (node (lf 1138821) (lf 16980385985) (lf 891813892429758502) (lf 1138821)) (node (lf 57727112224777) (lf 963875879145463872) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 7527136367765052981292) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 101166881308699) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3506487) (lf 9076861042636729712710) (lf 1006739467)) (node (lf 61026184060967) (lf 7895918118056491204636) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973286921) (lf 8855446057362144362542) (lf 5973286921) (lf 5973286921)) (node (lf 15369543845) (lf 882806691161735176) (lf 15369543845) (lf 15369543845))) (node (node (lf 954848892909928580) (lf 3482023) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 8855193846986918133790) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 900825483825446976) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 9002686725987477143566) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15033680028) (lf 918826688060915747) (lf 15033680028) (lf 15033680028)) (node (lf 106115288719541) (lf 7084324435803647606824) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 1135030259721961550) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 7969786155846221561878) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 3358987) (lf 1071957878195994672) (lf 2483101701)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 8855355984270085161004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 1044942876092203076) (lf 1827031) (lf 1827031))) (node (node (lf 5301854223) (lf 3293509) (lf 5301854223) (lf 5301854223)) (node (lf 131404458762415) (lf 7379508363183486566428) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 8560262102494514708488) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363716799950764785684) (lf 8855220868584682405918) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632900) (lf 8855392024062220468288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007367613317292) (lf 7305703364793423233038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88255274414894044026257412) (lf 918841537910636588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516123) (lf 7527136365566029725736) (lf 516123) (lf 516123)) (node (lf 729175) (lf 792718755695558664) (lf 729175) (lf 729175)) (node (lf 1135041812513980628) (lf 7231871364596804927524) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 9076861030542101807152) (lf 1543626759)) (node (lf 7181033515) (lf 116561319460942) (lf 7181033515) (lf 7181033515)) (node (lf 47834057990151) (lf 7527082325669036064814) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 828740405888663560) (lf 1925349) (lf 1925349))) (node (node (lf 401423) (lf 3539285) (lf 401423) (lf 401423)) (node (lf 62125695688749) (lf 7527172387765978988572) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 8855392017465150701620) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 101165136265228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 153937533632520) (lf 1008895937198424092) (lf 153937533632520) (lf 153937533632520)) (node (lf 1098979476296204436) (lf 9297978755151535980574) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 7896161336625625464904) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943791) (lf 9076861011850404134926) (lf 16040943791) (lf 16040943791))) (node (node (lf 30239724216359) (lf 954858784151855150) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074909) (lf 1008898681950814248) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 108862053597196) (lf 1007709) (lf 1007709)) (node (lf 135805189939383) (lf 882806693040783396) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3375405) (lf 1062977067757174888) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1080981565829988419) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 918829986730311726) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 7305649318299359805448) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946329107) (lf 3228003) (lf 1946329107) (lf 1946329107)) (node (lf 106114751783085) (lf 1134992876326469660) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583948877) (lf 8265060179407863906358) (lf 7583948877) (lf 7583948877)) (node (lf 1071986469458493610) (lf 107764488110092) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302559) (lf 86866653634590) (lf 1302559) (lf 1302559)) (node (lf 101717107859607) (lf 9298077834343338311710) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 8855392030659290234956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107185) (lf 9002983966861419020308) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 8781541981979301953572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1071957877524906022) (lf 1138823)) (node (lf 101716168335525) (lf 1008913531800387648) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624500363) (lf 3522875) (lf 8781713147352444665944) (lf 13624500363)) (node (lf 61026049777679) (lf 7084306414808068325404) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 819754093462863924) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1062950676256882696) (lf 7986815079) (lf 7986815079))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 918839882334961728) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091597) (lf 828752500919402510) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 303139) (lf 1008898686447255592) (lf 303139) (lf 303139)) (node (lf 864792845495992488) (lf 9297933724652820332584) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 891813891356016662) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8560172052492199690288) (lf 4630618117)) (node (lf 128104984289417) (lf 112163272900684) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377215173) (lf 1008900880974069804) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338137) (lf 1062958374113345606) (lf 6510338137) (lf 6510338137))) (node (node (lf 96217938911367) (lf 3227975) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 7379517370382741323804) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 918833285265195060) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 9076770936559321677832) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870386419851410) (lf 878296495806578716) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 134702591025331) (lf 7822230222052832739358) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 8855446067257749012544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856700463) (lf 8781442890692871716878) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99517145063557) (lf 954857684640227372) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564851) (lf 8855301938875533361192) (lf 1564851) (lf 1564851)) (node (lf 794713) (lf 1062934733338279944) (lf 794713) (lf 794713)) (node (lf 1135041811574325428) (lf 8781397866791225835556) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 1062957276547874884) (lf 4764917767)) (node (lf 15772000427) (lf 123151745400899) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821735768159698950) (lf 8855247898978539700270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 6493920521460625080328) (lf 1925351) (lf 1925351))) (node (node (lf 401417) (lf 3539287) (lf 401417) (lf 401417)) (node (lf 7583703087) (lf 8855337961075482624028) (lf 7583703087) (lf 7583703087)) (node (lf 129757137707210) (lf 9298167918430513791028) (lf 129757137707210) (lf 129757137707210)) (node (lf 1080992019110461608) (lf 101166075904012) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 221195) (lf 1134996726765027356) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 8855301933377975222302) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 8265105225299742343240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 828752501322055700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107741) (lf 8855392010868080934952) (lf 8389107741) (lf 8389107741)) (node (lf 778267) (lf 130852286480396) (lf 778267) (lf 778267)) (node (lf 7986815065) (lf 1062950678135930916) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 335881) (lf 3408175) (lf 1071986466035187820) (lf 335881)) (node (lf 90673421238059478307602444) (lf 1080987063388209219) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028807) (lf 8855355985369596788782) (lf 7047028807) (lf 7047028807)) (node (lf 7315693605) (lf 6494001586253917896712) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704491029) (lf 3211625) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607919) (lf 8265105201110486532124) (lf 132504104607919) (lf 132504104607919)) (node (lf 7584096335) (lf 963870381587415094) (lf 7584096335) (lf 7584096335)) (node (lf 68726792478765) (lf 129754720993292) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10551960982613777399822) (lf 963859941058854942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135801968418983) (lf 1080950779504345118) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 9298122895628379537484) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177961) (lf 6493992586751244533782) (lf 16175177961) (lf 16175177961))) (node (node (lf 8486285992611741450374) (lf 954863182198366262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 6715425585324827770924) (lf 1564847) (lf 1564847)) (node (lf 6510321741) (lf 747687708499165220) (lf 6510321741) (lf 6510321741)) (node (lf 2023647) (lf 8707836070477622345764) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 8781623047872106397734) (lf 1204363)) (node (lf 97318121824393) (lf 1135012667535679552) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 6510338127) (lf 1071953478740197424) (lf 6510338127) (lf 6510338127))) (node (node (lf 24740957888523) (lf 3440961) (lf 8781713156148537688168) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 8855193845887406506012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 7527136372163099492404) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 7305793433487435923464) (lf 7449927719) (lf 7449927719))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 16308953267) (lf 8855211861385427648542) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 8855355995265201438784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 8560027918612425900046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 105565532881064) (lf 8264925063722461151272) (lf 105565532881064) (lf 105565532881064)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 1107986673470193686) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 8707836077074692112432) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 963882483530252364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172896167502018) (lf 8855392013067104190508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843417) (lf 792708304429219848) (lf 1843417) (lf 1843417))) (node (node (lf 95668115988618) (lf 3359055) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715651750) (lf 8855256896282189807644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 8855355988668131672116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161893) (lf 9076842994153359736840) (lf 7584161893) (lf 7584161893))) (node (node (lf 1543675913) (lf 864780749122306076) (lf 1543675913) (lf 1543675913)) (node (lf 101716973625493) (lf 9297969747952281223198) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 7822338331533634011208) (lf 117112149942421) (lf 117112149942421)) (node (lf 110620845065368920025317422) (lf 1071957875914293262) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 125906229502117) (lf 1008913530458210348) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466523) (lf 8855337967672552390696) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 85222217662476) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986667575) (lf 7231916400593078714404) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 1071965575314260038) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 138546787237955) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 8855256906177794457646) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 828744803935240200) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 7896125283639350624284) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 8265006136212335362102) (lf 7449731147) (lf 7449731147)) (node (lf 1080992018976014504) (lf 1044925280483049484) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1269899) (lf 878296495940796446) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 7896107270340352737310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834291348) (lf 9298239987019668127816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913457) (lf 9076536755975767752724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 8855446054063609479208) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 738668412469018638) (lf 1810643) (lf 1810643)) (node (lf 206716105719896) (lf 7305793448880598712356) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 110512261111943) (lf 3375413) (lf 8560181070686570725444) (lf 110512261111943)) (node (lf 130304007577765) (lf 1135030259721961539) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1008901980485697582) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607913) (lf 9298239962830412316700) (lf 132504104607913) (lf 132504104607913)) (node (lf 630857) (lf 8265096208204882935862) (lf 630857) (lf 630857)) (node (lf 62129722466349) (lf 1062977062656868364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14966579351) (lf 1008913529518686238) (lf 14966579351) (lf 14966579351)) (node (lf 135802505322647) (lf 8855392005370522796062) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 963886874261880910) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587504) (lf 7969732112650693017622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26940786663461) (lf 900825489529700416) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047702576) (lf 8855247897879028072492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369941) (lf 1062939682415673380) (lf 8389369941) (lf 8389369941)) (node (lf 2072817) (lf 8707908128071660404772) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 891813893100847152) (lf 1597587)) (node (lf 128104447402121) (lf 109964249645128) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943860034904130) (lf 918828887218683948) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 129754721378412) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167620109) (lf 3547567) (lf 5167620109) (lf 5167620109)) (node (lf 131403519221931) (lf 8855211860285916020764) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906121) (lf 8855301945472603127860) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987412517) (lf 7527055295275178770462) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1008911876090347584) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167084) (lf 6494001589552452780046) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29140078370853) (lf 864785697394393132) (lf 29140078370853) (lf 29140078370853)) (node (lf 499739) (lf 8264952085320225423400) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 698136016694919176) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 9076770944255903072278) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 8707908134668730171440) (lf 13221798021)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 8855446056262632734764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 1062924286097981448) (lf 843843) (lf 843843))) (node (node (lf 3288457229) (lf 3244369) (lf 3288457229) (lf 3288457229)) (node (lf 8781505959233624260750) (lf 7822284264148849655836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315628109) (lf 1008905279020580916) (lf 7315628109) (lf 7315628109)) (node (lf 108807456308923179341512744) (lf 792711602964119564) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 153933104447496) (lf 918841536836894748) (lf 153933104447496) (lf 153933104447496)) (node (lf 828761849185206420) (lf 7822239229252087496734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704738771141) (lf 963880277192065096) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 9076689875064563744782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8412490009117514285188) (lf 918829992434565166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 8265060171711282511912) (lf 4362575917) (lf 4362575917)) (node (lf 123159866671304) (lf 12348252172) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805995245751) (lf 8707655926492527198244) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 1062968271664152664) (lf 13355835527)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 900815588220796974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 954848888547295260) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 8855337975369133785142) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 792724797103849484) (lf 15906726059) (lf 15906726059))) (node (node (lf 10478164998020038606868) (lf 864777994370547742) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802102669491) (lf 918821190637289502) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 1080976068271784012) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194609) (lf 891813891221798932) (lf 7584194609) (lf 7584194609))) (node (node (lf 100616656707719) (lf 954862082686738484) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 882790748645785614) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 9002893903664964468772) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 900812293645844612) (lf 3522869) (lf 8707908145663846449220) (lf 900812293645844612)) (node (lf 129753983303844) (lf 6346391615862070296604) (lf 129753983303844) (lf 129753983303844)) (node (lf 57730333745221) (lf 8855392014166615818286) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 7305703361494888349704) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670533) (lf 3162479) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880040) (lf 7379454321087469649950) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 925769) (lf 8855446061760190873654) (lf 925769) (lf 925769)) (node (lf 110016382146554406048989228) (lf 6493929531958414721038) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15100797085) (lf 1134993975838007326) (lf 15100797085) (lf 15100797085)) (node (lf 9076653869361651925142) (lf 8855446048566051340318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1008923970718318670) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 6494001593950499291158) (lf 16577880275) (lf 16577880275))) (node (node (lf 57727649128487) (lf 105558351306816) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926223011888) (lf 8264961094718503436332) (lf 175926223011888) (lf 175926223011888)) (node (lf 8389369885) (lf 882796796832153638) (lf 8389369885) (lf 8389369885)) (node (lf 1974465) (lf 9076870031144286797860) (lf 1974465) (lf 1974465)))))))
set_option maxRecDepth 524288 in
private def p36346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74a916c40f0d32156c226522b8456020a914c005002a1a0c29f843ca44f0bcc40452258c6e16ea911c6370b79488688988aca43f0cec085521d880a0e5290dc8d710bd15d62ba85710bd1486614381d2a42f1fa490ac71f0cae1e9a2c9c40d0ce2147421245918b2217742c9521380ca44f2908c50b0b1d483e3bc86830cc1483628f8424a4171a0c29f91aca16710548595209880a0612903c6990ac61132902c05501010e0e356805908bd0e061c083af0705480e33b86d2a3f706448fd52018af2117a8ffc009000a04aa8fec005025947ee349804d03a9116620b8458a3f308c48fbc49f010547d602f845ca3e706bc0818346a223019488851f18aee1162099c3c3077a0efc5fc412f8266004409747af814e02a457d47ab81ae0412393c7af0c921eaa391c7270c8e1c8a8f7c60309a547b63ed85fb0142461c37d826d23d72484435c90710d547a63c887951a51479e1208296a3cb1a1c0e151e38a6e17a28f0c7790f51477e3bc86830f51477608e80dd068a0e421b2c36506be0eea8edc3e706f5476606b812ca3af13cc28084fb1ab9475633f90fe8347063c01682650345474e06b810aa3a304041a151cf832e07ce35781f2a3030f848c051cd816a093413f488f875a227c4474885922222128e5c50d0f0945fe8bf9022a39306641268020a38f0a0c3a551c5802619828e1c69d2383103c2255073a0e61f4483251bf861e0eea3e6c7cd20b946f60cb86ab0cc146ee06c810490eb242443a51b98d7e074c8dbc0b911d922ee8d088ba8a77004429d51b584960ad28d9c4f11a8546c629391af923e230e48888c2a35b105424d8039087946ae34f86ce92370f541fb481b9236206c46d8630a3530f041fc51a7923e243e3ea881d903a243a8d2c3c30fc1468e20684228893103c22451a1922a22aa8cfc5db0bce132a8cec18f03451f863ed87e0a337015403e51998fb60f243f05197881a199c23d8422a32b43043a5477b8ef617a28c9c24b011602c28c8c0d7020d46168c28630a31f181c21484caa31b052c1ed811502d9462e0a583dd015605ba8b3c3d522cd46263cf87990cc1461e1e686fb0fc946161fd918391be238444d518184960b9c15d410d8ad204268848846810b0424004810c810702140028082902300f421c480f80062044407446180c61182418c9111061118620b85890d5a11828bfd0210f9e40aa8bec3ef0fe945ee0cb8367043a07c28bcc669034545de0cb821506ce07c22a2c5430b7514d629a85450bd145d60cb86a5043207ba8b9c08b055602c28b8c173025a14ee00b80b28a6314c429d85e8a2df0c5c1dd516d8c0e133a8b5c30f06f945960b99165016145a601e810aa2cf0f0c1fd5165802e04b28b1c0d70261458620a8195007e00828afc50b0bd10cce19983baa2bb23b447fc91511fd378e6f185e8914f235c453515b82e604ac00b80b090a3245c428515982e602da8abc7790f914556351914ea2a703641dd514580760cf4085485782e6451240cc81910ad02460ab8090a2a30a8414d83baa21702340594843a216210a22dc41708b5453e20b845ca29b1fa4404514b8d521ac415b513d882e44f28a4c5ff0be63102898d1311085207e40f8848a28f1a0439047df8fb61f7a8a2c0b3002e04aa8a1c4091f0545060f986ab227f1abc3fa513d8d62117289dc6af03e144e60cb81f2a26f0374095513581ae04aa899c159031944c649388d8a25f03fc07c8020a25b195c3d4512b84960aea894c6070a9d449e3dd87c10cc144963569123882e1182890c4170d62118288fc1970d6207ca88ec7f70ffe34c288dc50b0aa9446688c88010ffa345a88ccd710ffe345288bd1170ff21ff46ba51179ae21fdc6b948b7924e22da47cc90911f144563bc87a68e1f1c3c6cd871318811c3e387871b187d21fe30184ca9047208c43f5113922e228a888c6b103e1229647c89091149443e46c88c9924e232245cc83911b5207e40f88b890d32474434510da152236a885c9271231442640e88cca20f229c46b8854a20b228c48b88eea207054c0ab80b2a2031e441e487e2a1ff1b6c38f50fd90f6244448f50fb84960ada87cc6a10d9943de1258719035a09ea36bc6770f52194436646d58daa191436b50f587fe248a879c6e921dd431e1e590c6a1c70f1c87150f18332066c1dd50ef849609f2876c2e105aa306a875c4b50bd143a638d87eaa16b1f6c85a50e7800e02ca872c05b0165438e3ed85ff0f221f8a870c3d3216d437e85c83f8a1bb225441cc91d1071436e85c83f6a1b306a413c50d7912a21e648e8878a1ab106420d85e8a1a7166c283852aa1a306d413f50cf86564302866c2e107f5432e07287870aa1432637a826ca18f17fc37a87e4a18b0c3c8604ad187860f0456850c3814e187c85250c184960eea85fc1490bfe057a85ec0e5028542ee3ed879107ee1f8485cd0a91129209641288c90ad142de1828354a16b17fc3f150b38d0610f2858c84f0173245442c40b7816e003c05c48e587ee2276411889c901b20344728642a15f16b48104871920e21c2436c92710d942b606b8020a157142c2a850a9923a246a853c053016542960a582e107ae0fec0b7884b912620fe49388429043238442543ff904220fa1fec3ff07320ff2851c1490be60f040af50a18966132284fc3d307f9427637383b90bd1) (ReplayFast.packedGroup 6 0x499633386bea4b71d843ac8ff8a467470c917d21b246d485e25e9196a41f11bc2328fdaa30f1a7414291872385483621d8554a40f1da436a51eda2763c728eed2d30d3a0a148c351b989b6136478c511da23a3f8c2378feca30f22cc43081d2a2f30a948b2c6ab03dd456e8ad8fe308ca3f628adc47908da3f5a8a0cfb90ec23f9288ec48508da3f9222fc6b108bd4406351845ea1ef19f490b50c980a248ca863c0d723b91cd6028873488971a4c22549278d2a48ba48ec69524c924561e691ec9223016c8ad490b80b6459242bc05b10ad24260cb9140920f0f34864490380a622aa475c061237123a63a9928486eb19d41ba48e7882a483a470c05124b5237e20792068f9b1f2c3e6418f831e45e246bc7db230d23563fe911c82bf05240af4169829605a20b7c14b02dd1f9e3ed87e68343063c0d041a7831e069a0d2c18f034905860a4816082b705240ad415d8292057220fc40d083d10862068420884f10342134171829605c20b6c14b02d905ae0a5816a83af06440eb41cf8322073a226c40f0899074e0c881d283a306440e848d385ca43da468c7db218d23163ed91008fc71f6c3f1444f881e113a3f2c7db0fc9227e23f920c9113227c444484d913e2132420c89f108120d644f8834917f238446f489191c22312419c8e11065205e44888168963235c258481591ae2052458c8d71161218e48388629053241c414487b922221ea409c91d10250eb648e83ac81ab247406a4827924e209a044c927011122064938880916b240c485424992120922446c909117d202e48a880a8c8723ac321486591d2190a415c8e70c85174e46a85d2904f23442e9481391a6174a258c8b509610eb644683ac8493219412440d590560352044c8270111000e40980029017202c0014815902a000a40bc817000548563f4867d24294b5632b871ea5a71a7402884db23814b463548458a4f3012c93c523780a248da8fac41723e947960ca91e4834719bc0d151c380a2470a8c5c61f2315204620a8810a2ef01848bb517380ba45ca071c15501c5095e0cc825683df065c0f741ed832e07b225bc419096d05960a88164838706540e141c1832a07020dec195037906fe0ca81be83d7065c0f54439882a10e221fc415087d117e20b845e8637066c18d45178836145a0ddc195037505ee0a9817aa16b0f3c85a443b882a10ea21bc415086d44ee030913aa2f701848bd517580ba45d288fc065223d43a630690e8a59f012c0288f0aa59b0ed41d8837ca597142c2c546398c721cda2c4c58925931ab41b59156a43f146490f52c780ae065c10b82a303dd4b16248914ea58700e42488080a58301648a7520d80624832225c1ff08954afe354914e8707125420b857707054af636d871ca57748848e048cd80ae23321bbc37702ea04aa95cc1f500f54ade17f90c106014ad602a807aa5670bfc18090c587ce43128dcc0d723714ac601c807aa55f015c10d924090c3224443052ad8456101c1cb52ab87da062a8dcc3790261245e01a919a920b12d4267435b86b60eea466c21700f51cd60c8869103fe1d5c143844b03a618e44308891120a1cd2455c22b00f5228e204818a8a47014c03e451b80f612be00380b488970644143875723711096098800900f5108e018840f11de23b448b8915114622ac2118425089a112c291851b0c3612bc2e988cd0ad144ee0cb8379227545c602a9170a1cf439c03d52a986d20e52953c19706d21abc0f65241832e4902952c579244547c635691f0a547236c460c91d11814a863f487a8a41b1034333920ca53743741fa51e3881e4a6a2a3c54723c54a7e0c8828f03a54a76206842483ab06440ea522f832249e4147922e83e701840cb837903e548ee33e923aa223065c888529b8aba113290cc19124312336466891111a94a6619d8409072d44461b39110a52f017c8914859922a21648fd524b8ef21a0c92552418d5e490294ac6dd0bd14a4e21485baa29b10248a6525980ca44822c1c58324b14a464308643112223aa900c063240114ce29985e8a51f181c2a8528d8c1617a2945c16702b24a261f98184a50f1da4366490192122402942c2630cda130c92f528388c601f2926c22f249948d633c9234a50305cc096527f807201f291ac5412469222e493888b075949f62028300a4871a8c921527b83ea020a93cc69509be470293bc6570e9549d601a807c88bb105c351849708b9155e0cb91108aa7154c2eb8556a4e708c4041443d882a10f2938c03500f549be367926d8c8e1d2a935c6a10d9d49a62f185df0b15499e1da82b4a49f1274927526589be1cda931c36b0729498619683baa4bf1b6437f52018d46105c2499200a2eb0a8c8ba525d8ca61954010525b881e0d3c90392372437486c45852438cf2490a92cc57d0bd1495e14180b4a4ab0d2490e437584321dc4367436f86de0dd41dd41f1832e07c2929c36b24394946351848f249f19e4369524d8eea1b52925c54b06761eb2924c40b0315491e1f783baa48b1fa43935243891e1b32920c36903e148fe36d874aa47b1d8c34f874aa42f485c3f4824b21b21c9a91ac415246948ee3bc87e90f4d48e612983ba8d37064434d834f03a948d601e9234a46f064434e81d4a2f71a948bd5235893210f2919c40f03221a740ea844d069215643e45231850602ea917c8b12436)) (q (ReplayFast.packedGroup 6 0x12c26d8fcb123b126c95d485991be118c96988b310c222bc48084410b2e128401c92b511c21a7402587cf0fa221642028395072e0d240eb8283051e247409c8f4f06763de47fe4f4f9eaa1fb47ab491d9eda3df242cc4db1faa3dc42ae87ed1fa20a3c3aa891d1b021b643b98fce88473b2c46f80470846216276ec49525c5374e0608ed490b3030476a84951da5108e47087cf084621647f387ed1fd5216602c8fd68847237c76e87d10f9e165c7a784231eea12846e98fea884710141ca83490d26012402c849100f600d442c8423114202e47e3c1d701820a0c1478f791db53d3e2cb8f4f1f9200d478dc05900f53b763e7859700aa4ad478d8009006a3f5c0988f4f06d6030476e4f4f9faa01243498fc91e9e12443f68fc724423f4444f86bb051e3f627edc4bb232d3f5e26e8fdb22461f3c3568fd69fb3228447f873a9faf1aa47ff4f1b9fca1f3c7e492531fd5164e01784bd0b26108490f8f1a8ed71a7402a92b51d7a00240118035097a04c477d83490a3e108445080b92342075c8e1828323721a7c3b5874b247e0bec371827e9f670fac1dd4fb1a18a0e527d7c40b05fd3e9e31681869ef7102c1804f79880e1db417f4f7396d604546774f6d8fda3dea7a9c05523b13b2e0608eca9ea31aa48914ed786ba04c2211c89f0845375e19d854c91c3030476b48599ee604e47a84423a42e3b0a023c8df08c607d40238497045e08c47d28f0f1f6a108c7e440479ff2011c78b80c71f79112e300854e884701248ee40479ff208d446f81f508c6108c0238f0b1e1a013442c8f1311c23c744938f1509363c44333844a924f165c3e884a11e36492c09c8efa90b3118c24a84911e2a3c443e786671e3a112e22587ed1e31011e46f8ff9046a108c42c92c911be07d423186931bae011c942876110be02e445888ed25a649947f1849b1fad011e0238463124d375e23185970f9e1f442508fb124564a1442f88b125a6374e7f4924b02723d4a42cc07703ea118c24a849110b23e8c9078fa91f4e1d843e78fb30fda3ebc34682890e764574932485983ea1a4c7ec869303ea1f3c3e8930510b24a1405c88ed24ca1afc7f08fdf0cc6199435691570ef23f741c492a090b31a4c7db8fc51f864994356915711da0d2442c49279f72238449391b71f611cd6204818c88473fe411a88df00ee07d42318f6d1ef2375c6e98efd1e163c3478986930ec24b3c39a8f1509363c44333926511da02e48d09237089a0d243db916308463bea39ac7cf1e3a1fb439a8f189ef3237c7fc82351eda118c7bc91412593031c7d1514183ea118c34992c925b6136c8a08fb91fc64a1424d80b91fae23b493252db88c64b24024807703ea4b6c1a49163018e3ee47dd8f4d25a6126c4568fb72226199c0189225a53a146491252db8d26118c0ea9233017245047f188ed093649947eb52c983ea1f3c7d880c7245701247dc8927236f1fb47e04fb180923fac8ee8fc49edb01dc0fa8463092a12447b691b71dfa3c543e787d11e3a4b2478d4f6d9eda3ea43e787d11f664b247d851b78d2648ac7eccfbb1fb24a143b091b6a4571a4c02487cf0fa248ac33393050d7e23bc47691130172227c94281d51e9a4b6c7b753058eaa1d8497fcfc10fda3f12915cf731fc24b247ef4ff984563fe478752219f9a1a4c7e58fc71e9e4bfc44f86ad11421f4405c8fd303aa1de41a487c8a41f137489186a91f5d3fe611580c11d9d3f6e26e91230d523fe246fd20f1fb648ac02b845f260a3bf4789804f260e02040118039006a3c4475e8efb097a4c2478b86a524063c3c78d92af0ce2149478e84272442237a984c04f25f2158c78e92411e1d4c1e10d8f0ea60b4c1404152bb9f9a3b3c95d8fc6a60b48ac10d82172607031c7da527381f6038a90bc02f242d48ae939922b26033c340668ebca45749cc91552ed8a8210f2915d22b1e1d49ce041927325c13de67ba84db1ef149ce979920f045649cc97684db1f914bb611581f51fb634fc08c8fc924663e92939c22b1ee1461e14281d29fb7488c7ed511d861e0d027edcfdb25e649cc88e4fdba5da3f6c01c805900f93fd62b18ff49eef3ddc2ad8f7c9ef33db40248f751ef23dbc0ff9186a5ff3f547e552fd8622038a97dcfcd1f4a07fc7da52f9805e1a4490b92f7a442113297ac54f0bc6132a95dc02f242e1a4495d515b842e015c8bc51018aba157c7f54fdba2b601648808fdb1fb211ec7f64fe789ba136c7f350b38a9642ca979c05908b53f567ea87cf1f994bc602c9100a5df18ac0bd52ed9f9211b47e552eb896a0242974c3b507094b9e40a885ea41f483c04152e5897a468a907c055241e4404117823125ca4b9c26d8f0ea5cf3c4c0638fb8a5cb483c10f919b03ea0154004813106924b9c88092e924664b9478552e9a5c63c4a973c055241e44048cd80392446456a970c0c701823b32907c083233600e4011800900aa07d40988349241e4b849738f171e263af47888691242e228488980b911de48dc9328f0b0ec2085c78652e7a5c201548cd803903ea00240988349241e4b8c26d923325cb031c0608ecd042e3b2a971c0c11da54b8602a845aa5bf441493251b7a36e4992907c45b241e3f9423d8fd69fb7121423c8fdaa5bb4994333803111de444c94e52db8692458a96cc83f02d94b5e34891c0a50b0124142869303a5) (q (ReplayFast.packedGroup 6 0x1a040de531f904221ca98ec7b10fad4c6e0ec82b6a6331fb41be4325860a0c9298bc6850d021faa98ac0e50a554c4e2d4852aa6231bec2fd87e691af17ec46b530f87460c9a986c59b0f1e1f52985c5070b3615a2984cb2b0f220c9a983c6230fe94c16461852aa60707948ed5301902a2192978c7bd0f864bb638687030cc14b964929140a5c71e4494352e187921e5c3f152df8ee20e0296dc30f06854b4e2ef84cea59f19fc21e50dba1b61f8a964c1df06f544462fb87d522221f8a963c3f7257742e43f252a18bc6133a943c30525030f2487e87e282e30f6c30e811b0f6e05c41aa9279910a211a93bc6ab03d9495e3a283ef056e017415d5255862a143c071500583f24012929c841118d48ae44e8912a44b42a43f1522184f21a040e0521f879e17fc37487e4a43306a41a0520f8a1616328f6c7950fa9478e3c38342a3bb071c1a951c38f1e1e4465351b98d5a11628dbc0ed02bd43f687e8326a32f42a44625175868a0ed413d515d8bee1e3c3f151418f1e42d2890c11906a9444640e891ea20b1a140de5101923e20743ec50b3896e17a2856c279049e1c7284dc67d0f52195c38e50998a861c9a849c10f0f620dfa843c1d905694206031845aa0e300dc0df5047892e4bc280dc05b21593ffe34e81d29ffb036418d4ffb9faa0eea46fc05d11bd3fe602d92809feb017c95f4333800e022c19981c08ee301743b84feb9116219c1364fe98ca249da7f3c67b235515ce34385729fcb1df418d4ec38d0e00fc7614fe183de43140f84fdf80c20d9c0f84fdd80761a1419e81c09fb312349764fd7912a0fe27eac6e304ad3f3e32b86470f593f1e10791109efb15e4246845e8ae700fc21e456d8ae615b42f44f79880a08541804f77807a42ca39dc69724311ce619b81c08c7b1ce431e873a9df319cc8d14ebb8ce64b92018c0311d76032c77c4f7589661b9a7b8c30f06fd3db60fa86d49ed71a8c24986d29eaf1ac40f74f5584e20eea7a3c4af00f93c663b0846f0d7d3c568d191050d7d3c4e34281c09e2319140df4f0f8cf606fa018c0311df13bf62ae846d08993b5634f92869da700dc03e4ed18ce64674883929c806300c406690469d8707c40f781c1218a06fa455c687038100c60188ed0913f1a1c0df41bb80b2117203fc037037500c6029803103ea01fc958908080ff014c83888ab113e406c03f84630062014c0038023006e00d47fd8f6b0ce607ec84c849f092e424c843851f253a22848d091c309b202d4154909a913f00c40fa80530546146a269c03700f501fe93d80319daa014c01884d3210200e424d807e89a700c40418463092a127c84390990d223b4a018c05321263c3c7b5889f213245d480d8efd210200c428f84d3000e00dc7fd86730106014c2318497253a3b0c8434efd8072127403f489fa126014c838889f210200e4455489f9e1e3dac77c802b1dfa11fc28f8667113e134c96e88a9006e1d3440c8ffb233a101c12c83009e1f014c9384efd8d161a4c963901a9d873b0c4504efb802e042a269c05309a53b5611590709da73be431c87550ec2426c82382a920e208ac7bc4ed19e8e030477c44d3915641c2266c4cd0bb2134a761c69d00a202e492b81d29d7b1c4c3bb48df85621aac89c4771856245923b5cf770aba3fd231cd2df242d14f61f4837e8a6714f42994047808e015c31c876b22423c4a3b5c639008e015c46f84630ed601ec0048023007200d47888ebd1df612f40668f0d22f23c648dc86950ee23c5c24f8f150a3e108445091a1089224742ad91ed1df91dc634a9217114246848e0804f1dfa1dc4098491d809e478a3b8c3671e1d1dae31c9307008d18e6023805711be118c3b5849f092e087c352849d03de0a0c06092e124e201ec7698ed11daa1dc4761802309b61a5493c851f115a22bc889890108424a7427d863891c315747b8476b91c22474023805704361dac02584db0882237c2318691238222b488980c100f6008c01c84a11da2199c912491d923a4c0a78ec6311026236a765c7610eaa3f0248ec76b0096136c46f8463123a3b2a76ec30f067d3b2e023876b0882237c250803911991dae46f8edd008e1dac10d805711be3b2c03d4edb862e472a3b5c76b1f913b6612986609d9700e489084a09ba70d9c09749278a9610fa42cc64f0e391dc602b91791db51dae02380572241164e8808f74808f011c2c993008ec718b40c54593808e4b82211c69f0cea1d8c36743638cea1b3a023c04711be118c2118f0b1d963c4c967869d0b263c5424f849b1e2e3c4478783630ed6374c8dc8efd1d7a4be42b187ed1e391dae25e8ebc86c710141ca8397061e1a746ea83631d7a4adc25e88590eda46e22c9c8df1d963c4c34e84631e1e1dc424e8f110ed63bf42ae844d115a444c09c8efb006a01ec75e80110b251dc67878f170f9e1dc478e89271df93b2e24a849700b23c5478b87cf224a3c726e9cf0f10b3199c8e188b31eae218435d925503a91dc678787cf24a63c72211cecb11be108c24f80471ba6237c24e846310b2136c96988af111a03047688f550e9a1dc42d7850309763b627aacdb91d9e10147a7c39525660e5a42cc8df092e4b8a211c04708463b2c46f885908c63d547a74f57915e22344569113083e140c28c862d0b753d56202804b25a622cc430869d072a0d247e34f4f88c6) (ReplayFast.packedGroup 6 0x38620d1d1551c1d01d62618153161e19b40a880850a32109c4548819034601d40fc8c131bf64ca46f681170276308c2da8e10831f37c40a88a99004600d46f380ed02a2069c42a88a7031e109a05dc0bb1b9a02fc8818de0831f03bc54c40bb877209f449780bb0e6e033401185e70bb6367401c8037006a13446e289571b72063c6e5869f050a4df439d849f240608c46e0473b9b6a37142ed85e51b92153c28f8c20850b36d46dc8dc50bb60edc2f28dd1068a1554142418f840a063c42a88a71fb51cde0649103018636ca1cec0e710150b8e3c78c28851305440768a98850f149461042858a4a0c845f940bb87720ecc05d91030575098e1b391fe842718641ce40bb8176084c0ab8153017e098c0588d9e84c7032405dc213077209f449780bb04c6255c0118db91b3a19bc101919d109e02e414282871b76010c39d42878ea636e433780230406467442888ef050e372c10e8dc0850f1a3435f848308ee122c6e28dc71b9200f47be8db5026e36da142c3b904fa055c0a989991709084e1dc827d125e02ec1318957050a36e414381f5040a07dc6e582131b750a1e3378753004605440a9919d10a621d44aa8db305124a2417142858bb6179c497803909a20ee413e80bb04c6255c0ab8153050a0a1c0d1885311f223a405f80b11bbd0a1e01c815702a637cc2618be3051202c46ea4285807207d41428df309862f8c143885d1bdd0a160fa8039040a07dc14284c31c4e084c6ff428583ee19bc0fa80350ea61b64011815115321bfc47e881910ba069c0768de484c7255c2f385db1b9e37e413187371b6200e42688e2b09862e2410281f705091cde0648dce84c719bc6e781f5034621544538263007203246d842639b9e008c2f381510bb6134471584c31532109c0648db1006a03bc6f540bb925e0ee413e85e702aa05442ed815722c200dc01d84d1017638ac6e78db11bd6130c1318a990e6e06bc0768bf08e6f2e240fe8209050b381471982138d4a07ba05dc5db0bce055c0aa916109a224bc01b83b904fa1b643a98213017636741428dbb03de1a2c3528dcb04124b72142c1fd0e6d02ee0ab815304c636ac2618be310ba02ec142485d8bc20ecc89f81ee842700ec01b815702aa458401181af10ba36ac1318151098619b44748be315322fc447d8287114e468c21380f51bca368410984831bd121760fa87530db200dc6ce87371b76084c6e5868d25b91cde0ab8153050e1a5c02181d310ba240439b80bb09ba36ca4ccc289017636ca4abc95726e637324abc25f04c637da142c95705120a1470249578bce17842ed85e51bb20a1c6f1495582ae054c05d493f8176376a497c3b904fa179c2ed892f1c2a36f449f84cf1be209942608956927f36f470a83b904fa179c0aa81510bb6055c0ca91610042134470684c3134e027449f492f9332179c0aa85db02ae24bc13082631b7206548b0802109a2105c6e3937d145e136c9bd492f877209f449789991c52176c2f384d1220625524cbc3d707f1255e0aa8157134a269c0104955877205541d9815702a60ad44cb8957004226a44aa8e2f1349255e0a989ab134e255c717c0ab1bbe130c6d94e29877209f42f381550bb6055c20a80211352133c27489a49c3f387c24e8e2903ee080c6d24e299bde07f46d14e1f9c3e08140ff8dee9c3f37d40fb8e00933305540ab8dcd133200840ca8df704be37341dc827d0bce176c70f84cf1349387e0a8809f1259380e248848f046d26661dc827d125e380c6e6815702a6105420b8e291c5e00bc34e80511c3e37dc12f867303ee46744cc884e9c3f192c0df8e1f1c6208a40648dae933302e48c389989c3f07d470184171c5e10547148e1f114e485a70fc0510d3a055c0a9885f250a26660e992311bc124be2f381550bb6055c0cb8021082a192c26889991b9a24bc6fb81bf041e387a497c15104be24ba4ccc5db0bce105426889990bb6179c20a84d104c2269c9bec4c1097637126d5c0c91b55266632581511332098c497c9a7013e24ba4cccdb9037e083c6e0499782aa055c4cc899700414dce1308db8a5bb055c0aa91611b8a00dc01d8d9d1b6a120c96e85251ba21a146e0820f26e54dee8818db2a6f3045c0b5537780ee077c11d53758d6201947615373867206f29b8c7010e1619829b7c41b082e16329b6c67f0cfa15329b5c885112d4da637085e8a6cf06640cb82b4a6cb17cc8db5363823e049401053618b22165428585bea6bf142c2da854ea6bb0cf415e535b84a20aea9acc415083213229abc79b0f4219829aac42909991eb632886450f594d4e2f9934aa6a317cc9a588b90c614d3e0b28f7709994d3622884a0a263178c2ef858e873b05bc137d1310c6109ae137839d04d54d1e1769346a6970f2c04e8160a693119423e8e88a68f076415c47e78bee1e5c3f391af21a54d0e1df82c326853eb67368ff704023eb29a2c05f0b290af634281c285730af41d882b8a6870904136533f84764cfc119534183b20e0299fc67b03854cf615d8215057d4cee3c887951a99441681491051f6907b635781eca67317c446253378a26038a99ac05d03d54c16982891ea6671aec3ec5331a04a1fa4814532f8d0206fa8f1c0e523c54cb62fd87e4a6571dfc28b532986ce018489a53278f023ff2992d1a721694c8e445886704d14c7e98f8296a643)))) (q (q (ReplayFast.packedGroup 6 0x458a4c4ce4303ee39024c2cf0d1e3e07e472249578b6216bc2d38d4e9257444c495495584420d0a49fc93f1c5a11e4711493f88ca11b471249318d3a014405c91c703a524be00a91c49257199c8d1491d9c3a0824704490180c6162a47dc03f109d229e4538da891d31dcc93e487591d221d46d648e991d238040fc8df491d308041038dee914f38741008dfc90eb36940fd8da290bf1a8492743758d4a0dd242ec15102a6482242ac6a70e95213e13b932e8fcf42c48ce473b88d6470239bc15502ae065c03280208987373426180cb1b5d130e06084c31bc11b4633282010d7d130e029910288bb17fc1e787e4889f212c1fc442780ca3d5a1d9c5ff0fc90e760a8832182a60612171c841124a1f92144c6750da10a1e0a88153050b061c400818484c705440a984090309068e07987e6831f1b6c91e40418082440c0c780c71b65063e066804083131a94367413582a2054c0c340bba25a1c7a04bc03b26b901ae36d91bc8083382403580411c2605540a9809702560dac3e78e1a812f01ac6f68097026a165c05d815502a2176c2f281071bae041209acded0082384c03587cf1c3604e46f3924b0fa2386204bc06b1bda025c01a80bb8272379a04bcded0276369a035c0411c2636f40a9806b017604d47078691012e369c01c80371c1a37c423481fb1c1237ec957921704c6386c4508ded2342013c2b1844c812f081c1008df11c1237ec01d8de702a6098c04b4135817601ac0208e130312369c10381351be200ec6f34189817601ac70880411c2600dc24a8df103f644f46fd4135840e08046f88e091bf63f1c04b40bb8082384c03580bb026a12246d34135807211ec70640bb8082384c03580bb004636f42f381510bb60a1c01c8037006a38346f88de70996485c25e88a9103206940768a9100f22b1a05dc6670cd2383401f8df080d738440208e131b7a01ac1dc815502ae02ec0108195032e193432d82791be237ec01686690d2607ec09a8189031e1afc4778851034a0a148d681a2850b150429f8de7064238620c7c64d08c61224237843d1b4e383c29f83831c321f2c70d418980d60104709815702aa02ec010864d0cb60ee40ca8279032e37ec3498df103f604d435c8dbd0346384c0ca8df1032e37ec0fd815102a6126c4c282350c6e10240c441359b7a179c2ed8e0d099611ec31c874d0e4102ee0208e131b7a01ac2f383b90bb6105420b864b0cb238342658e0f08f612f450d84a501761d343908279026a089470441358d76262205dd217222623bc348847b25724992020cdbd00d6179c0aa85db02ae010405d8021082a105c7068e0f099612f42328a1b026a384424f81a2826b105470686590cea176c2f285970ede1c743f48e190a9a147451840bb817638441dc819504f2196c020806b0cea36f42f385db026a132c3b78720826b06546f88151076e48d424c8de7087a14fc70c8345064224c404e899a817736f40ca83b904f2196c020807500d619d405d81350d961c848cf849d034504d633a8288817702ec6d3813508ba383a09ac46d0176369c6de81951be200b402081351142063c75d8e0c831f01d49274135832e37ec028869d02aa054c8d0891d245a11346f68e1b0ab204d41b58e08817736f40ca8df1032e37ec1dc827902a207e44c0809d125501d60aa815724b90106143806b00ea01040fa80bb1c22127c70680371be219cc01a8de7077209e433a8dbd02a2467c25e818f033e3dac7078465158e03bc33a85db0bca34dc65185550f46480c32787248177383401b8df10ce600d46f383b904f236f40a885db0bca165c28f854f233e12f40c7809d15a901066de81a300ea38340208e11006a379c28f85e50bb6153c6de919f097a02ec5dd404180ea38346de83b90766010434f86a50d460adc70782851b4e127c8cf84bd08ca02ec5d940419b7a010401a81a2837b206432140419b7a010401b81a2808301d403586750082127c366876f00d502ee1188e0880eb01ac33a803f007200f46f88da71bce02ec03a8499037a0a263b786cc850f369c0658dbc837b379c6d383b90766055c0a9868b0d3e1a943518e171bf60adc7078043026e37b40de855923fe0d2491b885f1162113c26f893e850b055c0a980bd127d06f60aa8153025902ee0fa81f91c1237ec8bd86a51bda02ec09c8e1081771264369406b925e02ec6de806b1c1a00e40d1c0cb1b4d025e09b8dec80eb00e46d3803d012e379a035c0bb1b7a385449783b904fa179c2ed841d0cda130c268807504ca37c401b803b1b4e379c0358097827a3842035c03b1bce00dc6d3841d004605442ed85e500d6025c8d188a10172068c0de86851c3215542928cb101da2b520d1c03b1bce00dc6d3815502a607d409b8ded1c1247fc096820f069215e46fd92371c1d025e231848308d6068c709406b806e369c0d781b900d6120c2358e131ed6383a035c1af0076379c01b8da7081a008c0a891a311420a1450c8bb3158e01ac04b839c850b00ec6f380371b4e05540a88153026e37b470491ff025a0e1c2db818880eb176c2f3841d09a202ec6de8e15098624bc1dc827d00ea00ec70482851bce0ce41448bf0850b379c20e85db0bca38642aa828680eb176c2f3841d09a202ec6de8e15098619b44978023077209f46f8818f1b4e0104704807502060cec61087eb05c6) (ReplayFast.packedGroup 6 0xd661ac877320e549761e98c54a0e71d940c582870e261c0c31583f10fea43c43b79073135644ac1b5926308c207cc0d4818d046e01dc92e87c10262005c86380df096e4a3491d525d83524b742bd92e10f9141ce3b7828707e243c431587f50e1a41cc92e8395031a06a495c86af259d4ae60d4870d0e064ae496e92e1125e198400d80b4a5c30c4c3bc87bb068a04042dd52dd8e261c3438184a9094201e420a88e7087e4bb4080860b0efe154295cc417257149763e1925ca2570fbc89552cf846e01dc05a808b21b14ae6976805f0f76448a8f8c31307750d661ac91f08d1310bc3d28688a50b192432287c8a4cb37d41a243598eea0d628d6c60b02c9214e47c885286b31db40c582f306b2054c31583f1235a1fd4931817b238e47348db805f072a12943e287c324ba10bc2dd51f186b247c43bb86c50d961b04932527d877643c41278660a4cb062c0a9862b07e21fd4931817b072a497618787bd07760934127892f0169493e0308908a45b48b463b80a7164948f65df8ac7152948c60db8280a3e31da43f687f323e2062a916c0a501522db2904c3bb049a02d28f8c3590e8247c4901c1a9050147c60a98395061e0eec12691e31356048c093811d2246458414051e5a1aa47228b0c1b522c201ec25251e38ee245641c247af8f5e2f1a1acc3ef0e8a0ba412590fb24ae09ec1958359218217843fa51c7a39a46dc02f84a8a38b212c1fa51b780a647328d6c32b1ea9467e00b8130a30f0b6c1668b96a27f062c31587f4a16342c40d2513d8efe1982896c0531355433e315818aa17712ac25080592245421e02b81eaa0e7092c14390cf04f13ffe1d582929fcb10a42644fdb814e187c0b74fd985c20b5461f4fc784f60cac1dd4f198c560fc43fa4e338e9219824f1cccf193a1f6c1e189e31c661ba44048f1917ea0b544728cb51f8e31341ea91670482224c44a8897107e21b4854883122ba1f943f08cc50bd617243c3918f0852222c2f183030a9a155465f85970b6a0394054918b1992050c1488b33021e04640e283f106f632427e3cc9d1c2e1d141418cb50e9a1ba464e83c308c645743f287e1198a17042e1878d08520ff444988c90ee61dbc80e90272046107c3e887cb1142408447f85b50c7a332426c85649e331ba41e18713196a17ec3f28925113a3c646268f7d859a459a78cc3ef0e8a0ba478c90fa9daf1ef43304e33999e202464e83c31dae38ca7b5c5a702893b5e1e18ed71eaf0ba48774f1987f20ff41e982db192207645cf4def8df637ba717c24f1ee9278e6678c9d0786278c4f38e2f0dd2202478c8c4d059a0f548b38893112a21b443490a922ba1f943f08cc50bd617ec2ff8787196a2aac389842917ea0904134819d099632fc2f184b5015215541488397225e071436580770ee608da78cc6e9193a0f0c4f189e70e8a0fbc78c83fd112a21a4854915d0fca33142f585fb0bfe32d4555871317ea0e5c1c886cb05da07649a382b7047e0944134819d02ca36dc8974f198dd20f0c16082db05aa2e7c5fa871321f632d40ec85fb19221f94782c3d321bd3bf644e83f89c5f333c71788089df342d407287870aa538be64e83c31c5e3b5e5fa82d511ca0ff465a8895215245749aa8cc49da31d1436582ed0eed38be64e83c31c5e38ce62682cd22ce2254854915d198a38cc9aa8cb49d7718740b74e3389d232fa717c74505d2092c1f782b70576495c0518e2f173e490416d917d07fa184c3158893166638c641f83d702dd38be17486cb0eed38b641c8ac69c570294714c11502d1389e3a38f749c47029c0b748e58786235c48a8925074a239270ec3e90775386e05482969c33046c30e816c9c2f249444e83fc9c2b178c2644e1382020592708c6f32659383e16d83fc9c1b09446d04e05815a02bc0108e0181fa05926ffc5ff26951d0e0d487429bfb1ca41494dfb88561a226fcc8d10bfe43d49a54df7836219826fac3b504fd37ce198827e9be30a0413f824b05fd37be050826c9bdb0a5c6f5c86d112514f6187853c9bd306a411e4de785d206dc3a1c24b04f51cfe39f87430cc13796307934e8667055c1994db58c1636d2368c6930da1378e2f693129bc31a4478c463988f618e26efc46f25f11cee022873a83470f240d14ddb8c3a4de26ecc3c7236d09260278efc829f00cc768414d81ba3b5a06ac14d01a902260a780888327064c12444b1882212c26ddc2e51b7532c61e78cb09baf00cc77c4dd580a23ffa6e8c5f725c1373e1e693109b9b00f47ec4dcb882e47c26e4c3c32175371e83987cb0f9e418a4cdc3351335249e34189268e6f105c39b489f807e227a22fc06508bd370601f91e49b7b05443f587150e0a17a428886609b770fbc3a481dd21f536e62f983c70b5e18c445c93649b6f077c02982369b6b1a040e08db381fe05926d8c3cf0bfe20e4854815f23c642d26d7c5f701de0f3c0af4dad83b2476a6d5c3bf05aa0fd2563c5fd158d369e6d38661062643026d3c1dd0e8643ea6d2c6150be618c2086c10d02d9368e30e811702d936861f390869b3f0ed40d4827a9b3b0f0c8ae4cb18bfe05825f1c55b1e092eee3fe84f31a152ece02e91ce961f00f42a392ce958f027c0b04a19867e03dc8e449ab87e24bba4d3c4c5098e17a21acc20f24810d5e1ac83a306ad266e06c8fe4924f00f4493499980aa)) (q (ReplayFast.packedGroup 6 0x42d42f590d509924ea47eb8e27128e3b5a264c42b0f4a13229acc7451e321ef43e1862b02a60c3c1f793590f0e063430783bb068243549d486810d8a1dda9acc74507861f843f186e90bd64d643bb818d0d8a3f5a9e8c2d511ca35ac9e485a707fa225444b8839103a37fc3ea93d315b14f363a28f190f7a1f143e187b1225630ec9e893cd184a1c2c9eac42b09994f4618783c327a2247c491881d07fe2b1c54e930d8b4e4c343ea8c3527a71e1c8e853d18bf60c3c1e18d9d0fc630d43c391d1031944ae187874507de0ba412590c12256495c88153cf909605ba9e6c3ef136626dc612909d26e24ea471353cb87aa0f5c59253c99b3a35929e3c3b5066209e29e2c341068606dc0b193c3a1aa19829e0c0a516fd4efe5f593ad17fd4ef637a9024a77704040c653b983e624249dbc05d13554ed60d48235047a01dc48453b3859a0b84643526d8c8a49b246fc8df121201840bd53b18232050a9d7c23f07754eb60e39000a75710ac85d53a9876a0ee476c53a7876a0d029d2c0ad00414e8e057817b05760ae41da88eb06854e8605781db057d4e5e92092dd876a44f2931c3130f0944f61a08343007606fa84ec9b3136e1982536ca6d14e219825a6c3110041176e19881648a63430487883130cc113262dd90ba865f278c40483590a62498c9c28d15169a4b7417c87730eea0e24115818b0bb6282c507862b07e23c6484e832f031a183c1dd9293099217a42b7842b22794b769318b4d181a4e1468a92dd0dd21c04385876f05c60a1c560818b0c1e30341e68a0b141e18ac1f88f191dae4e6466b87c1213a34ac03381190b4e4e5c3c78e131a494b769318b4d270a34543bb86c50d82062c3598c0d0c560fc478c87b125ba2b046ff883b1082207449287d70fa645042cb87871a4a4e7e30384291c2a153296ec5db0c1e4e647ba86e5099d2d366068c5b270a34541628241079a1ca439e87411a3e02a498f8b4d02a60fc43b287690eda4b745608dff013a20dc41e886d105221ac14a80d104ce0714033819d03f208dc5d652dd8c1e4b7298fd18b07ba4c7a9bec291069605a2931d26326f94e4e05180d0a6fb1d146068a0b141e4df4374939d0e021c2c1718ac103160a1c78c8ed727264e2c1ca42e3879a17fc1718dfea7270fbc3079392a73b34549c2c4e91a3d4df63a28c0d079a282c507937d1a2a3b443bb86c50d824e1456085ff1bfe210449287e322ba1e1c69286070852132485083950bc619841878ed70f094e1650783951fae3c640c5537d8e8a0fbc37d84c31da21ddc5d686c105a6245411f91bf248114c64f1880906b214c49c292cf0dd20f0c9be87010e161d941fe8893112a232485487e50bd617042e185f7031a0a1c0c5862b07e23c6486a90f10f624e6476b87c11c2633dc6c581190b4e15a289fc3eb227d4e6e3078164a733183c87890d50cc20c4c3bf938987764a4c2f4537da70a4b3c37483c307fa225485487e51b3a17ac2fd85ff26fa384c56c5385a70a1dcc3a2870b271206329cbc7e1123e4e5641881449daf1f0c76b5389850e0fbc3079389031618ac86a938b27270594878832d01fa4e4607b938f87764e361288020a717076c05782b8a7130a1c1ca93890fde43547eb5389a19e45f29c2c18d270a0e249c3d35d26514e169c186e907860ff444a90a90fca17ac2fb8e1326f94e0e16d82d517154df66b288d71869490615b92ef05753f5e0a8830f26e514c61e189e310120d6429882c124c60be41c4925d07ea225441c90a91fae4df49aa9240a5bb4d646fd92dca6fb3f5c17c822b0d964df49bd93818c1e4d642ed90f1031618ac3fa909d065e4dfe1dd84cf252712cc25a8256865f0ed47ba832ea13b1ab43e0857d894a4a4c254456f8c9e195c3fa909d0f9215bc2be84a8a6fb3f5c30793590bb60be4365873d0e8237ec96e937b87e2062a96ed0f1065e0eea7ebc3c305820be41c4925d07ea225441c932926ba4b7456c8dff1fad498e3a282ed24c60e52920d3111bfe49029bcc251057d498e931818c8bb7176c2f384cea4c70c3c1f79262a6e70fbc3e187bd1db1498e0a883bb053a062c315817b24c645f2920cd9d15d13b668788ed907751fce18183b506a6071415f453193c620241ac92410a621b2c3bb86cb07121cf43a087f304c60634878935d2652183c9ac832f26cb0eec6fdc257011e133a197c32f06560c4c6fd8660a6bb04048d652cf859a0b545f545318a620e5418783eb04c6062c0c6862b0fea43c41dd87b10f8a0dac3de89ab01164b3c05a87770dca0044359935d0c1e17a426484290a2d4d768c383fd112e20749ae88e51ad6169c3eb535d984a13a461745318a620e529a7ccf10152315292ec3d524b914c63a0873d061e0fac3b487ed0fe2062c13191e313560eec091812704ae448c003808f00f612a425285310b7549064048ed124814cbe051932d93560ae408781c506ad3f5e1e18bff184a0f4c96e8fd6a6534c4416a88e507fa3594989c89521523672988c3c317fe30d497cc3d321be3672920c9e310120d64920818a9c470f5c71152ef80ba07c2920c74507de054c315917d24c605ec0579241056e066412992cf07294b8686e83fca5bb42a441c88d7158e2a72967c7c30f7a06343bb86c50cc2264c86a89b705b6183c4728a3ea5732e2c5df928d85aa2392839c4e91a29) (q (ReplayFast.packedGroup 6 0xf345058a0f0fb6135c39488df052e21bc3b68e071f0640041a583ac89af0fc431588570d963c649dc84d71c0e1ddc7c19001046a1ba41a5819d2645135e365860f07e218ac0a9877309ae0eec045929304ae02d4029856e89af0fc43158f192772183c18884d7047201e403b8021011a133a26bc60f0bb50cce62d8cd7175a0be40e3830d9e4a4cd4800430b8616062c8958c5b1a3e02a418783eb02a60eec1278a0b141e0ccc186920286670c3c1f581530776093c5058a0f1e320c363e292f11dae34ac36281b70d12169c2dd91c71e690c2e18593d903150c2e0c5830b07e218ac36582f327690c2e66b8c5b1a3e02a41f8862b141a28245d681c700de0b2c19988df1e4240047388767236e014c0da807a811302a41ec8241058a0f343ed8149013a37fc41b883d10da222c414886b05220a5c185830d01a209b4133869703961cc426b86f9004e02249804ebb814a0f7475d48f7a1ea42d2199c0a907e218ac12c874d1e324ee48008f21201e1dcc3ba87330e624034805866509d2136437f900711ee017c40691cd016a1e240db833320214e1e435883ca623028c4d548a59b3a2f322bad1dd07560a42264c4d91ab910fe0c5818d13c60cbc40484c9114a10fc1f8862b02a615d478c938707764c4432787c104ae003c00b808b27c54c461f8815313c60cbc40484c9114a10fc2ba9387077618ac78c93b9261a435487893990f924c4417c87730eea4f8433082570362023c34484cf26514f86315815321aa0fc437282550bd215bc289807900ee0082988c15327324b3c9889000a733192432b877927324744994531182a60eec11f83c30fb6497496783f51126381c4459027261a225485487c9262236741478f2510ae022c7c1825706961b948af8cf6a70f0fc43158f1927721ec40a9930d21aa0f0c967925d07ea224c44090f10fb60c0c1898311270e1b043e093e727c20be42ed823900f201dc0108131135602340b285e90202145a9f3cc83224231529c3c313076a0c0c0a9930d21aa0f0c967925d07ea224c87887db0f924c449f082f90ee61dd49c3866103621a249ea9328a70f3dd49c353e58f0e1f8a9f0d0271c0e4004146888aa6234c341e192cf24ba0fd444a90a91b3a31f49c3810122c310a49af4575a61a4b3c1f8862b02a61cf48b083bb04ae003c00b808b011e05ec09885e90aea16049f0530d8c1e182c99451618e821cf41e192cf24ba0fd444983f102a643c43ed830306261db43f687650ed2408c703902b1116217c8b090251f6a1a2412e9310a2c31a143e5902890bf42743308241139d10fe0c683f102a643c4315925d078610fc1dd824f22c23c641fc88952152217c98686450d824f9419f834102021e9a9f2c27104ea1dda986c3c3278a24bc3c388e70e1a1e943f185fb099a4f2242fc24f049a1de43bf921906860d048c3816304e209d477085e9096e3af4266885f019639ea8b0c3f102a60eec11f862b24ba0f0c3ed872911be1db43f6876907f24c34449902b1c0e4004770886d111603041a6829718a924be9e286610f4e182c86a443f87e2054c878862b24ba0f0c1da831306224f9478c83f9112a42a49ed93e727ba0cc40b285eb0fca1ba413e8775125e1ab43e0843e925f06a4330892f0036105c8b053dd84fe1dcc13c443f876a4f6c0da833102ca1764307860b27ba10fc25053e7876a1c0c373c6e704fe17642ed53e5876a1db43b2827ca7c704c40bd53db8e1a4f460db827ea61b0fc431582c1276a461a452d3db03163c643de87c50f861ec431583eb061e22940c692cf02a643c41dd930d27a24a4c30790d526e2133a9e8c8e527a231b4492889d22cd4c365f58c3b22ce48ac98653778f4e0d0a452cf190f7a1f143e1862b02a60fac18790f107760934127818d26ee4f143c388e7114a1dd413890bb0a8a0cfa452c2590e9a118c1e1902707fa407444a90a90fc61f846ce85fb0db219b420f88a50dfd4f6e0c593db031a4b3c31581530e7a0fac18783bb04ae022c047817b024e4f743f693e18ed21db48bf53dd8b7614cc8d653db8fda480e3a083eb061e0df41bf87650eda018490181eea6ef0c3c16082cd230e273c36581a926ee0cfc31ec0f701fa0082264c4c910120cbc4f1863d03154e5e5ba8d7919ee381630f918c91ff212c0b4463da7b606343a282d511ca4f6478c862b07de4e1c31e82ed0eea183c0a990f121aa0ff44498895112e220485488311b3a23fc1dd829d02f6043c2308e13179a01bc70248ff8c1e1ec47098cf707a623fa709c60f1c2538160a2813f0b2e0394250889f067d23fe1888e050fe518f61f787451e320a0c3a6939703ea1b2c76886e90786118c1fe90272046225434690a91b3a1f843c687d10d7e408447788ed222623fc20f863d203a1364246901ea72f1ec41e183fd112a225c854881d27ba1ddc374870b0fc21e1c9cb913d0d5e4f7e1da82b6a7bb1acc36286c10fa61e1c9cb53dba7b206349ae9310a0af118482b53d985d21d1478c815307de092c87d92570d5e43647f044c990120cbc26489e29fcb181c7f253d787ae113c6d153cd80424d6607e81b9067d1326264818a928f4f3c1fd44c9a79a0b5470b93cd0e8a3c643e287c30f6218ac0a9912b061e0f0c9e8935905da1dcc3ba84c9031a47441a085bb113e42ea264c7bd0f8a1f0c1f787870fc6) (ReplayFast.packedGroup 6 0xa025e6d21d28765104a35934f28d22f34a3293ad160a51c608a8f2512223e0aa37d1ab0d9e51b635087f4979b2f34a35d467172e0b7c3ff8c86979b2f349a7d463172d2f369a7817d02e62f34a34cba528c701bc73d4bcda75a2a5473d8f83026e04ec038811925ca40845da8bcd17a5510690e9463281e0154029946918aa2c9408a9440a8d351a41658ba50f5e2c14780c1151e0151a6a328f24a8cf0b3c16587ff17ad51963d780a5275a2d0aa31d40f28c30154896534f9e4a4d3c05493ad178d503e938807b036a0cfc9e4c3b504f14bc60d480352791489e93b818aa43b4bc490e838707120bfc9138775087e0e241c38bad00de503c69583590b4e342491186bd1d4d489e90e92f1070e0e2417f943b063a0224041521da5e2489c90e545f8ee226aa972c3cf217e2104972545d8a2e17a29b2c7a70cc2152486a523d879e056491e90f526c9516619883ba979b16d45e652f188164bc40c5541980aa506403d52f1887e489c50792f124ee0c3ca2c945b86fe1abc9db81eea8b30c3ca2bc12328ab0474a2a818ca83306d4a0c52f1887e489c0a982ff25e2316aa2ac153281247241dd5409836a03f419f451b80a6146a978c43f175a01bc5058a0f28760c740448d090106514c66b830f06fa4bc48e383bb0f8a3b5c13893a7281215144ab86bd0cee3a9aa29c1c71ce1514602a817aa89f13cc68f544d80e23422a25d41328930154098522785e2489a704ce091e4a45cc1dd51939c123c941dd805b2325109602a8424a88f079c15b544585760ad4355944380ae07c2a20cf01018e3e0aa1fcee31d0202f4794543da07240d43a79036a87710fca1d4de78b7640826d3cde70e06369a8e7c23d046a015c8e7543b9a621ffc9a1d3431b3550e60f0837ca593048c964443f87e610faa01c3ef280550de37484ce887f10fc4045435a3fe4ad2a19c3ed2181379e3868de6887f10fc174943304964362a19c43f031a0544174824b218a062ca17c3ed0e8a4fd492054298152361aa0ac12706fd10fe21f8c8907aa0b340c683fd1126225c41f8831285e0bcc0d48a7914ea0544a0a830f07120fac1dd833f049a03f407b940700421dbc0ef8234a82b0bcc0d4941507e218ac46f94292863019c03882370d963552a17c43f17b201bc64482cd07fa225c418818d285350a42d6942da6ba3642a14c14701ca4e6c6b984e91b0d4f2686c88a5876a0cfa21fc31d087e22949e4838903520c3c19f80e5078650a448f8925106222747be8c61285701c42d88146a8530e2418792190f0e1f843749406a7930c7421f93c8a84f4d7463e53c9831a49741e183f9112a42a444b883126ba509403885b1028e03949cd84f7279150966ce8d48a7d336746bc48a5a30e0ff444a90a9063a10fc04188a527d2461c0c6806f284250941f586270f8a1af4a0787f50ed23a0aa12c5bd28471af42d88ea70eea3a02a10cd9d26ba3522452d187172e0f540c683c307ea225485488a4a83f17ec26087e483db07b488f81eb00c216429f4c31d087e461c9f48395010639eca0ec06f00e22ed29f4c395063a10fc0c5808324ba461c1e183f5112a42a40c688a500de1dd474687731d1e05441f892771ce207ec7318271077638e419884c127d122969ae88a4a8370f4c1fc5419806a0cfaa0bc62b07e2237aa0acc89170238ac68054138622035c19f541187861f8aa07c76d0c4e50363e287f4a817224c1fe54099bea0cfaa03c1a905e60a02a02c74922f9500e3a487470a61500605081650c1e35ca9ffc71305014d0e2798d869e434d0c1df88691e414ff62748d84a36f20fc05291b70b9a05ba9fdd29b158d4fe60d7833ea7ef06741a053f587de1d2415b93f38d5e3c629dcc3ef0c564354330830b0e920afa46fd3b911be3c6293bc3f10c5649dc9dc8f18a7e302f413c823f05211cae123872b052d4fbe1d8827ea0af20fc7ed4e1b9e32034405184dd09b6415c4d54deb9882386c6f58daaa7db0f045634e1b991231046c382411c354fae3d88f18a7d344ac0b253e1907e4f661eb8fdaa78333fc6fc8ab4a76b114c2c853a591320fd29ccc83905aa3c829c2c19d068d4df60cd8b4ca6cb2f5c7088bbea6471f9487a8cb0a5a7043c1bf50f3a15217fc87987e4a407175496951c7849e0eea8dbc14b107e21b49be888aa257183c30593c8a2231acc11d500f8dea09041344f37a782321a799ca89014a2a8a790c89507f5384e0e38f20928f18744a34575910221b40e385749bf70c0c445428d87560a341a94ddd87ba05ba504d0a90fc9278e0548d1e8ecf055418890c08adf17fc1e788f702bd0c2e05793a4811310fc19789e3061602242b7818a8d131f141bf456f981a1a24315874522fa1ec41e6856e8d134e1468a815307d60c3c344873d031a183c1dd87651bf51a269c28d1502a60fac1878a0b141e3c643e187bd26e20634307937e811310fc4f1832f0616062c60683cd011218ac3a2917d0f6215be26b8d251a3e13a468a8e130319135e3c785ad22210cce3078e008113303462d93851a2a335c1ec8241058a0fc40a983cd141a28243ed8d1f01520224560860f0666135c394873d052e21bc6ee8f25075a1d9c181936489af0fc4315817b1a3e3c642308f3709b23cca199cc0d18b64e1468a83f10c5628245068cd71a3e02245608857058a02a419983d90482))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac1f8815103520cfca0483bb238e03dc33091c9244f518411c921d8d3e51b2904c9e3031947961f5830f0f424d5c76b9438a00b43741fc410d8c3a04327f0c24b05ca09ea7d8c5f91fc1176e2ed89e3026a3ec403989e3031a18442ed900505fe1c443f590f386760592802c07313c60634308818b026a176c87987170e0e0e5418783e9077643c46d487e9068a18ac07e80f721aa464c76b91c9276e0e126d3cda71f7a401474150f393c601cc0c6861121e61faa6d3cda70402081c7d1519382ee048c08e91e4a30f20c40a350c18bf20f047f0c0ef02bd176e2ed89e300e604d40c6818b0c223f84878918704961d9c86083130c5643548c987eb0e2e1c1c13b94030cc20d1c78c86af01fa4ee28c9c61121820cd40b2518780e6278c2ed87f705fd440e02980570569176e7f089e300e604d40c686110bb61fa4879c281067a05922edc6110fd643cc1da85db04f143ce1dd827506813f864f1937a9e0302f473d4ebfa75a335a74ac201204538268c38bad0596316a6d4c32b03dd369e73081fb1cdd2f360da827893c71fec03949cf8c5204940bd4993879e2b1a497c20903fa402a0f5d395108d01ce03983e526f5064e1e790be8007064c001407380e607ac4f189930316054c4e7892f21812c1689d8f1893c707ac039899321f61d14404499383d601cc174880883d7102403982e7049643644f18073030e0544862807313c6061c17381eb1326191432787ff21de054438e939b278e43024c9c151049607c492080151325247648e8da893c701cc17381eb032e092ca1d815302fa278c0d4920904f6252c6d38a1995e613cc57149e380e60b9c0f589cf82a6092c9fa90c51fc24bbc4f141eb881207ac03982e7139e06a411982352326061a4e7c07305ce07ac3ff807321f6092c15a89cf002a50ec3a38749143205444c94a1984960ad402d843f00a6005487d8a19160a46ac4538530960b06dc13c4a19960a2e9454a8bc707b60f3c7ed90f31089273e12580b32206006c4c9c279036e500a0f5c07305ce092c86c840903d51f7e1e790f283d701cc12582e7056a05cc0f5843f861e0dea0f5c07305ce092c15a80af281e05cc0be815321f650eca17843f03d61fb40378e951cae0d3c738443f8496264c54a9403247a06dc38c827a83d733c42798cfe80e707ac204818b03d601cc21f8389282d10fe20492a7244e0d9ca2f8f1886b301c42d8814480e701cc3ef818a80e710fc3ef921d03d6316c4e782cb03ea20241ac8d0900e61af41ca80831d06508c3b492230f8a3c624e7c43f0fbe2eb40d487df243a20244e794611431273e21f87df03d620241ac81a9243a06344e78a19846e1dbc14049cf9a1201f401a939b09ee34523efc40903d5161e1e785ff264507be13a83ba83d7487421f81eb141e161c0f781a9139e0c3c0ef833f031a03f43ef49cf83d6062ca0b858683df273c0c581ef00ba278e03089aa83df0c3c50781ef0d5e51541bf49cf98b62eb4165933513c63c922c3c43f03d6161c66b818b061e0dec50794568b0f10fc0f58c5b243a161c0d4823303164bc421f8a0f031a1f7c029807700b201540bd8d090c52347c69580a90886046478147df835228622c3c43f03d6316c90e8bad038e0b2c80041eba43a50ec2c381eb03522f34704830f03be486419f8787030e0544a04810102c603dc86c828123921ba491d89cf12ee435452f837f014a184c2fb810f02d6210c3ef4e0983523afc11e86a522720174030892f05021dbc9168e0918aa3c045924e099c120b3c67f8f0116fd3afe0d4805725e244e43298187143343641da8a18979b50ec90e81eb2412161c0be8aa3282e48240be819703520c3c90c81e11d7e2f3479280a915c53afe0a9830f238e05f44a5817306fe1de4a208660979b0b3c3ff8af2861b39140658ebe83d74d3c90e8587030e05445e681eb061e0c345cb806f077645cc3d7ce7b1c8e02fc71c430d830e2f340f5830f061a0174030837f278a0b2c9b2430d830e2f340f5830f02a207bc357837f061a0b2c1dd917326c90c36087818702a207143d78b0507ba05a4424887128ce4ebc14841eb838a07ac030830d172e3154592806f022a395a186d46728c60c329b2d22d1e490c363d7830c9c6f39140608e36a69f161c93b830f28b6161c93b806106f207bc3558f18979b015ca074587a43a161c0d48233046a464c5e68186a41306a41e7892f24320cfc3c380e5216a43d485f5193a5e206a44979219067e19dc08080f721b20a043d38199049a1dbc328865d004201dc366512d80aa04aa5e6d21d0b0e06a4119817d179a44b40a9921d125e48244d54bcd82a648740d4823325e208d402a817700fa1b2436190f1125e486419f91c723221e749b2492f876a43622c3d21d28762f34187837d06f650644978b972326061c0378e7b0b0e38e402d80bf1c8d464e087830f02fa049c5518c8300de36c44178f6a925f2f34187837b28320df490e943b269e061c9e282cb1cf651948c94587861e05448e3940921e20eec9ae94130f7e1f1c09085872392192c4975413825a4764a098343036e44529e2c30f02a2471c4c9898f1dae1f0c3de87ef036e51049e2534f861e0dec1be815302fa05cca0c934f059651a673d8f2528cb02f477054418cfa0a029a7c30f238e264c4c78a950ffe3b5c91e81b70e32) (ReplayFast.packedGroup 6 0xf3448a882b0dea237c5b1860f0ba20f645a1830f07764a4c37e891f1242230c4358ab526ba05943c3921516ea039426885f70b5a3cca37ed15d0fc24f4c5ba45d18c1e0f343ed815126ba2dd48ae86fd124a14142e88507111e2dec18186272711237e37a83cd0482054405283dd11be23e448c883f10da46dc0b48291021e071421f935d19ed23e60a583cd0fb61f943f085c10f0e05bc4228869075a0c0c55a48df87ba052c1e682410fb6457448c8921107e222c435816f0606403c2e5819d0dfa058c19f482b879a1e2c12087db00e6026c879811116fe3cdc415891922ba4d746c7482b87ba052c41f91b711163aec0b48cff060620ac6ca47938222102c0be83e500e6026c3c590f302a230fc58a80a50f260c3c46f482b821e1a223c9d47117fd1e2e04d8731990e13cc63b46fd879a17dc3c7915d0b5a247c461931502c9026e3ff9139259e23541ea8073039631041df83fb0316225c40e8831112a09043a681111b0e37ac39487310e663c643d884e9285a21a40398c4114ee29cc18e85ad0faa1f5c3c3878b0f26241c41586432802026c47c881901ca1bf40a38269040e0692483cdc3120d4b3e89c80730ffe072c088831d01121ffc9ae927722ce4b2644a90a9284a13b49f452779a1213b468f520980e630341e19167112a42a48ae935d186947ae9c989aaa27301cc3ff81cb022232245f58c5b079a0ff444a90a922ba509a85fc78701ca434a51dca3b147e00827f5c15121aa183c51f4f33883a14ba135c8d723d609aa6dfcc7709da3182342c33f0d0a0d0a483cdbf120d387603181309bef0fa49644df5861e3872483c869120e0eb20e5d2cf0396316a397c2410e5d2ad61a083bb033a08fc1344a19820247441a383131bed237e1dd823f11bd278e5c08d9b048202943978d86928b19f487f48df8e5e30ba41ec3410d0244f23c6c3cd22b909ae05086fb04d514de418813e869701bc5ec42fb846a08f402b9138839b4a4c1dd41cb859a0b146064111831a1fec08841a1a75e37d2088c18d03422bd40398a9d079a2a8c12082c514321ffc57986f507ca07340a9862b122a2b64088830f06820d0c1dd819d2526403c43589210fca45742f58ae9271214cc2858aef0b4e102c810411183422a8c0398a9d15ea28643ff81cd0c560f945798949128a2ad446f82fb08160f6437a87db079a090416290291c0e3c94800878d0f1205cc7c1811106960eb47f5886f012a026c39581ca85f70f643ed83cd04820b142058e0720020a3c17d902711161fb41a6902a85f7219c98f41cd83421ffc5798aa300e62a7412082c515123ccc90441bd87e606320d0c18d0292286403993870ffe43cc0d08c410bb60f2c1208df524ee0c0c18793851a01068603993870ffe43cc50c81a1013a090441e830f1be906862ff83cf0ffe28640398c3f03420c3c1ef834301ca42fc9728841186a249470887e5184a1ba4303818702a618ac1dd9389252614dc26841a180e61ffc61f89b1136a17fc1e7938721e6052450c89e3275a0c0c0c39417034242fc65880eb01ce024c0e689190fca1bac0de41cd87b21f6c4458247037b102c81490010f1a1e240e541a1a82e0c0c03983d9136226d41e787db21e6052418e88371082222c4928245048e42d43c6878926020cc417d81f5081640047da81cd037a0682980d3b901d6039c0e5840b2001072e0e681cb26014ee62058f58a75b0f642ff83cf143201cc1a18db101ca211485f92e51c56210461a8b15124a0f9431581531c221f941dd8c250dd24a4c303854709a14e161ec888b0816382a93bc3cb106e219c0ad938504cd37d61e58341068606740728df49bf701bc0a3490786064fdc133483d848202741e5807321e605243ed8dff106e20f44358267120e067467f834107b237ea17dcbff21e60bec93b93ad171537d66fa815aa70b03949c253b780a601ea9c3c0730ffe4e1a9cac62902f54e1e6448beb1bf2321a50cca1903194dee85c90b494331fec50c4def861e505250cc7ff14321ffc6f79342828320c40a04def8ffe37bc9b2c073187e13cc617534f8232209299ac07118314c8e07792e4a63f03044834def8f0e3b7a6e7c3cd1b9e47ac6f7523d8c52049c0bd520995c61cbe397931ea1e70b3c1628c3e9dbf23dc6ff4df5a70e099a4f1d3c117fd176e620809d15e909ce0658e4680e701cc4f185db241205443088df50fd61c5c383827307de36ec91e853084e701cc90486111bea1fac38890e902a2176c0d49323071243cc9d9925d07fa224c44b886d1062207499a862b282e0fc486a934f068a0eec07280fd020203dc13991c928c208dc35991d71dbd4a9e08781429dbf321c67f91e51dbe4a9a9a7c32d02c93b7e0a187d7069e4fc476f533593c6062a991c073241218446fa87eb0e0e1c4438b90e902a2176c0d489e324320d1c9ae819b075e0c4c18780e521e64ecc1fe88971062062c315941721aa198490e823900ce475c95352f18b5a051a953d1e5028d43ce0398df513c643a49ce4df58bb606a40398df50fd23f826fac073241218448798df4a3cb16b46c74df59bea01cc904861102a2176c4f183eb21e2479491ed0cf21a937d603987e900e6482430881510bb6278c0c58df5245b18ac86a4df58f421e6c0a881a903160fc431588df21e237d491651e5861e47941f591c6a45b)) (q (ReplayFast.packedGroup 6 0x2cc15c81d91c6e3b7c48a8a190666475c6b84edf962a23546174ab58332065c15b4a1982a24e44435494583ca4c0c02d82b8908701cc4218c41034234040be8b8110ce366c16c81151f06361c42b88d5814e3c92433c3f311a9210e04d83e1034205f40a880730ffe43c455a9365079a219c3a387490fda25145388cff16fe210c6c281151432029c71b8f2510ae3e0a4a2c2d91e6d219e0d0935d03421ffc04d83e1156a4d940be8867076a0aec15b805d226e251467f8cf705b21e3c8144945879a210c16c90291f061e3c08a8b7490cf06840a8817d01360f843ff8ab526ca43c4039923906860d040b1886703621c7c4a2862722fa4354893486782a20f340398e3710ce210a55ac09b07c206840a887ff21e205f40398edf0e8e1fc43a49365156a182c3d2879d27852ad61e69215156a210e67f8b7f1b1e36148ae88431c093b7e0d087ff02fa403c9ae809b00e648544a2862722fa1ec41e684d7156a363a67dc6270fe925160978945168633fc67d82d90dea045c7c549458b76251455ac2d9277925165bf91e5022a3e42490c2071cf521ae19f8685037d219e37a83cd156a219c435883f12421f942fb93968bb7077415c41a1831a068403991110bb506860c38153128a0c3c04d83e103423afe3f683bb0a8b0ab41be41a18ffe061c0a98945061e403c04d83e1222218ac3448f190a8a0d0c1a081a1274600ec4a58af315de42bc9b986f50b4e16ec34090368a8b0c3c04d87871d7e3b7c37a894b15de4dcc2d386850cfa151481b41a1813a068254ac2ab23b525163ff89452685176e2ed8ee0928b1ffc0c3900f222201cc54a87ed128a457c5798f378dea4094814902b21fe1f2c33a9022928b1e1c75f86f5128a409254ac09b07c2054c878862b00e60f3478c87b121ee457c4a58af30dea135c79b8a94a2bf027477050f780e6026c3c387791d7e3b7c37a8a95204a1c8c87b867d0c0e1c7c32784b322be1f2279bcf3715d146de28585b50c0e10a42a64a9595e62a5435d9025204619d4367864f0e3d44fe091811d00413cde8f9815307c24e2c79b90aea273217c03082b4a22344440c651219b5a05cc9a3511181360f841f98073050e1ffc71b90f1201e0b6475f8d9b14e22bcc3c3878f013a0b8c6c786e904c21bec8f99119030e3b3c0d890f3077642bc129938b0e921fb48e58a6ca1e70ed418993f51c4e1982857c3e121e20d0c1dd80fb2719403e3ff93649fab371c8354f37876a0c4418582ba9d7f366c76f8af29c6f38dc5c582d917ad38de16982df187d217e15d82b50e631aac0f845718c0e457a29bc34b065e5072196c08b1fa904460378b8a8137026c039857110be072c08881510c22062c1f887f705fa0cb418783890776059419d87eb0dbe095c007808b24e20c32196c5710222217c0c5815107e218ac398861100e6072c04d8e3707aa0ff4449886d02ca039419d832d0fd60eec11f86df04ae003c045808f135617a408791630b021fd43948297018a0ff429b88969c6f15c442f87f7289e34ba186ce37018a0c326e1c5ad1b151cc62b887f70e61217e204809a8ae3026c03981110ae205f40e5885f07123afc6208c891a622f641ea83bf00de0fd444c8897105220c46e14ebf80e604442b8817d0136217c1c482f907d20c3c0e5831d065e020ca0e8e01247a1f148f1913e9c03488c4ab8e8090bf01cc088857102fa072c42f8c411a620efc92e83f51132225c41488311c02355403885b11b7e0514068810f2621380604d80730396310464482411a620efc92e83f5112a21a419b8395282e0fc470080671d7e0bf4116876d0ee6361c9c08f3389d235ca75fd43110110cde0ce83372802099a700c073039634c462083bf07ea225c4188899105232246e1cdbf285203426dfc073188250049ae80e525e2364242fc09b022215c40be807303960c741978dbf24120f3442f925d07ea4c3444a90a9120e01cc0e59209079a0fd444a8897106242a4a1085b1028e278e0728164920f01c4a1048a39c0220aa42fc571022205f404d831d065e49da415d46100f91cd693881648ae3228c04d41118e6a026e415807301361fdc17e890707e2072c088861102a215c418785d10d1216ec42f90211b860efc1fe889510d2278c3f586e91569370e2d38d2a90bf42bc61a468987e2049c34445718222241c0a8809b07e243c441580730fee0bf431581cb0c22505c6e18f330fd61ba42b883bf24ba23e444988951c0e382c998888110d22ad41818313075a090464384fb18da1c54382885f243a408c3e5902b0f824f9a2b8d4170396316c75f8bad26ba18443f5815107e243c431590d5039634942d6902102ca3b842dd85bf0142345438a87050ae20c4c19886610d8608d22b8c3f10c560eec9c482570ae2022c4d54f3380e6044404d882b03961fdc17e8907282e278c6e1c611181a2ffc9df83fd1716225c418881d26ba370a6f5c7b72241370e8008c350b5a05940728143028e0d3c03391110fad2dee28985e894e703f49fc49e38f0e184499881651dc2025c1328fb4920f20ac0c548f9877e0fea46fc83f10da05a4148810f038a0dea415c7fb013517463d191d08137026c2e888088f2707146fe478b908e1bf641881428ba301cc04d878b21e604440be85d113c631022e8c11102fa0f94039809b0f1643cc0a887930482) (q (ReplayFast.packedGroup 6 0x1cc3cd87a10c56435446a816506760cd407e80f7012e3b648a89227271d3a16a3082389c671d1c71948d59bae054404486111b7e062c31590d50fd21e843cd809b07da43c47428ed90e9223540b24e858f4243cc4834537895214da70dcdd702a2022404d8dbf03160fb487886111c360c3c31590d502ca03f407b8915271e048c4d54e4582a2184431590d507da0c3c91c90f10f424d5c7eb87491e31386e6df80731c1a0c0476f8dd702a2022404d818b07da43c4308816501fa03dc48a839513563b8479292b51e01243e1fe87b1121e225a706c7f7011138061df826c9baf06346dfc7fb011120f641e87ea94334644435491582f243541854907a3ae4ff46b848a38f4618243f546bd886a040c89445a58c0e13442f185548a6f14dc6c284ff1a8114de279891489bb00e426644c990d600dc19f434b88c6375a19bc5b10b5a3522088c6bb06964572068c6510d9d022604d807301a20cdc18783e709ba054c08884c901360cdc18783e709ba054c0888089031a48e453c8a7501a2354c8a883bb087e0df4128811d279a3b5a044c09b066e0f9c18780d100e613740a98111011213261c483010c561d141dd8f19053a0dac0bd40898136044406884c90111137e32986a726f20082044c11101a20cdc0c682c100e60c74180935d1c1a022496483fc89bb04440c5434b8b5a1e3c880433781a2026c088818d03160cdc26e84c9069513761608d3100e631041df8d0107a60fd444b8831113220a404d8dbf26860b0417683951b0e1d1470d43378222034419b880901360c74176808928390cde04d811101a20cdc264c2ed10110cde04d811103160fb40c6813501a20b04039831d06020e5426f83fd112e20c43a2862b011243c43ba8083204e3a3474888e51fd614dc1998337065e05ec9b1810f0992137229bd2b90d7a34e226fc39500e60c0418e8bad01121dd40418d090d7a3a3226ecd7f1a8216940a2433787da0a7419b44c982e64ad426e8e46866f3e2c1dd432f84a24baa12ec25d0fc1044620580d1863a044419b8387071214dc0398111066e0e1c1c48edf0316063404d831d10121d1478c83690f8a0ae405184c9065e34c41fe8899112e20a44188dbf01a113260418e00866f044404d8073143206340c5813507da0e5426f88a31882340469882d507a60efc6d58893112a220443488090e8a361c48384c9077608fc15583372861241e78c87b12659228e26f811114320634039831d065e513445183fd112a42a448348a3a89a0b5499a44df9432062c0c6809b10121d1478c87b1201e137c6808d31213e224c44c8897110220a44188dbf265e034226fd00f1432062c04d88090e8a3c6431583ed031a04d48788111063a0cbc93b83fd112a42a481388e51fd644ac4518e851e6640ac1998f371356391423084df1cfd40ae2768d389e6735746a08e010b623ccc2bd8e80a04f01cc813500f943201cc80780731432044418e832f24ee0b54813cc2f09da3062807cc4105aa34c27eccfd9181a0b646974f37861603dc0b24f3387da18a40bd80af015a0ccc7c5802101ee4cda76fd3831b9f3cdc6064a19881204424d9c6570c9e1f22421c831108d06862da850b02c710a489441118342210c088830f1366058c0c586891b2e169c810935d0b75058e0d08843022226cc04d83e7061e0544039818b02c61e1c31583bb047e28644db8dcf1fd528660c5880907ce3b7c0a8830f1aa61d148908f1926e64d6450c41639dbe0c3c6a983e702a20d0c07e80f702c64e3c325913d1b5a05dc86a4edf87ce065c9b38173087d38360c5830f0d12026c18e8745011244842de8d09289a020ca118bac9aa7048c98149b3861e026c0398e0d05aa4e0c0c589b7136636b45398d529c1b0c3c6068a0f14160b4c5d68dad14e6062c6a9cdf702e604747068020922b13b46a941118222210c40448678cfa1c7a088c8671086068404d8915076a04440c58d8709921d1415d44c9813605e47c58f32822324541888313076a1d3443388430342026c039831d03161d14315942f27ea495c0448f1905760adc90987b10f9202b40b981c51f1613243c381111dbe0b5499488e523e628ea76fcd1f09d24462264c09b1f160c0c03984c91dbd3e2e188819b09720ccc7f5830a89934ca4285858d0b2e3e2c16a88e5204e132480f4f8b97fe0f4c1a987d5111322244894f3785a62eb20dcc1b9068d0446188819b136e0c2c07e8347035e00dc0884edf8622066c5078d1f06160ccc8394ebf8d5e1f2248ac867108606840a8809b0e8a43c41dd8251031618ac48a834301fa03dc0b190d5061600844d58e3780c20ae248ac09b0e8a3c643158151077609448788779122a192c32286850f9203f407b9363061605ea48ac7791c6d04466068111270639ea46acab501fa03dc185935b057207a4010486790864aac04d48438342054404d807302fa0f84421830f122a31044338d9b05b20eec46a85458fda151246ac151061e0eec1288b81128a361c05988d490cf219c48ac09b03420f840a88843061e48e4039891523a20d0c1a080fd01ee06543ff83bb04a23afc01081e52632251275fc64b136e29c452f871f05b21bd43c79044922b210c187809b07c206840a88ebf1086026c1f081a102fa01cc3ff89150cba192c71bd35d0f4d24560a8830f0776094411f8ab5128a) (ReplayFast.packedGroup 6 0x51f66d8947b876a09f2a32c3130f3a1e128d4c3d7235137760528ddca87f031c1864e35819e033471a4e49a87e031c0678e48a8bf517c810545b88d63a64a328ea69ceb516c75381ff1ce951e62f185d90aa151de1d78340a8eb0c4c8e554738c221faaa38c3b5061e4902a36c3cf182151ae88f823a8623002418880fb10d549ce2879272a8cf01c40a24df582a637d274ac711114524be4978e9488ef0f040b0446b88ee41ec2359082a8cb11a474f447788ee120c83a53778c7a4df49bb545f9d16082482e545d8cee19ec1a0545b83fa082480948919122226aa2bce39019a39ea4c0c98105aa260aa2ad3570fd5513e7dd900303f23a02497c92f289e07fc738544f925e3a32a26c31106265172a20d37d06860d040ca863c9cd3510473a81f71cd1510610181fd1f5150960ca9424a8770c3c1f5837aa4e70c4493950718d0241c2137c61904de05aaa1cc3d707f550c689d82b8a85f1e941a0542d8be217cc2f78adca853001c00280b0a84f14443dd858e95db17c42f985ed15d931a66ce8c68a84b065c119542387d61fd2a10c2c91b4d4b3e1f587bd259d507630c826f02d94f3e1eb93cea8333b5c3fa4fb3861e3ecaa0ad415283207ec1038e70a833398c1008fa4a82b3f3480581f91d19504ea09941503f6081c73a54159cd208047d454139fda3a9c0fc9012a81f1a0c3d3540d876a0d1274ad0011d2a39eaa05c83f28155006316818ca7fb17c42f78b66a7e30efc1e189ba970b2e149f853fb8be217bc68c53f9907e46329fbc151169b43c45a683baa7e34fc416582c5170d4fc65ef82d317214fa632886450f4d436e1e190daa7cf36741e190dea7bf17c42f785ed1ad14dde0b280210bae038a342c3430ef21a149bb4f5b9f0e3a0409b8f5a970b0b5416682db17094f4e2d787d6a79b18542b253bf9e6a3a2c05e8eeaa33f003c8cf428b87ba052c145532182a64efc0bd5301913e4c8426643b3879e42a498083b286a3169c08b878b1b45026e3c8809a851720fc440888b02d20a2c1a8538f87864292981d38f2606333a9c7c791271d4f1634081c2a77f0dc41dd4ffb802e0c547fd523388c648ca1b8c371277d38361e98e0ca1cf014c8735127800e449a9e1c007000a02ca9e0c017002202c29dfc0dd277b1e0418d411b87b6046a9dcc19f17593ffe0e38fff23b943ce08a90f2a207440c03d53b1827e210c0b453ad8692075a9d1c60b1b654e5e0309136a47b03b491e53938c5248429c8cbd7033e30fa9c7c78f19894d6693880350022042a136c6f526b1090e1de8326812b090c04a826ca71b1bd46e4538987e6062a9c3c03b04f14e166e88d78a52305cc2c741d183224a440e8538187861f929bcc7b10fa94d9e07990d2875b09041e283aca6cb17ec462535b87924d663c887e0a68f1c4c13e534380ce051299bc6450d020bea419c833064d3bee4228879064d0c7e0038efa84d321a41d6831f04d14cd69708dd8a663506c9b58356a65f06ac13c532d84f21b6c340871ca653023425b531f8e0e1c5c76b5319802e004405a5315a6d22152988c79521a54c3632387a8a6071e546c853018dd20a02978c5a727611df63be87a8922b0f3c48a52e78f06144c18d52e58e3609f2967c31706f94b2617281d925730f9c87d52ab86320eea93cc7970bee03cc9405277859a495e1e093faa47b03cc57450f59bae43d46e85227a00a3762911c195032e08d2904c31506fd47963db90e0a3c713845274dd5881e375287fc83f21fd0af611a82bd0475476e0538ddaa3a31e1c3f5519187d6503289ec795064d44ae2cd91eca24f001405a512187d248f2888c1d91b420ae42a2c3b50a89375602892e71ba943fe4498daaa15f42bc6d04a099efa429444a85c1141143de0b5810f268236b43f693dea1e70f6c440883f06a205a40e280a3056942be1da8dac8dfb1bf441d507385aa0ff2822c3d31b550cb6157832ca05740a405d902490fb0bac43e42bd806e0af2813c1c50525403e7808e1a90fb0764966934102e63682419c83310f902ee33e80ba9fb30db415a4fd78cf607021d2c20720450a6641a89130fad0a5614c83a505293e2e33b86cf0ca21ea279bc6e909993cce0b185e3231d237e1ee88de9e03210449290e29c1b38348704edf833a0a0210cc2191eb1386e2ff8dd89c331a949774e0da6d60fd26ebc3c70bf203d40af4dbf912a506a4aac035020924564c990f51c2123561ed8e18915719143d44537807e22aa10cd271006a0044082411b823618741aa927902d9085e004801100f5026e2ff9280812f08141018e8c8113106c20a854c80e7022404d8dbf1bae0544308818b07da43c470d8073061e0e246fb8dad077629cc0bb811d04a23b7a039ce1b1bae0544044809b1b7e062c1f690f10c22383404b87eb00e6059407e80f7122a25541da83130c56435446a89ab07da4e8415f8f190262086410b84610af614da76fd0d50041255604d80891bae05446df818b07da43c4308816501ee03f448a935d00e6025c7068e1b0776094431589ab21aa4d8c70e85bb13322554116853692ab0d041118536920f25541a240738112375c30880731b7e38347ec81510136062c1f690f102ca03f407b89150c56435476f8021065e241a76fd461061923567198715120d025e7068e1b1bae0544044809b1b7e062c1f690f10c22)))) (q (q (ReplayFast.packedGroup 6 0x28fc38984d0803f1e441e188c5250224941d18efc8037005450789b705aa29e40c6818b026a239451f860f245900563ff800d94e202240068347141d00363fd8525063a02044a58a710c96007c00a800d0cba006c40487a914f21e4442984fb1475214e00a801b09724e6c7f5817d0c4e02cc4bb8a5114ca476405381171e0d02262928419082a224c44a883f2152214c50787fb14f21e4446291990bd61ba4268808890a702044a583f31012214c309862b12ee388c5284081a2661fec04045d5a172265a20dc0e5083617524f3d22b0fb1106e29280e50c96197420a841b063a03cc52f860b0aaa1ea442987fb219d17564a585d501da286c4f34a1f87864f5a50dc081082a106c3d186090aa927763c790da927f0c143db811a90a7054430890d48cb343740af46538786506a31ac30f070e0f7c1bd462f8c62185c51745d581de297a2c3c21b03e114862788a548a3f08a40e0451d877e4f5a190c51d10020c84317451d82a2181471644f585ce43ba275c6210b15138e10281f720250d861b0903288eb18842c6447387c246d2040c08114f111ae1f59110882f11ac23a848b090241da14cc6270bd1098623384731d35022632c86530c9619745368a3f0de629e2040c089010218dc20b8415127e18ba040c08103ea022423186530c96105c14c847d0b0e119423d851d1d421b3476a874d0eea1dbc7528e7f1d4619b42718e67006609848ce885324bd138e20b847d08f61194750822726910a660448463082e105427584e320ee122414c8e9689d70224237847108c6105427182991d35138e044864b08c6194c366876f082a13342718a2f09ea2942271c01f002a003400d84e309d628ea040c08908c6005400680810112147c23186530c96105c290846508f61b4c750452188c6194c3258417082a3a5c23786d31d35147e04484630ca6192c20b841508fa11c424486d320ed14762318298868f0b841fe4299802a003403e410781ca064a044ca1b0112041c991851c820f041c0449323068d0226083932301120a6452f40898112041c1e785b90a3e248c1ff8ac68a3f17fc462852489cb20ec4618528820f02242cb85ff0a3e139451388db020e16d49918a468a3f02242ff852111b64c8c28f4521a152117420a86e9099a13c4517451f8b2e18c408386170b6a291a28ec0890b72147c518434794be3e1c51f41079df218c2044c089082e105425081071e6e0a6432e87dd0c961e9c1e784150f1e457449183ff196203341a3851d0eea40ea1a3c77520610a6628f84151462027c2c38dc50c5d022620a841709420a64290890d105e1acc25180672646297c1a380e5032604fc0a38841021e169c4928a65216a4dbc3c385d501110d1e20b84150836154c2a787870baa1f4c3ec87b10b4e162c53241078532105420b84a1094605643ee86530c96007c006865d0d9e08c4114810700e614943d4810521ea154c52f410782b21f74325801f001a197479b81070f4e0d1c28f8635146243d44ee4635922a13a452a452580e6279a290c415107242a450f8a27032642d422e86e9099a28c451f85250a423894317c6330c6a435214cc4150532288c46d88392152287c513845d0dd213346d78a308533105420b84a10d66128c20d86130c5e3be49b7858b021e1ec4033829902893be630b86151495289e1e788392152507c6584a238bfe28862d78630943f20e48548ef90325286e5118a270bfe527c46d8a1f0c2e13943188a1b1f0e16ac510549f879e105441c90a919621174a0f86e9099a286a2c3c4bd0976161a292c8392152064c29290b49e6f105420d86011e6e40f42a74a239446286c28fc6030a3d40f63c380e50add288e51183cf158e210449290b50f0e3cdc8ae8a209e6f105420d949e94470f3c2cb8f371436288c563883911b6369431b8a269c5b188c86a4a238b2e3cdc50d903d079e17fc51194b9144e18c471688daa07b52ec51194b9207952ee30d8a1ea97316cc9918a209e6f3cdc28f8603207b289c30b8a1e9e6f17fc20a851f0c06289c79b86308a3f106420a84ca8a3b147428f856e9f0f106420a860709950d8681e85631f0d0d6e1b0835aa96f0f3437a85f10fc952d633e87e923c1378633482051bc152ce019929c91cf1ab447354b1807e1cdc9ba54af88a2162a86fc3cf21be1172a56c49d010552ae3e580309e3700dc78d54a980ae01ea39cc03b0e7137560c88dd48d071a0c85554a38d3e1aac11b433186623ff237fc7510db2099437f4fd987ae0ef418283f50516224a397c3b51fb102ae055872ea8330f9ca0c48b981de064c45c94a2a94f12cc26754a58066069aa51c5991b49528686e8192a7234e44666549f8c021532a4ec19f1f69526e2f185d90a995266303854ca92f04541ed941ca92b18140b250ab8c0216cc85552658352499279bc8db21523cdc22e5295a6da4a5438e549385ae23e2a48cefd11c5523e8d39410a5770f0c16b86f5257623e2a46c3f32801522e35184589eeb1c147ba479f8e2a1e7c3f55489877a0fe2a43c6150b3e18c2982cdd10f2e4c1243ec38b10f94e861f693a0a8db0f04a364e2784a6389a6dec6111b79520e21892730041513e1e09482a55705549554e699cd2513aa42ce9908f63a9a7bbc3411eee0cfa0b0c3cb02c151b61e5946ca90740140b0548187ae368aa3fc06123b1) (q (ReplayFast.packedGroup 6 0x20fc4de92f72676065c00580130336065449683450f0e50443ea87d90b8217c43db86b3231a01cc11b817f00fa25bc2dc8376925b02c41e1941b112e20c444a90a910720f4c4de936f032e002c0098195031a24b416a88d71bfe24f48e2807d127608dc03894670d664004737492d925a027c4d291c5134213b44d449bda5ee27a44de92ca8f4f193432f819b032a1e9c1a25399894608c42504e038be2436a4f4d2f726764dbc9ae937703090dde30081970332004c00e819b032a1884285837726bd02c697b928301610dde701901b0b1a0ddc1dd49bd8c9a197c0cd8195068a1fe43d340b1a6de27a44cf800b0332004c00e801926fa0614095895d022a3dc41f780b113794df699d93778332066c1f883baa5ef4a0c4a5936f07214a0e99d922387d643c2800c34f1371252e941942524464dbc0cb800b0026065403e86cb093e127424b894b203a407c7da9001204219cc34e80510b5a169c97b94b2a5075094005801325054dd62bd85bca6e71da478c53718c2205924dcc3f924561f5a4a5c9b914220b644cf40b18162252a9b7c40326dd274e3c889d292b31e444ac49f393ea1bd44f9536f8332066c99d83ba83ff07fc7354fa99f5207fc7f64f1588f63c529b1c41526af39ec0fc9000a677004c0204dbf87c643c24dcc2d505c226e21d9c3b31b7d4c7e0b38184a44f17e41e99226a1ff0c1493c4fe3a63e37423b5d0ff1fb5164e3b585931fc527ae7ed89eaa44f0f1c913531f924a2274a44530582a243c296cc8930b824b628c1d18307f94bee9e783fca5f30f9c12582bb02a20eec18b8a30a5db1d143fa4e3583b245aa186c30d287e38d296bc50109e230c220bc287082d17862f085e50b1618dc09a406b857601ac15a4a018a0224862788b6e882f0f84878824b04f206d43b390d9218a248442f830b21de1a0420b92d725de193c3ff87fb1002280438e52d7849609e487786811dfa286a490c24b04f243bc3408efd124128069cd81869243460402e8a1a882f092c1f093c7050e0eea130c41728b611e41308e96812f025c50089211f69025e04b8fcd0412398a55ac2bb156a0c2a965c5af00e51bf637e8192a4fb113c0b651c58c0210a443f85b90bc6153a04fc5fd013e513a82bc7db0bee204a7bac3d7059a47146ee4cff84a63dd266cccf319b213c467f4cd999b21fe46814cd9a4fa33641e1817f168a0f5c82b52c79096462a962c2c312354a0633b9114a4fb060c8cbd19719fd497e30a90dca45b1e5429551fd8a26047c2c751c9802e004481851c38f821eec3304da58b4236928c1d1830c6146f630c8ddca36b0f0c9635057932e224c82b8cf282c30f0404e939902c136ce3088db2a32f13c46794a3184960ad48778a3104f1432e1de85ff244d1e2e3c5816ca00b20e4854819321961f8a3f3c3c1200a3ec207ac791291d02062fc80f50101108e01381f900861f9c0ea422f845e108a45dc46f0a0622ec96b5071913e41c4266518985aa4b849a5513f81da4b840ad512f80be116a888c6db0d52198286ec5ed0c61435621684caa1930f0c97c501b8c424b2a498c6a7114202e48d089310cae4322006c00d2035433e0069418a19b0034a415031801a5102805c00d24f93fae00694549f4b00349be4f87801a4dda5a6c00d16993dc600693f68c7b003431e4f37801a4c7a783c00d227d38ce0068e32861700341854efd801a500a298c00d0a613b660068ed89df300349d44ed7801a3b5a752c00d26e501ae006806a9d4700349764dbd801a36f239fc00d0e7d39fe00693629cef00349b84e67801a4d5a716c00d225d389600691c89c4700348de4dd7801a4622330c00d0cc1008600680209b8b453c32784b699f70f5443893a497f30164962420d841a4dd228fc0370a3d29e62a0916894e317dc9824a6d94da29c45f886f317ed29c637d86f5196d29b665c8bf90dee334252fc67514bd2996352821f2885297e3b7871e94b301f401a816494ab185c6dc4a51875a2252525c0392335291e99d91c31959290e28585b30a990576077815c947f0f9467d4a3ba1de227a51bce8908de3a32168c2d105ba309a518c00d0d0201aa517c00923f9289e00692cf1c65288e1e0941a941f0f7c5074a21870e45aa50dc3e105ce43ea507c3871ee12806205840920450c8620584090479097e97d8321040a07dc805414f84be053a4dbc46f09123a5a4bbc5f70a0e03cc9824969840607dc1028e76882b3e947da81fd1cc50c8680081fb2045003620a83210019258e0858164929702941628efe90a70f5ca49481b8c5a2022239c2e708e519761eb83c1219918be1e18e108b530ef4a0d45219096265a268c5f1292d105620a85010a41106e2d08117283910563fb84150be213c452c44158cba10540a8860f245a106c31384f110a5105620a865d02a2134427c8a431036258c916860b146216a46ce8923117e18ba40dc4150c32252c3058a310b52206c6ce494b8786054486a862727ae28da429c41514b225a452583d710a6521a472ca2110a70f0ca48465da91a1052325d19711b514963ff940089a317c42f78a428837054430790d4883316bca4b44158ffe13c4500408981da050a00ac5631e95003600687f7002902066eb92530a55005600a85248037051c418889707f1005600d8015141e29e4006841b0832105400f85eb0bf6) (ReplayFast.packedGroup 6 0x3e3c7cb855b1f21260e4c180ed01e62b2a4c1caa701de329a4c0c67d0dba02c24bec2050349002e005941e92e7002c888496f8016470a4aec00b144d239e00588e6801b002c006495b8016433a4acc00b2199254e0058fea926f002c7c3463d801618f2496c00b1e6d212e0058f0689bf002c26f473f801638ca185c00b06151a6e0058ed68cc3002c751465f801636f232dc00b0e7d19560058e7e882b002c73b42f58016399a0cbc00b1c5906560058dd68163002c33040218016008200cc04d0d35004e01f83388017002c00980b103ea01ec17a81951302065c00c8da70ffa4cea17ac2f50016004c05881f5003201ec20a464d931207f41018f0a8a6304e409e8e5485eb102494440b180320bd49bd80b085eb14c44c182f5149a263a298cdbf05eb24b44ca89532752260c1eb83c313020fec449883f1fb6262a0e4cfad039240640fc8eb08393081c0fd8e7883374b1c8b34199a31a212c84f401d8bf646d200cc01d03361ff4177818d0332065c00e819b07de0064009877505d20bb4177800b032a3dc403d8397282a46620cdc40b033624b4404419b88160074496865b0caa19341f7819b260a3c1449b8a11142a0724298885d1cdd0726205892d260a3c1450a8937122a27e431b81c921ea1e44501856f01ca13fc79989f6833700741f7840b125a1954326865f03360bd40a88ed887a3029c30f92fa85eb3c1449b899f142237e450a401d858224b44ae82f5003a0f444ac840b142213cc4fe4959949a256c4ac89d112fa27d4052896ba13e045447f49599e0a29344ad83c307f6224c44a883f215225cc2e085f712b24d744b58f75138925664ac896f0fc125664ac918d13a525ce8da896f8dd24d5a1e8c96f249100762058973031a0bd4496801d080a0bfc1c483d1030a25ce0a8922292cb1a4c21143d1949a05fc50a89d5201e24da00ec92d003a0604526817f126e2854737937c803b065c009801d03360fac4e542f592ba0f4417a87fd141613e44e089f887a30b04496895d1e0a25bc53a87fd02a243c41e883c307f6224c41f896f138225cc278896509f226fa4b2d1bd12c929d64e8897d014a4bec30c87fd14e92706389935692bb102c84e9283125a4fc44b7909d12ba18642788f751381427617e94930cb61954326865f0ffa4272a49c2fd12de24b43fe8a7514160f344b94a4d82fe3c124aec95d07e60bf449693f112ca13c43fe897293970df41bd87c5025925ce4e58973149a187c7ba54918f22436a9c7c61f014e4e3a8ccc40b06021ff44c7c98f09e2262a87ec3c31b9246641d190fca6270f0c98983faa6af06640ca827ea5ef142c2d9858e882b065c0ca841525ee4d5aa47c60d0fd5520e0da8fa4a8e308ec01b823486e70dcc1b683baa8b71aac158923e8e731a1c39c54558be21e448d388c4a2031e44880826c86730ce4789544f801200140985433879a0b5c70b87e4a5b30f5ca4992d925753d867b081371d1515161f585449e430b0c790457587b215d297bc2c125ed435630790d48e5f0ef49eb415d8bf205721d7c15328650b1e1d7872e81570b1c055544d806a4ad280dc5b3203547f631491fca5db0fbc97651c980124722510c3df1441290e3008a428f3f18343cf54438ce65292a20c67723c13be61d88ef8956f336455b451f8cf6147a717c7091c5d09a61e282689fff0f647ff44df8d5e137a8c9c3b923251fce1d787f29ff705547fd4f2187aa3c822bac2c90ae950fe1db944ca84b0ebca38426d878a09b2706c3bd1c194e3616b938ca66f19d499b428d87b20a32a0fc62722fa33fc8e1541d862e1e12a0cd0e90e364e6c7ee8df0a80713c42808bc8a7ef0f5c6d553e58be24f3e2788bcaa68f092c9a353c7a92218c29d4c2870332066c9d2c3e507754df680789d493032604160937b8332065413c536f8bf64e024c0c2c126de26029bbc61f24f94cee32a864d0d9d4bde0cb8195259710540fb82031ce149861828242925b25bc3fc892d07ca4982496c96f12594a264b7818a93030b040588980a50713c44fe5261a60a061a4c0c98105b60b4c4cf522b86760e4289fc3e7070941161e0913e9b7f054c6df5001814a4bea7f1c5f12369072678289d48007071c0e480029e0b25bc94443778f0e0dda772cf19055226aa71ac3891c6939be0cd81951c570d0481e833e94d317fc8c449f387863c143f149eb8bee1e3c2cd948e93d342a49f249bd8be217561e185d5118926ee8869486935b3f8c1d19278935317c4a0849a587a61f9a4d0d37b07f126762d387b70fa925be0a9937692b70f5c1e9895a929718642d7893d8be218c21bbc0e5215502c64a5936f25064bdc0588377127a4df40c2810112de26744d690c90ff226ea4b7d36f26fa0614080893d01ca4cec0cc896f07a641144498897107e20c493083ef0ff226844b58e2b138926861e993e70b5a050c08a897c92df256c1eb8dab112620fc4f5494f813a056a49ed33b26de4ddc0c5493b8b5643721bbd33b06ee4dbc9bb892d8ff2062a3d3c7d524560ff21bbc9bd01624bdc941936f0caa197c3d38377137627d416a892d031a253c04e8ee30b661f2453487b71dc924b697b935d0f4d0dde05883c325ee4a0c0cd819506ee267416a83fd112a42a41a2878728221f842f889f30ffa01ca1bbd2f70f4e02c41e1941b112e207444a90a91126))) (q (ReplayFast.packedGroup 6 0x1ec449287f5113a20243a2897e906b1f8440987ff14dd204e3f084f3149d104e4ba814b0fb6104c208807313ca231448c88270c3e293a2b2c513023e03dc97e416d8c3205b21d3c3a7081b1f840c643a794ea1ffc4a6416d8296104420987db0be2204c46d893c82131594084810f023205b449a83a712721fec4a885f10c2a104c20786310ba6236449988c91cde283a1d3c16d0fc206f21d0c5f1078620d20b6c40d0aca04240b68117074228149ae89d7074e285c2e9c5f1137623121d3c7dd0ba50e861d085f1074e25062788a56875314043fb8a40874f1fdc42643a18c2a0e7e31888e3113a104c20883a11e3a0e9c1cf83f887430ea41d083f8919f1f840c548cb8f0e43a241ac41308224f1c1d383a91e3905b608b817d09e2259a084c56502da042441a840f082618542b3910911ba18c42f885d2909b14042788a528ba7174c3fd8890906b159430a840f0826159c4678835113a051406783fc82db185420784130ace442446e893d12a21fdc4a684ef1281042620784130c2a159c467884d029604240b683a9119617c40b58991014e1fec52b4991942e22463fb8a1309de27fa2b2c7e112921f84448897502fa28344c88893116e23242b2861b149d15963f08413081e10442b38565021e1ec44d58f1901461ca48f149918fc2383c1fe899105c20b5453789b5144e1fdc53b4a278fc2194c4f8892912ff3df44e649298e8a4b22448c7e10c3a289c467884d1bb6029c527401b877a006a2e9c97f02fa285a206c5d30fc2104c2078411081a252449486151c1a497c3d888d91e3222dc46487290ace043c4d580a309c22502206c40d11221f845268a3512e939be3d893cc9c1b104c20793cd221e497a526c17d149936f64f287e100e529365268a358c2a28d486e4a4d8fc236845064a3591b6230452648918fc2104c207841114ee25fc30a90dd11b222dc46485670aca043c3d889ab1e32028c39484e114ad103644886150bda1844206841321ba236c46089e30a5122463f0840d0ff61fdc5068a6f00e60b844f283fd112214b6079852c8ba71f8420984110296042430e8117144e28d44679109109a05b41d485d30bda28343fd8a7692e305f44b84a4d881a104c5264a7b896602c2465c413081e232a296c7950a5928a690e86cc86ef42a441c819306ee42d23f0c7e114f61f846de87fd145136f627684ff0ffa294a698c62125ed2a9e3d190e894f713fc2798a1c94e3116422d8645000a10ea4fdc43b1485277e3c885fb21b5276e44e834693a31e1ca3941098c3a289c0849480803703cc00d49c7823238324d7ce1721c52636218935e92db08b411584aa8fc31f843fc87fd154e29ea040c7950101258644e882312874c3c1fa47e18fc2165c2dc896113f636844ed894292c316e42db85970fb627ec2098411029217fc53881531cde296c807918913be26bc4e889c68fc334c44b087e102fe36f23f0c9fb0786276c3fe897905c20ff444a90a91b3a38443f0896c92c325844fd89db1cee054c2ff83f32646403c8c489df135e271c44a8899107242a44318193216a117407287870dd21ff49328a61131a37c417089ef8d7601bc105c19d0415271e7be8a23138e43144f74e77a64625b2698cd3113b61ff44bc84f312cd34c60bf8d311b7b1ff453a894c9a6334c44b0932314b534c64fd89610bfe05243ed84130822169c6d087fd14c20b841fe89d19126209c30d8a4492c315bc3fe8dbc8adf10a42b787872936463a48dc2cd1235250e4a1817f12d91f864fd83c313b61f844b048cb93a2232c2b349fb900239dc49c8e7f0ff2285c2ff83cf1d4628143fe8a1309f627ec6988429108215bc4928ed78f0e1f94374939e9d4716b47374e7f900239dc49c840d0826165c2dc8a050bf203bc29488c7108236bc3fc8a169cef276c400817f12bd29c64ed83cf0b2e16e44b68a7124a63ec2538c5ff081a104c5384e6f8bfe103420991410f1e46c2698c3cf0bfe057c07280ef1a61276e3fc89da9ccf059c72ac159030928d630e814b082610442ce90571469276e4ed8801142e0f5c3fe8a7b05c20ff4449883f1fb6295a719c10121551f862148a430f0e1f8437491ee9b7f0f5c93e4d31940a47144fd4a498786265a51ac8cb144d276e6df85c10c3e1874719880102ce06141eb87fd27ce29145298a4905c2276c69890da93b70f0c17083fb236a436c44a86f30f0e42a451a90ab118a04044ed4e33900227fa716c2e1003936fe3fe88011b7e284c27989fe9b7f188c31b83c307ae36fc05393d727ce49f40878115148a29244f68dd78f8a48426dfc3d70786113e227816e9b7b36f427484f3148136f651684fb14a5368620684130f1e17dc8d88d9c9a631e1c8db4aa789e6295a53ac4f3128129c60778528949b1e3c2fb8526944f104c20781170acd14be314920e8a5b14b42e1852e942b285405480a516dd285663c80a7164d28469c3810a94170bcc0d686c70479138e2718fa894071cfc4ad49fd861605ea4fcc73f057127de69889f589e2348a16ec2dd07f9275630581970aa9274e1b383692261071e1ec81c705960a424e8c4110826204a2b7c6070ade039497a49cb8b56374453889230b9622fc49d49c585ca36824e0c7fb031926fea279204933f157c2ad8f8e932b01cc654498f80763f5a4c5c24b057d0076379801c9313) (q (ReplayFast.packedGroup 6 0x283650283c305c20fec44a90a91c222b5c6358b6122ba3dd46b185c129224d746594a0587ae0f5459149ef940a17fc1f982e1141a24547be933507aa225444c8cb321b646d441c88630f0e1ba40c980e524ca2ef44f78df0943b28740bf8af0943b28741e182e107f622548548e11144b05fc56b4a1d87aa05fc5504a059ada0e9c6424527940a149a50bd3231aed284e1ec830523b92836642891518d5281640080f493ff16e42b749c38e26480a293c5270ffa03d23e9c4a10d5a42ea293cd2d09e6347220cc41d0a4d03d620c89c301ea27fc6958d97101201cc6648a0d18760b549468d6b07fa225c40e89ad1b1618ac97687b108c21e443d387d30b2e255c3598429094127fe07a8d97138634ac20c8809190635fc05483c307aa01cc66482cd07ea22544d68d8b13fe30ec946824113e235ac29487290dd23c643d887910f4e4d544ab49ff80e633244d68d8b09d213b46b58d4f13db1c4c9aa4529a1521f6c9c091a50b9209a207ac9ff13da1064502895f09e214a41e185f10c564bb43d885af09ae03d46bb935d197916ae17493468a5313f427c84f10a520b5463a8d5b1a7e0f547be8fe3112a1ba48548d9d26aa35da294c4fd09f213c42f88c2d18ea356c69f8f7d0e264e6c44a889b26aa133407288c1117e35dc20e85ab1276172c2944a0d84960ba41f681530c564bb43a293f5077643ec3c0836f0f9128164e18a04940f0f6485b4a0589e234724ffc4f11b0527c616683d5048237b46d549ed938606324f2c69b1e31270e4e18d97083205f45778073201e33224f0cf011bb126d64da8ae093af0b4ca4e49cda01e332a4e1c7ff12bd26ee21485bd28f126d66c08df9185926462d7945492bf13c44af498d918a32f24bfc5af26a1106620c818a92eb0f4c5a049719dae1f8a20cc4190ffe259e6ca84f31afd10660c387ff12ea259c4b8840b12fe18642f884190a0217c45ea85af19fa01bc31888db11ba42a441888c5028a37ec665810f01ca0e1c1878a0f26ba1a124bfc5f10832102428086190be216bc67e863103b211ac46d80a3215209bc462810f2876332a4bcc1d9071611ac05190f692eb1ffc4b389711296236441f91bd0a0232124b8c50116f9259e2808d98842716bc109495f8a023602325c5f10c96252a4a8ca0f28fe28824a6c6611ead2526079922c928306a41878e2a92733ecc1c3869b036e4e9a098c0dd026124d62d793c691ef4574886893a88e703741738473058e04c6030813091e7092ca0c82e525c9233e07c8162909b059c0c344618d5a1182206c4b3096a0e864b7844e821304241d0815908190e861d087ff109911868918461116b017c4d547e187d61ef43fa43a98a22498a1d0c7e107420ea2208cf190a1618ac4d584110b1d22463e292ec874f0f5493b43a18fc20e843c88dbc8743042447b87e1021217fc6ec8dbc82131f8408483a711e60e9c3f08109126a0e9c3f0862712920544305850b0bd204242cb889112ea0e843e29131149e043c30f88b5141a0f5c93e83bd26ba279245ac7e1074e04242cb850b07421f1452786271292054430585e9226204a445a87ff032e29bc25a84e714790e863f083a7112225d40a581090b622894313894902a2182c28585e90b2e27c41ed811507421fec1f28a770fb622d4072810113ca0c143c883c9064e21dc440888b216e08fc3d883bb2262162c2299136916b0e9c3f081090b62233c51243a1874e1f84448894926ba1f841d38975141a27c408a83db13ca0ef41d04891874e1f8408485b1144a189c4a481510c16142c2f488910c7e12d445a48918212165c1d387e11292189c2d88a2502a2182c28585e90a5e26ac229808d149e065c8b08890926b169c53148f38b5a2972467c7e1074e142c084859702c622d645a8a4e8ed70f5c3b548b58fc222462748a3c903f207c27048358abe41e2409c6290caa05ea3dcc6770cea51ca320d49b099518fe30581250caa065c4c6463b935614bc02f808d061602d2207c6f528650e9e2d78108873f1e444f9416d8c16142c2074109874e04243f0816d073e0ea653b87e10fee204c53743a1a6ee293a1cfc109074e05b41cf85ed12820e843fb850114c10e861d3839f0bde04240b6894107520e8428583a7073e17ac084816d12821fec0a88db30f3e189c2f484b5096625bc467844f8c4e142c1f886551e3205ec9c984118b2a16d47fa439f82120e9c0b689410ff60e7c448440f8b6a15421cfc39f0c2e1fdc2808a52874304241d3816d14d61fdc2808a6682db1f841d08a63081e281c0b68970881f1f845318da114b610449ae89e08743103c0b6840f0742113c4af85010ffe25e2227c17d09e227fa209c3f10f8a37ba1d0c40f1b420e8430b8413112a42a44d4878709f213f45168a45236e2872209c3c307e6189c3ee941b1efa104c3e289ec88271f8440492ed138510462f886410c7e18ec3c880f5118a27cc3dc8501123e249445a881d113a23cc3ec8e0f09fa1afa207c7dd0fc2189c41a8a0d0786104c2e08a4f089e25d403989e50f22103ca0d8f7d07fa27c44e682e10f8a4bb4537440f8fc2103c2088893112e22dc40e87d50f623c6440487290e8a138405489cc889f1f8441a8413149e170450683c3089d24ce9768808889f0f5c053844e88271f8420988350c4e0fc43f08a0d0fba01cc4f280f5118a) (ReplayFast.packedGroup 6 0x206c38183f10fda1b9a635c4f109f235846ac90c919c51b9e3e087bb0f620544635896f2016093c3734c6b836e501c1408395058231ac3c387a6866330ec1984d478eda09f2677ccef1a8e1c9c31688090e063d5c6b1939b149d358e25789ab224217641c880351de23ce405e8e929a8f47a4650878f193534fe28084f91a2d33be6778a4e8e071c0c386896f1a571d9478c4cef8aca0fc431381510c5a183c9cd8333154226ac5b588090e2631d48e38cee9a3b4a842ca4cef8c4e13c427e8d07099e13342f1842b19cb25bc2ca4cc9912a172c4608a08997b4d7c8ef816c98eb0ed46f94c6b836e4e9c9ed4c3d861e0e12505ca0b016130ee38c870901612a1e5438020985b05442df8533096a065a611cfd70a6e129a5f4c24b05ca09e25dec2f327fd2dae9cd80f7066605445b54b738e3643a48a2827e96d7017c5b58e2523e12dae199939b0c1e054402f863d1c4a12d4a2c827f0e321c240588451161f132c58784ce96af1e3c2954b418a022cc627884f91abd2c8e1ea93e692c7175c289896293fb0fb44fe4a5382ca042c01d803514a612bc18649cb81e6272a589c151023e04940ba837114892bc629b8f130a9912be51e9319095d2bbe9b48e2e95c310cca4c4aa1824a05cc32a8a879c4a4baa53bd0e92736183c31481510a164e8c2a185e9096a12cc32a8197032a115c2974a7589fa13c427c8d348bb3049408f8e25023e195408581650bb20242537c24b05ca4cba535d2131fea43ea339c6730845296e31480ad14b60c2a533c03526e1298e4f7947294c328f4257c4af0215297618a837a94b7144c8594a578b5623ca529c24b05d209e2527c4f109f2343a526c4530945291671283ba9483017c0104a3d802200140854a358b5e370a519c1e7227d28b697090c0944f10a42dc84a2943b1e543ec495f92be1fe40014a1782620ad24b3c2cd2001257e00187f712be259a4a4c5ad1291233e28788ce941b26ac197884a94131e540798de28eff1dfc06f85168e2f0fbc125815107762f346cf876723e21c5c39f8ab4940b3b7c19449ff80de05124f7c7170e0e02c24e6d3eb0fa926d60a9838903520c3c7d988a51bee502412680f7004126363ca80f3048525ae1f3931a8f030dbc3c08ebe8a43192496a44b1a13609f2084c61902110ece25888648333205443241098c2e2daa001c00301ea1ff46cc84f31b0502661eb896a8007000c29380f50132042416a83fd1126225441f8839033237fc54383d70a41066608482d507fa224c41f87fd03322df41eb83b28333042416a83fd112620fc44a90a903324d744c6826d27b22cc24c6c26d1979066637a93810bee35dc0cc80a716e525d62dc939e83330f0c37a938122ba17048528b7282131ff41e18b13187a0f5c17083fb112620fc7ed8c2c813303d400185270ffa02640bf89b520e6225441c8dff13dd02663fe8c2d09e630f2001c0f50a4e042400183f3013206640c24521950e3f6c570419987de188c12581510776066418b89750e7e14824bac71904fe1a1c26645219c5e256a0ccc15104960fbc1dd830302b21ff41e1897507f2224c0cc82c105c22df48798ab6833311dc374897507860fe4449883f0ffa06641d9447787de092c13e82e508ed06664ba91b50b8213cc5b5819919dd11de9cd8151066209fc32491f100760702198c15127360eec198827e81331ff4125815302fe026423b83d3131a092c0a98fb30ffa05fc04c83fd112a42a450685ff0a41263667e84f319dd02661e180988a43263427989cc88ef05fc3fe84770bfe283223bc3c307f6225441c817f0ffa180c8da90db0dd21e1c50690c10326039431b84cf28f2285a001c527000603d43fe83c308ee0b846c08b7d07ae148223bc3c308ee0f5c5be8a0516c111de1e183fb1126225441f90a90766384423b497587ae25d223bcd5b1fb62d821d9cd811fb62df2001c0f50ffa000a1a9c7df1129000e07a81090a4e05fc0a9824b0786000c04cc2c105c20b6c57889cd17aa3ecc0d483b319f9000e0a9824b141217fc99a800307a60ff444a883927da32cc7d98ce4800717fc99a814902a6092c12c83c30fb60fec92b91b513fe224c44a8a331ada32cc375888110723ecc1d78efd08ee064c3ef8ce506063c64049809901ce0b9444587b1177a000c1a94a0987862b5c5788a059c2e38424ffc5ff24ae46d465986e927a1042607a87fd0212149c1e180f513fe28146428c7521862c8a502c9ff07e639541668a0514124e6c0728a1d144e066c2798b7c944f3df444a90a907862dac9f38f751aee17042dc8970943b3df444b8831059a28740cd942b16ad2876a158d3e93ff27fc64284f318e927fe0bf8a0d1efa225441c90c1143a27fc50bca1709e6363250ec17f141a3df444a8839032603942ff90c1059a0f5486d8787236a1ba430184cf143a289631b9478943b363427f8d46941b2b844f7c4f315e1042607a87fd13dd000e084800283a304240e848178212205a405c1091015219608488648c870424321480d8212203240ac1091029203e084880e8a4314847ed4a09950e066c57049ef8a4e03d44f78a0d143a31ac61186f5141237e45128b6094130f0c0528a08944b289450ec2e10bf61bcc94691b507aa2fa2506cd6d251a30f24f7c9ef143a28145068af11ada32142fd82cd29224f9c665935d1b19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c6de423d8c4e1fb415885950b1e29ac24a8493125e08f4a014a3187c20b9c125918102f60494518885e93270ac41c0494d862e079c4a645e18f2a2de2190c0a9160506ae0d589930662146c205840906421ffc28084f10bc231e2190c993016e0cc40be8321035613c427c940315262ee44028bcb264636645e24d6b88a21a842c8499386621ffc4c94ce5a47e35aa4c9c9930662102420584f10a0231e41658bb39e4a030477049938356500a48bc71b21d23f7414049098c4e464236bc4a9094619e48d545e18596518a190c3310ffe195217dcbdb152e264c5e041e3906237ea0d5c1ab016e18b409a81ab03c6014c19884031e660bc40b9832105f6397c03c93191c4a3e5c8b786610f8e3602190c1ab06623ccc17885e105f706ac0b986290c5a04d40f180530662100c79982f11cbe01e498c8e251f2e09e486c8ea303de4ef42c790730b29078e0d583311e6618b40f187ff016e04d4285840305e218a40be817305f616d42c68edf00be4c648938f971c4a09e486c81ef020a52d49de8553091e0c8217dc1730c520bc417d86898f8a1042190c17308060bc4190823b035a07847d6836f08210bee7f582fb26c1078e0d583311e6618b484e87ff016e078c17885e1824e18a48c887c50d120e041da945b04f9078e05b82f10bc2244409a84030dae41cc314840305e2505c0f182330d861b240d48dbd1f0d1b5e3149417047608cc36186c9035239fc6de858e8bc316fc7f589110b220bee5d9823b0d42360a0d5c3310c5a2424852909d035616d403b8079150e005c4678f0683570cc43ff909d214a242419884031e6618b40d591212186061c9d187c50bc106ae84e90a512123ccc198862d0c0e142c17881350c4e17a457784b5185a3c4c78389170356362c99784350aaa1c6c38c88a50dae1ea432882fa985b181c31390cd0a164e6c48b8541185a133402c871919c9433628590b3215a01f2861d121122e46b40c350b3807200d42a74d6b9ad61d2a856c05500b2483a852c33105e20c3281ec5af1c913eb61da824f06fe1efc0584de98a223eb24b1c1f30b1924261988f330c5a40f44b1909c8bc30e041bf831503be2a1a0f1c62708060bc4190823b1bd206b44848dbd03c617847c34feba23e3faa4b1c2f10b7e0c3403b8079092a2a1c00b90a51e0e37dc4b150a585e241cc201830d093601dc03c84cd150e4cdc00b85131ee23c1c3138dbd273644d42ca5073892641ca84ec33120f31ffc5a04d8187020dfc1088d80a0e71254a3549638c4e1f142ca8a0f12c540f619887ff1682195419884031e660bc4186807700f22a1c7b885af0a02285479a50018c4e16327f5cd830d4608ea7d6c7bf2839360e11d8d8304653ea611d82330cf63b527cbce2504f93e1e73f859489c7138c7dd900303f640d278ec0a51e393dc600b80092632204a7a3c3bb1d464ef42c74f398a0235d279bcc3b21a12ad602e8053047508f6469824b047608f415881dd03562ad471792ab0161216632288589e6710241984a3184962fa451892eb03564aac0104f1d814e31ea789c18708064e520aac15522a53c1e0c3840310253c1685682809e0306a49d390d89dbf061c0b993929cbf014c7a341ff80de369c4b481ff1cbd3b5e13e868104f13afe8b78c3a9d474b9c1dd40918122008273fc51125ce402a73bc3c9078e2b12737c30501da0c9a72ac4f109fa341a715c4f11c2b14046904d8d9c2a36345a54e15814e02a458d4e11894200e42544e0d8bae38526fbc12902422a1a6f9c6ad0d4212a26dec7ed1b792b863d28ae09bdf142c2c58063242137b617082cd05b62e626f1cc3b2461314e1e983d518a5370e30689529b7b38bc4b74da18e7e002a6cfc7c5070136668db903d0341224631388909b1b029462c4d8b886a13326c1c67b0d9912be2bb84ae9b030ed49ee4d7f832a1faa6bbd3bd1a8d2dee0aa8b7a86630cc4a004d6b849e09f26a3c24b248d347638d84cc99df1b2c17987ed0eed2dae3b68f1896631eb43a54a778c8a1924323831b232923ce2808bce8e0f02940538c728cab140427e91b2895f3c647fa89aa866318b40c58331095e29dc58944af8c5a062c2d783310caa1fdc2578b408bb31c1c2bdcfcf28e512be3fb939b11e643a425787ad1f9e26ac890874b0bb20e4478c8a670af64efa32ac62d03160cc432a8b138a021fdc5984aa18fee34fa381c0e5254e26aa370c6e1265119562b283f10c22189c9cd871b21d20ccc5508b730f4226ac1278b6b12de3472198c62d0316189c19883f126ba0544285860b0bd24e8c31688090caa1c0c046844f096e1f1432391c723c24c9c0b6920c8e071c0c1f889ab10262c4c1268d471e311956381833126ba0544313850b0c1617a49d1939b096a03e432a863b14f21332198c5af066131ae17082cd164d294e094812100410cc6316833103151b9e63d80a716510cc637383f10c4e206c381833123221f14093876d14a651ec3444a53872e0a0413e820f25d10cc667786e710360e441988c6b1e321db431392ed0c1e4e6c52984af023e26aa198cc6b0f821eec1f8939b0b560cc4257824d1356204c2bd8035277d1b9e37383f10c4e46443e29121136a049c6b1c77118791b9e40d87030aca0fc431386e71e321cf43a0876d04fa0a0412681b7036a02c432a8e25102614449a246e799de) (ReplayFast.packedGroup 6 0x18d2507ca0f197228846384a0f8c2a174c47283d5188d26f664b85d31a3125e620d817d036d106e3b187fb0ffe13e452d87ff09f206dc20d913d12f2236441f8da3073218549ae85011aea23dc6b34979a90e17c479c479387d61fd43c9838488371d8c3fd81b709f206cc4de841b12f22b540d984f9036e26f44bc841b290e236441f85011a2d25e67808d6c8837000c20d85f10c69106ea4388dd1062236c85488d9107e168430a82d1022e106c4c28ddb0732028c5078c7113fe25e2507c7e50ba629b411e8c46937b13e40d987ff137a283c56ac5f127fa4fec3978cb8941f521c46c883f15aa0b442e99481192d26f66b78d1316c226f465942d1a3622cb20dbc4f90366283c7d38dd90fee3b743fb8df5061e054c1f585f312be18546d288db11c620e444e8f050782428c86080e5153224d41ea82d105ba0b5c0db8b8918420e248a341b7861e0ebc0db42d19bea0c3c0a98c6f1ace0ebc8a382d107122f02782c7fb1541376650784f9036637643fb8edd8a022b6a6ecc5f31ad2521c46d88391bb21fdc8df4d69996636e430b8d5a888b11142238198941f283ca004d1796ca520468b4ad596ce520468c4a998b5e460a507d42d07d613e40d98003290e236c46090a91f4e054c8e1830f1bea47746b48add296e2a648888edd238e09343c380e521a62b5408187a510961a6c5074d698e9a0c3c1c388c1107236c461481b522223b743c380e521a635a43d2840b1e094776187838723ba1ffc56d51dd9b621ffc6ba51c3a85a06cc27c8003290e236c41c91991bb21ffc8dfc501196d3c062778d5a94eb0e341788a751e01451e45187a30dbe0d040f79146a287102c8a1410d87b61edc08651bd8a3e0a028d9c5d319d546c62e98b6698534d2c614519995ba174c5545195877a0fd28c8c63d02c946063c383c68cc30ba41f48153049619828b0c8312179454e42589fc9733383c2808b99136a313a8a2c501156d10fe1c4843e928b251431e513f8b42185431888e3113a0b341fe513d8366000a0dbc3f102a60c3c0da91c7068a06dc3d18b9494430f54a44485590aa1d2c3558a20a23b001c0028ea2940f04643db8a069dbb06d41c38edca22306d41c3911ca21f476c63d4d6381ca03fc07c8143021e27f20f0d44b046506de18783eb071207820dac1a91bea09341f5830f02a6471c0db81b50d36212c78c8d631355078690c82f50f8607848b5493987d60c3c0a883bb049a471c1c39409127240c4507806122d544361289072a1ef22046f550bf861e0e240d4833f217e48624e2ca6f06162712878c1a917d14376187838914e6212c6d646619eae45bc38686610cb6511a868c1550215430e3d88930a17b04644ff4bfd83ce286a5a0c1b312bd29d63c3899c930b0f7420d41b3962606ca47cc4f119c506ce5a085af09f206ac86181b3217a18a485288f925da1ec45fe82d50f4e29d427887871ac2338c86494551ab2261465741b3a17a429483c88f9224206cc86850d98a02309a868c8f920f218b4867c8911011430e83c8a4ea17b18b483c818aa14b41e4a004bfd983e30a45fe86171dcb0f4c4724a5b8a022d924bcc3e112f22f0a4bfcadb12fe309a31ac4f11ac106ce0b9861107da054c3e2890913263b943a382af0562296c7d9916f14ce0e5c39f87b9036608da155c977055618d27f5c3c5060a03cc89e46e18dc23fac25b497985d625e284ec1d9047141ce1f391be899349c42644feb84a60ada7eec19702c93eb65bd80209f2f04543c548f991f22d027c3c7a50aa523e63ff88f89baf189c6eb4f338a164afc2c54bed97da12da0dcc7a5020606e2601c6f30dee300a4b1c9630b1539be205823a97db1b941dd4985820205b2048ce250121025e20480968c9b19344c24bdf97da2f7a257c579095d0f1e1e38e6e8b33166492f452d8b5a14b2293c7dd0a4d25f6334897c92ef0f7c8df459d8b3a25da37fc4c10dfd0db61b693969cef0ef473b4e358356257a4e2c24b138924c61f38e34882f0b9c20b446988d224c278ac6671e2926861e089a0812f102c04b46ff8cde1bfa795c7110fd53c7e1ea83d7164d23962f888e491f31d8c27c8b13149e13c46338d6107aa4f9c47c8d589e2717cc1e093c68bdf17bc2f68d669e0f42f40b24edfa9461d2a47cc68911f13b4e1df92c491f306ac2788a4f168213e46298c1f05aa23e444a883921524d4c56987f71ac24f9c99c8d5926ba32ba5efced318ba0b645ef4ed3859e0b146074bed85c20b3416a8bec9d4718f49b84e7f94ce08da6dac1c300764dc2543d21d150d366611a8ed30475010612580409327189c8c887c51325360e75182989b0316d49084689824e1a22581d0a9160530b6351858a96f300dc01a88a517992c0e90f947c948b4ef45224a878f721b3251fc24b06b528c676080c91c8d25368ef935e8e1335ac36745959e1a3cac0fd8f1e86630f7c8b7404183ca253402083ba83b7092c997824b11a6076c39f92ab150d08f617392f883570cc40d5862d0c4e427411e91910e920f84173824b026a45bc61d827c847b427419881ab07c20b9c125862d081204d420b8d471d4608f40c384770c1e4e6c3848299133605549938a1104f212d451f91b7032e36d461681db1f5108f6198862d026a06ac12583e105ce102420b8ea3213a1ffc31393f5146205cc11e8a3f2482)) (q (ReplayFast.packedGroup 6 0x16ec01586111e561e843cd8e950e2244740a9939b280e03dc48b8c7516e61dd41d88e251386379480584550952146ca284419805652349ae8aa1083217b428085cd89e235ea20ccaa1113652349ae862b07e2184416683d502a616bc54c83fd0a02172c2e685cf0c2a185c96b8893112a225c6bd895f077e090444588c110620c0c1dd92930e06095c32787052142106432f4aa18fee226a20cc7870831226ea46889b1c6a185416683d51541226e16683d50c5a226c07a861515432a842f883c30b3e4612550c159059a185454c84f10bda2a82558c4f119e9226e16683d502a606cc3078ab10fb617c41e18f7d1fc6224c44d86e9117e13c49ae85af127a173c4ee8c2b07e20904445830326fd2ac60d9935d07e2183c16683d502a616bc27883fd186635f44498897077e09042f68831278e17342e7888b06060eec949870304ae1b7c267470381161c0c0b24aa981ca4e6a550cd7d26ba2b9a548c5970fb129ee3e187bd082a28d212ec305078a225412e8879064929d677c82b684bb1f6c4498895111642a412e4a5184023c2a527c3d70bfe4aea51ac4cd22da10cc53d45298a52225250ec9d92909283e1528b0493b311e424284871d3526f68338e8f040240324d1c03d0875261e031812c8a633d6c2988f490276393a3d5d44f0f5525fe2d38a348333066416e41b7836e453a4bcc5ad1439254e285829883bb1fb4a3a873e80171e8c00589ab1e324e2c15c8fa511d607741a1481b8c1a24c41c4881710361faa12dc3d3077e0fd444a814904b50ee64ad869b0771096e076830504b5206e1f787a110351fa631587050e2a205c4ad873f0fd23b6a47ccfe90fc109a626684cf086a12d4010400b80161c1438a8da112de1e6c1d4400b8c1a1fac7138dc30f421d24005425b90f220e40af815b06460c9c2e3826504b609a2412c71512a5206e3cd881b0e7e45ac67f81e705e90ee676d873e876f1e7c30687470e921fb439f81950a1a472c3f8948f0aaa0edc4d341dd8f3e0fbc3068cff267a0ae41da83b903ba3b640ca850d2396523c2aa87ef134d206e3f68cff0d35205e38287150d351cae1dd82ad07091c2644985cd27f11b4693383848d77184498b8db48cd71c2436a4635847e409c96640818a0e166c0404575814a0b3c77f456b8a0e2d5a27cc5b3241d0fde2ba889305930f5416483f689a30f3c802426f84de116220dce0b07aa0c145288ed285f71a6c3fa42f7872e41cc1ca426fa25e06de35492130571066635d89e6821b12ac35184a281fb407425e8ee081d705446a340e7a746065c05ed255004100ae05e802b214a056483c80fd09f206cc316895f0fee45140c58d3f01ce2d84160850105b60b345e0871718dd039e3db81190b42185484f8a991126170c412402b89f218d431681b301ea13e407e80bd0056039c47c85f1290e2374471889d0ca620744ce878f26ba3442073d401005703ac0be862d036603d42d080bd01fa13e4a16948711b6237441c8831103a23e40158add217a30a453a8bc2805718b40d980f509f203f405e88f9023250b4a4388dd103a20c446c88810b4200ac85e87b727a62a441ab81450d660e340e2806704760bdc76e402b89f203f405e862d036603d447c87ff285a521c46d90a9216a1e1c22e866b0dd220e40c980e701ca32c4015811911ba207441888d91102168430a8145021a49944bf87b70f124f4c9a8809300d21bac1ab869313460662086c5a1285a521c46e88310232051446d90a9216a117433588390326039c658802b103a236444090bd012601a417d8987102e1bac3db878927a6190c349835681d702f431681b301ea03f427c810d08361684075841b0b42521c13788d911ba0e344408831103a1edc1ab93d3028a071435980671cdd043620d85a1036d03ae2e1810d27f902f607581b3017a257c0ac80fd09f21fec3fb9145237e0c144bc8d3e81d713e407581b312be03f430a89bd09a232347728cb889a346cc168c30512f103ae05e817d0366257c07e84f901d509be2d09497290e2c048b088dc836f33ac59d85f104de029c67140eb8b4206dc168893f236502f607e84f9036613443fd84f901fa06cc31680f5285a521c46e881d1062236c854883911b22324440886d0b4218548cc8db9191a276465c811913fe1edc978899d08ba32c4a33814506ae15ac9e980e701d619ac3c48093019202f4034869d101e20546ea88ef10ca0f6439586d08e4304642d4936b21c1134639086150b4213446468aa9192e0f4c78944d18c2a1344182881b12f30f4c2d490f71125206e6dc8aba8e4335a456b45ef821a170ca4b44d19b722ac220dc119022e2cea0dbcc8d165a134465c40fd883618ac0db815107d606cc4bc8a0f26ba0c3c6fa895f10361fdc2f788e3113a2a845278e45075e48e412894730e421a041a280fd01ee454a527c31d07fa2f7c1668b989037293c4bc881a949f293c0db841b141e4d749ef81b312be521c471889d11b642a430a8df509f22fc4589866104a2437454c8e0f05aa2e225f8ca4f036e283c9ae93df036644fc4af4b1398d231c2527c979149d17bea4385010bdd283e5898a0e96c30b5486c4ad582a2351c18a89c494b717c49c04a0f92f2106c27c81b30c5a257c40489bd141e26f433086350c2a17c42e98a9905aa2fc2507c5a10c2a283c44d88bf127a) (q (ReplayFast.packedGroup 6 0x6ac46d45eb876a0c4c39f82b689931fec264438782e60a3614689aa862341f42b18f9a851b0c441c6831d01560bac20b80fb0ab20fb40a985eb0aca0e1c91c828d0ff61c7c8b685e30bde3c6415c88eb0d5e455c1a145ef8fda519439f45eb85d621f40ec87ed05710e1e07d85590b5e18b42dd831d01560c4408782eb02fa18543fd8aed0c62237441893431c910c4620489ab063a02ac0a983111f66151420594311e310c4620580fb0ab20c740558417070e0c44a24830c8b435174a3741ab835613be54b84ef152506ae41c81aa870f10244d580fb063a02ac20584170ab216bc31685bb07da05f42d0830f1aa60e1a2d0d44f143215961da8a1683574d4c6d88b8e81f703ec3ff81aa85e3517c83884e2823f102449780970aae227c25240fb9682257c0d5831d01560bc408f80ad015e132407d8654895f18a425791f50d5a4a4226fc50b02a6181c14c84b31541047e18e80ab0c5a137c08f86070a160fb49ca8153053212d44098103042610d488d93750f4a1e7439f8f1889bf06ac17884c982fa223a07dc5b50342084c07d43b1881624ba0b7c2b127e64bba08fc50b07da4e5408f81250c52054c2da816f236e084c57092390f3a02c426f94ae870f13247244335a426366207dc0fb00410bc63fd81aa8367018c2e741ab863a02ac316895f036606ac0c642138a161af20d5c3ed0aca0ccc185832f102502ae05583b101ea07842d08213130a17c42f982f1070e06ac96d83350f461ffc9ae8af709de2b9a19ac7fb0bd6059457642f184261ffc4c285f10ff617bc2808d028427084c9ae8fa684271ffc01585a10c2a084c3ee85f1290e236c46e88c1215220c440e83350c320c3c1c38db10dc60bc45458a85217e1e3c9998a7c85e30c3c1f285a10ab205449cd8939238e03944a8878727d21de486988e305e237ec47946e3962229fc554856a8c3317c4a4388d91192156431685bb0056168409786190dc62cfc08c84091f211b8e2d086150a0e22e41a68a808c3317c4a4388db11ba20c4460939b01ca18649788b3e8c3317c42d0856a866b52dc1e68adc84271fec4bb41ab81ca0f7430a81170f1502ae4af8b01076203d40f087ff015505be0d08335236d02ae0d9862d030e1b8c3fd80ab0be20f742808a15042502ae0d583dd0c3202940b7883f11b224ec6c98d7d015630e2580c3b103c21ffc7d381ab1602140458b4b018ff606cc3718977160214045b74b01879a185c2778add91ee2dda4bbcb8309de2dc24b1d11f12c51c0e2f885ed1af903d607a84f1189103d60f083b10ffe3e9c3fd935d01e917be08b85af0bdd1b8e08081a10ca903d62d789770c3218b458094970c622b7446c883f0dc603d46d18399160a23dc3814b058c5a443c07a46e382a21b8c4844b018be217b46404add8a02315a4bbc501164d0ec63b181e18762078449e43b18ffe07841d884f118b122ae32888aa8f071e0c18d41e183c225dc48b49bb90c2190a4bbc52503c20ec40be885589e2326211ac23528e24f122e7c4611ea23c620e3c7b7038d15562f18554869b04643db8568851b06c4a1741e1851a1fec3ff84090816173c0be862b07e2054c01581e1061e23e437191c71e321f0c47141e1835618ac1f88153282e0d340d481e1046608d44d5946116f2487498c91cd1c4a47c461d434da82e38d40d5862b07e20d3478c928528de21521a6d4171c6a18ac1f8834d10ab0f649f2948711b6215458193ce90ab13c454945558c0e26ec2aa45cf8056173c3ff87fb02fa223c56e862b02a615c4259896f0f4a46dc32a45cf8ff605f40a98f190ffe102420585cf0dc7215437189768b9f173c56ec95f0c2a168496b93510831173ea0b83f11ee2173c56e888f8a02223a56ecf190c560fc40a98571082212d4259812500421d2c0d7921d04692b5e2788d88911f13c420c8d7b264636222e7cf190c560fc41a6940307b324bc12f946109a50d3690e926e851b0ec42788e150fee18b40c6834d09e20a321a6c62d031a1fdc07a84131c6a4d742788d231812335468d8241058a0f341a643a189660e821a6c3d90fb623dc26b915d0b9e1ec448c8925111e3c64436834d1bf90a362d086151a4600ac2f8939b26ba18c40728ad71a35071e440886d05963ffc14681c695af4a8c2b54aa1886a10cc1d049dd9af64aec615441387e2448448484130f8a049c61e83890ee1093612692ea91c7378c05843b1876227741d888e318a217c45508bdd1c6a521c46e88310786185447b8c4b0c5a00ac2808c4f037a4e6c4f680e528563112550c3b111c6314447183b105aa17c454c86171891238e1d888e313bb1fdc49ec50109e231e2471c3b115ae38d430a859f291a2a841e188f7127a236c47190a9113a296c70786e913ba4d74a038b9495af52345508ad709e22f9256bc2d509e20ff444a90a91b3a4d746394aa189e231ea4eed35d0e07140463f43b187621c0c3fb89178a02226e2788cc0881b18a40a98db30ae21e7c206470387620b3438188e3113a459c382470387620b341ea87050be2521c381895e8e0b13c46614703836613c46618e0313ba197e27e8787197646dc65244198a0213c457243b18832226c1f9948d076200ac88e81530e3643a49cd935d28321e6c3d083f101ee31d419d833d136a18ac8058b73282e48747428e24876352340d5862d1d2a) (ReplayFast.packedGroup 6 0x168620c94008b270f942df874917f9106628084190ffe002c44d44198ff6164c0be84188b330c548a944198ffe166420c85010b41164e3fd85928baf28bc95a45d1a59207644ae45bf849613d41438ebe8b4329546c44599a01e10622c9c7ff0b26140499c8923117e252c49045938ffe140456b457b8dce02a40528b7083c7078c41d412d80aa04b22b5c0a91c25154617490fa88bf40cc22f90028a4b185449d85ed0f2a4a8c9b345158f620c0c3c944ef8dbe15ea264cb27165218bc58f44738fda163a1eccc9f1446324a1e2d48921724ce2164c71104f9047e1de82c8804f009c08f434d8b4e0d32134c60704d10e1e2fb856a86db1e4487e4325877a0c9219bc5af066d03d607a8c4c81c303843c141db8562076a1a2c60b19790d0e0b9847286830c1477d8e04867b19f43d442f1878a067c19242af80162152155c3eb0709089e30385510aa6143c21a89fc83d31ab494b41dd85aa2fba0e6c5e70399073e1878dac835f4f6467a405b80b638da07dc157221902ae31589328017002c316818b01f60c7420b80aa826b079c61e41098c2e04244488b3c81f704d43ff80fa826b18b4005818a81f703ec01541098c2a042208fc04303f242c40e740fb81f618b4005935d030d03ee005862d24920c74055862d026a002c0c584090ff6061c19980fb035e16bc08f41af87de0c3c2358fb303b224c421f8251001a1a120bbc5bb1c91047e316800b030e062c3fd800b140213c42808703292e336207dc62d0016061c199818b081204d418e80ab023e16bc07d411f861e3ecc43582510a8a251207dc11f0c5a002c0c3833303161024a0180fb276e517c787817681f7002c316818b0812047c0ee895f280604bc0c38333063a02ac1f780fb0556155ca5481e928be3c3c3679021250a06bc11342ab801618b40c58409023e500c18e80ab07de0ae415a87f1076a168417841dd8c5a002c0c383330316102418e80ab07de189ca0181dd276e517c90e8f0f25de39a20eec2af06660cbc15581dc855f020c36a945e8557189c1f78557055652a407d859128be07a43f694250b41077631383ef05720ad43f683b510d6168431e945f08a650d42c8411f863a02ac1f7862d0016061c0c584090b7e16ec31382af0666500c08f93b7125e077404b42af867a51ba08fc62d0016062c0c385bb280616fc19982af2952047c0c4833d89320bd633a84cc855f18b4005831d0156189c0c5840907de0ad41da85a1280624bc838825e855701841b6913510d50a362389082844f3abc72c85631d3d088e2eb92a083bb3c4497741b985aa2e320d7c2030b25002e005802a82ef386473440fb90be094449b400b81f6002c31687ff26ba063207dc31d015603ec05780ad035e0ccc0b9893681f706bc07d831d0156002c0dc832f066615644d5876d05da0bbc2d583ed02ee212c1ca87f725da283c94282bf222a4b720dcc31d0156002c4d5832f0c1e1d1415c8061232106be292800a8357463c32a416f8d861b24058400b801600aa098c73f0a1a17ba005c62d01f6156418e80ab07da054c0b7800b026202b4057829d035e2d32098c62d03720b9440483ed031a04c47bc8221045a08ac0d587a30f3e07749dd933d076a241a0d5c62d031a26ac0d9862b0c1a0fb40a985bb03560eec14f8f1904461fac863822684470cec9b84131903626ac8cf944f02621e8c3cf81dd0ba240c41da93a0826326ac40d862b07da18b42dd8223026206aa111c9ab0366206c315860d07da054c91c915107760a7c78c828d0fd60d0c1a091c91332088c113d32b134e089a146c2f5243a4dc44cc833d0471089e2538654837320240dc860d07da26ac50782270f46228c3cf8aa703ba1fa415f8395076a20f2113c9ab141e18ac1f68153256e06ae30683b5062650fc15f84b30e92209439f400b8c5a05bc18e80ab001606ac0b99273031a0ccc18541ab863a02ac316816f01f6156400580af0b9e02b415588090356206c31583ed02a616ec0b9818d06661c5c31e89fd1f4a2d3407182af0a0a145478c87c90f62487411383d90689089e2ac85af0c5a16ec90a838680170c74055862d02de20240d5881b0c1a03ec2ac83ed02a626ac2b2944f233e48e414687eb0e2a089c0ee800a844f18b40b78809063a02ac0d5815307da03ec2ac881b1356159491c828d03660aac2dd85af044e26647244227868a089c1ecc22509521952155c31d015618b40b782ab135602b4057818d066624da1c3c33f19b20e1c2cc85cc870f18549a788d8867f50f419f87530eae422219fd08f0eba422a155c17301f6156418e80ab0c5a05bc40481ab10360fb40a9856524720a341a193bb01f6156418e80ab0c5a05bc40481ab10360fb42b2815324720a341a189990b7640f2146c7a10f360bd439f85da835718b40b78809063a02ac0d581b9815e02b4751818c83570c74055862d02de03ec2ac8153135606ac1ca82f7023a048c1288021035f0ccc0c641ab8c5a26ac404860d07da06ac3d188a30f3e2a9c41e87e9026217aa0d5c62d0b7616bc4d5818d06664ad4724416f88160a341c380fb0ab20c7405583ed02a605bc1c684c924e60c2c08181af23e606e4452833f0f3a17ac39f87811e3105be204831d01560a341c3815305561324939830b02fa03ec1f6841702f21fec0b781b928de0f6427785eb1b4a)))) (q (q (ReplayFast.packedGroup 6 0x2c59249d9801632224e4c00b139127360058d9a9397002c6b949a980162bd24c8c00b1ab926160058a3892ef002c62a495b801632424a8c00b19cd253e0058cdc9297002c66b49458016340249ec00b1a9124ee0058d649273002c5ba4937801633da49ac00b1a4924ce0058c7c9243002c6c849178016353a486c00b1b29241e0058d9691ef002c5ac48f380162a22475c00b16c523960058b4291c7002c59948e180162dfa46ec00b1a29236e0058d0891b3002c69748bf80162fd245cc00b196922960058cc49147002c64e489b80163332447c00b199d21f60058bfe90d7002c620485f80162c5242ac00b185d20f60058c24904b002c606481f801630fa40dc00b18691fae0058bd28fbf002c5cf47cd80162e5a3d2c00b17151e8e0058ba48f43002c5d6479d80162f623cdc00b15391e4e0058ac08f17002c566478380162b623c0c00b15551de60058ae88edb002c5df476380162f5a3aec00b1769140e00585028eaf002c6c3475380163612390c00b15c51c7e0058d788e2f002c67847158016347a388c00b178d1c160058c6c8e07002c55146ed8016320a373c00b190d1b8e0058c768d87002c62d46bd801635c233ec00b15e5197e0058d8e8cab002c5b6464b801632fa31ec00b170118c60058d548c5b002c6a04619801634e230bc00b195118560058c608c27002c60c43cb8796253a2f8c00b193e33343fc8cd11492224c41f93d9198117be1bb8cc68bdb17b42f785f103f63e4c2ae90548c1b16e42a945f3a176114c25045f1a00e15747c045efa0ba07ec80445ed9f9623847e445eba5920b9449485e089cf341c2738d0480831c3414380408bc3092c99690ee8ba730ec23b43558f8a0d522e6c7c1280905ae40f816a8b9710a40d080d7226a44b452642bb9df20aea2e3c5ad1f2d170e1e0929b218116fe0058d87270a32fa2d7c5af165e1e3c59b45af8f2217822d0cfd50f0e1f346e3906c8b3f002c9ce459b8b36121c2428eb48b373ab4244908c8ad3002c9c14565943a2764244847d20f5149673d80cb1dc114060058c0d277232720e5c00b039513c60058dce89af031c5184473801634241668c608833189c2394415882a2f443c88b9c882b1e3c3ca8ba2876f389413c43ad80164eca1cfc00b01ea31b462a8c890bf60e7a1c5cb4909d22d2a1c3c00b16c613a45b6432f8b3646bc1c34073801601ca175c00b07923dd41fc8c7727c2224a157c6f50de6301a113c00b118a37442fd8d6483cf18747ba41e184960ebca41827883bb0b043ef4195832a3b6a04ac6ed01290706056832e80d70f9c0a8824b22de4e6c17384f50b7e09e476b81e7007601ac0e08a1b02aa3fe41c587ed26810736175838b215d042652b871b09e9010612583e722de196c17483e700821542015c543215a065a005c00b039a04242f781e10c56089c4af88911c6a00ac15783ad078617c497687b103ba185c64784d70cbe27ca0eec5f111ca2a641e981dc844f0eb42f89487055e04242f781e10056236c8548a5b0dd226a43c388dd106218541e188f70b3e15641db862b083218b454c82d517e6089c0c643b78056073408485ef0b5607821d6c1cd02121fdc38242af88320424157435594a6163a0e6c00b039906a60d48dbb18763f820e6c109122d06ae16a82e1162d04262d083550bde0fc4315810908321fdc01585af081a1e7c4af8615078a105428083ad07fa2a6444a88970b8e172441881ab039a358c1db41aba5ae06ac49e43ad881a257c3cf8db30fee0fc431582c117be07343a38749076e1fb439f819501f2472c76d89fd061615920e6c7f70c5633fc78c895b0f621c8466c41ab87aa0eb418181cd03550f1638d90e92736152c2664355883218b40c685af005617bc08484190fee13c41e285010b9a0ef42d780f30f2a0d542e58617141230c446382d512c113f617082d5186d0f161de831d0e3643a49cd83c50f0e0394486891312c221e41608a0489e3042420ac7f7083238aa1e2c7f70bb243a452b87870f5a1d2c4e643558bda0ef449d93c711b60e8c43c8242869b0fbc3e2872b1211089e3078d630aaa133a084c227139617c42d0802b083218b42d785d313224ce43d88923117e18c43098617021202ac4af834d078a0f54629868918e50d360a884191a3615c420885eb1ca9042611385f10b5e4ce449188bf0c62185c3c8891f103a1f64492889d0c9610645a583c513e60ff41ea8761164204245b74227805616842d782270bde17cc20c862d069a02ac86787b115620c141e985a91126225444b888110f220741aa87d5021e1e1c4c689ab015e02b430c850b09be27521a6c3bd069a13c463d8d7d0e060f5448d8cc912690d361f88f710c4e05440158571096a13c427e8d45034216d431f80ff0c75089e4af85250c3217bc01585a10c1a17cc27885011b1216ac61984fd05aa35141fe85af083200ac4af86150c5618b405587b1044e18c42e18893112e2324418881d069a358c3ea8ab10f0e1ef43e18555082a3f92113c6150b5e00ac30781510c5a236446e88c9106220746b187d50f0e15542f485050a1e15a4087822713fa43542de460d8bde17cc4af85250c1a18662788d7c8c1b0ef401584f118f6246c28088931b1213f44408d45140e2ac453d8d2b26a917ce20c89f48bdf10643b145eb896a18fa2edd36b2835) (q (ReplayFast.packedGroup 6 0x3266df861f0ea502fe03983d908120c7406489cd201e19f43c8831d017e3bc420580cd205102fe39385490a72150c45580e507e627340a8817d11c2102c1008763017e169c29386270f8a242414c8def26d2442c235874a8193032439383d9139a403c33e860b152903264e683d90f223d8c07980ed0cbe46b433e40bf939a0f643c880bf081640a40668a9c817f0f64393854b0a86412c28c89cd01ca1e441e4840b201e408433e80ff153a032405f81471d163cd4417805310f201f41948463029d2a7677890991dd52a5603983d9139a403c0b2867c946303949b8420180de07d41008dfb027e165c2d3810f022a149c6eb9196840301cc1ec8791079220b4417883f10f242a41938201118a0c0c2e080eb1bba1b9a504c3b5152902f652688d880f301dc03c8197109602f2146ca09051a28c474f4a9ba296453a54cc11702322cf2544cecb1f7928663c887951b25235e45f88d7117124a681f8751208108061008a1906511c2e40087ff13991b461f386d084cf4fbc0bd425393ee01cc447880907ce24a454d886b15120bb454e863d0e8a0ff498d8897047e094c40e8267153202844e5870b0d3602aa54ec80913ee2a6c435876b0ead2a260c5880900e627dc54d886b111e1e740cf83970e8a2a24055889113964c043ab84611fa213647e44a9b8cc2062a494c9f710120b5416d886b12521e72133c9f705aa0ff444a8869077a099c0cf879d1c021ba440489f707fa225c40e82ed0e8a2a663bb86b30d9618c478c85b126392a269468a8589d21d5a540c2f31b81290e7758ec7027638e24fdca4313f529fe34b929e9487290c01e90aa928f0f64076894694fb2b2c69b8d4b122a3532536ccdf159e342c6a583d30b85298672d81391ca5296e8298f8f02763a224a5c8a313ee24d487f894a8a5314a445c4a578c2e1e443184a5591ba0b343824a5181de22923c9c8a30f2624d487a89f69407280c82584852099280e23c847b20b919661e0865912350fde46d8615129e0fdc3ae47998f3e1e645014a4d89e61c52294c3d5048214a47694a398cea51ba506d29504fd0436367810d0da9081e103906f0eb641a2103c7510eaa419a0fdc719141907e60fd8e4b1e4607e478b41fb840e390c0fd8e40840f081c5284a31941211bc7534a0d885647ba504c28d090a11b4750428d8912121c146496f92de46e24dbc99f20b50bee1f582fa8dfb1bf423d89b69343413c25e8eee8dfb1bf423e84651d411bf674d847120ed1af6504853d8a7a2b6c35e817f16ca1fe46ba8a0d149114f6502853d0d7a4c8c6b38377112a29243298b650d1233a229ecd6d25162d941f886bd0c46169c1e08a050ff2403c2ff83d92312309c29e87f50f624c943c389a119d226cc942941b02321c7444b86fd1062039493289ff178126860a983c1218a248c63780e52942246a29ecd6d140a17fc8c48c27201e0f649458b6507e2054c35e86230fda2684087811902f633a4862853d187a0e2402e9164934335b450285ff2312309c80783d925162d940a985a70d7a1bf40728a310f6e33a449190c50f0e31bc1ea89a0946318dc7cf81731e86030477a4a0d912620fc9ec8d5e928f0f640798aea924706d4a068df48a27142c289810a91e71e4414fc3c3149236fc14f88949137318c1668d0a90f7228c2ce89348f37212c90480208e930eac1cd8cfb052d159e60a8d4504da329226ac4d50acd1c261eb894683c703b40f181928b33166454f84f3153516663fe879a858b04541fe87091fb1073e1c481ce827b395c7c8813d1e950ab608b811916890a7e2e09224832b0b3c162881e82ef475c3a984e90d7905364048f1902a60fac03986bb065a26ac087812302ee0b04180829f22de0eec39f814d0f7242740338a67028a2834418889707fa475c46c4177935601cc4048f190e8e1d240a983eb058e0eec1288545055a212c1cb8a67046e1ee439f819502ed0cb635d8f190c56054c1f5832d02e602b415482b122de0eec1c0873f0b320e5c3dc8e7e8fcf3c642ac87e700be01741b083810b7a0e5c2148db702de063c85047e78c56054c2ac80b50b9e12d41b0853302c91f1e1f491211ee2298227ac18700e6238c12583e105ce05449cd92e509ea09e4072863d0dd207bc0ce83c906060c8c43d891f26b517c647988e3201e18f22f7c75f0eb21d8484b41fd9f5607f4735413587ce1f1c09a43ff83ea096418e819f072e44121ecc89b04021fe46684201913617c459a87e70be22cd444d82010302327a100c5ff079e0ffc66585a70fba17c459a815307e64c8c1f88cc70bde324c1c883d907a627cc08c87b71126225c86f87870dfa4cc44dc888110621ba407281c50d6637ac0a2830300ce08045d0823b04723d546e085a514d917be9918cc70bfe0f3c3ee889b23122fdc31b85ef112a246c7078c4f174217ac660856f09da32aa2f7c89b0c0217fc41c90a909a24fb422e85e3286e32da1ffc5f1166a226c4008c9f078617bc663915d12460ffc86087e68bdf226c4008c9f0be22cd43448c9307a605fc2f78aac8fcf05fc55645ef9136288c3f385ef112917c62f888011135002e00593ca943b002c91e4a1b80164c0a4cac00b132922ee00588ba9433002c9c84a1780163822507c00b24b91c3e005870e9413002c88c4a058016445a4d8c00b136128060058bea93eb) (ReplayFast.packedGroup 6 0x202452b89ad127a1a244ab84f10f620da43d3847305aa1d142a8861289e3255c2de895f10123c640558b6b0c5a4b4430a847301520d844858f2888d7185c079893c88bf05fc1e344439aa2352c1bb8d5688772874528878088731fe46a2442f87864f5c7168b5088374e3c62f401d878e170c1f98a6d1a9a007469b43ff96a635146a18a4f18290f1e3c587fd159e13cc564439f87ae0f0c3a690ed07f6224c41f93d918290d5e1ab838d89e62d4a1abca1f12bd0d4e4a787fd19b613cc66f41cb88761a0c21c412b82b2260c0c98cac8227044c1b380610c4e04ac2e68587039504ae3138061282e258c06f812a842b10bc09841cb8226072c0b986270b9a45dc18641cb83960d9c0308113042a44d40c5949503090bae2798d3c842b189c1b383e5071a493c2e68fde839710241b3839082274964175917b039612a4089806106ce458c087839f078e04bc3fc8215041e0714a0b817f000606041ab8cd319c22abc2ff82e123120ff41a98bfa86af1edc1ab888321520ffc55c8d0d079e17fc3f188d121c61f943c38c05192a1ba48ba43ff910a225c568941a878f245c1b3894f021e07143db8357110a225c204834711b50e7e1b380610e6244ec78c8dd285d745ec0e584a902260d9c0e2810f05d6354466f87b706ae221c4428821112e01e43fc8d5719be354446a8b5b02fe06045678d0b079e506a175d17b039612a40898367038a043c3fe8917129e03243ff87b711b60d5c1e185da83a30fbc98341cb86ce086c2124113a2f60d9c231828d043626fa074c07b0106016425040d582260c1c074850901a9002e1d586c3039627d400585d50b820baa0e5c1cb07561b0c4bb900f0e061e441e487dd063a506c1cf889510f22aa493041cb83960eac3618689135a24ca0e5c3ab0d86403c38187910fba1bb42d3859d12660f1c404841b124a244ca0891a50faa1f642fd86e90f621ed43d987051e322dac3a086e3039627b46f28edb1469072e33283ab0fba20243a687910d861bb41e383490b4e27240e58a0107fe1bbc40681d111da1afc23184430b7a117a20dc3ab0d86403c38187910792227441183f907460c9c07286e3273613a438243c792ee283c182899d111237aa1d5c7ff07550f1684d902487571b8c279807886cb096437a82d920550d76388864b033e21521acc05f1ea10c9650c83d8863723741de88b885a30c9486b85a885333c940b98f8284b7228c16a88be8193096c064428b811e0eea12dc7f700f1070e2b484f08193026c0648079128a27dc31e8073111e0b444838073128a0e443ab89f700e6223c18283bd02a6506c44a8879131a248428581c3021e26ac208818d0c160a64046825b015e065c1a284ed0c61096e4d583f10eae3dc4893863b09da16d431841c3860a27dc44a8879131a248444b8831112622041e990b706b21ec43188b6b26e602ac2da89d9059a45fa084c8e302fa1e02064c1670316026e3ff807980f2465c08488e1022a0f6c0a580c906ba0c141f287fb139a1f6c1e4809b11160a2c11f86e7081643ca04dc35d00f2465c06487fb139a0f243c8809b0cfa0c1443b8919064e231455481c28137032404d835c82130d74064817d0cfa026e0768079232e0c143fd809b139903261ae88d900f2465c1e99489112620fc08480c911c1042646c835d00f2465c1e99489112a21e44498881060a042440f82d504b619f44048deb1fd6243432f82c5881a05da161c11923c9042640482c30dce23641ae8079232e0f4ca44889510f20b14084867c858b0f4c04f83c711961af2161c8d9058a0b0c47042c586ba01e48cb82cd05890b0e46c82cd11b20b0c1b2875307e2054c1418079232e0d74182831d01523dc45108893112a21b443c831b1e3220243e087bb277a26344f7865f238e18246bf431b850601e48cb83d306ba0c743948fe9052e0c6c9d7436586ba01e48cb890d0f6e271a161c8d900f2465c1ae881f05860a0c18e82fd0722381c20d435d80e60f62044c3ef0e7e29d203cc0790112062a0e1c5fb0d7901e604482010dce01cc1ec88d91442225c40e8831112a21e41f480790386197c2d6898d23da03cc18187b125a6050a0e1c80903860d741e2817686bb0804373875301522024344890d0b4e23641d6807300f20bf42748f250a7a05cc0a7420180f208040938993224108060e1820110120d74084c10902ed0d7648685a7040220240e188d9103e053416a87b10f4e1e1ca39881702ed08060be81c38112063205fc84b14ba008203cc07911b202263fd80be80f30fcc0c583f3011206344d5815300e60f64404839703862b540ec80ad015e0cb440f86bb0f620d7c1b287c51d4a0b5414e895f0f72169c11b87a714ce01f43ca80790cbd070e315807307b202241d686e707fa0f544498895112e21b443c881d0386197c2d6898d23da0eac28a41c3811201cc1f98809075a1a244af85a7029e14f42748752829f0fcc344895f031a18444d5862b1b660f143cf81c305fa23e43f387b1102e27443d340c987ae3f6c3a9408986ba0dac08783f300e60f641de83970112049c06488e0811301cc1ec83bd021e257c39785a711c204740a7867d01da022441788311072225c0ad8a21013a1b9c1d7881e829f3c640a983f307d60eec0a789c50299053e11f8729075a1b9c1fe83d5112621b414b80a90ea5))) (q (ReplayFast.packedGroup 6 0xf243168aa90681066e0ee801f02be05f40de807900e623dc3fd863114ae102c1b286132736164c072861507ba066c0e3c35112bd066e0af801f037a1fec03981dd14ae18c4205807906ca184c2c9939b033624240e392751f521aac67241dd8812057a0e3c7c50c4e057c094936100ca10246cf41bd8ffe057a0cdc75d01060b7ca31416184da1e448d3415f803a04ae46d8bbb1a0d007e0af812b003a007c3fe8d0a82bf060c095c01f00f200743ff88da803f007c27d8618803f060c273801d82560074239815e803b057c170816107aa04ac0cd8ad107f6225485483c7216a4c4c41c819301ca117400f801d07ee0baa00ec16107aa057c00e82e10256066c56883fb112a42a41e3845d0dd242d43c3883903260394871931311a21d34563801f07e6304c53e8ca306ee49944af82ff085e2c0c49183948337007c0bf815f071a057c17083fd112620fc0cd812b02c252044af83fd112a42a4449886d107e05441ea801f12ce02942e0809902d20d4c08787c51212164469887291fea0a5c11f8fb30e4e291ca088f410b5a35320cdc637003d058600e801f02c22c7422f801d02be0b840b08b1d025631941fe8895215220e43a683f311a2064c70d90b508ba2f840728c450f0e1ba4491926505fe0e545814161803e00740b087f918c905860af801d0835057e00e801f037a007c3fe819b07e6007c0b0801d113605fc0af419b803e066c3fc8d5682c3007c09581610ffa355a0b0c1c707aa05842ac812b078e007400f83f30336226c989833722cd05860b081c7803e00740dec7fd18c505864af801f0ffa0f5409583c7078200741f9889b058a355c2ff8f7d03ce058486d91b50cb2224c5ad8c1b0f0e1ba407289231a860d4c0549265038e2eda0cdc7fd003d057e5ad819b1a85007600f87fd02be059c00e8259037a1f740ee83c71bfe20dc41f93d907fd07760de801f0ffa007412c90ed02be0f5c989876b1a7a057c1eb801d037a007c6d5889521521dac3ee87fd04b2350c9ae8566837b057c00e801f0ff21dac6a2415f803a007c3fe815f16b60b5c0958b5d1bf20f1c1fe8895215209b46ce8b2b26ba2d520afc01f08be04ac00f87fd003a057c5348d5682bf04ac00e8df908e504ae3fc801e803b007400f815f0ffa11ac58687dd0255057e00e801f0ffa1fe40de83c701d60c0c0ee815f1aae2924449883f27b2350a0afc01f0ff20b8412183fd112620fc0af424385c20f5c1e18e2d07f6224c44a883f10f24f6469a80eb02a2007c1f7862304964e6c12191f118ea520461d85cd12bd090e072830304861e446524243848632920eecb5b16ba0b841e183fd112a21e4854862f16a24e6c0728d9d16aa4d7498441bd803e0fbc3fc87fd049600740de8b5b16ba0b8448a8b5103ba0b7457f81a906af0a1c8f842dd837a007400f87f916ba1ff45ad82dd112a20e48548193216a3674072878716aa42ac1ab41dd96ba17fc99a8b2a837b007c3fc87fd037a07744af42c59aae432c65541dd87ae0f04a408845107e224c32e83fb03ba355a0dec01f2352224c44a81bd107e0ddc9ec8438837b007c4498895107e42a49ec84391b3a34f20afd3d91a8904ae60d839f1839007600f862502a60a0c0de83c702be1ff43fc84f1003a43141628cad05c224541fe8a2d1946225465388392152064c22e90b501ca1ba43c385a51c4e10cc1dc401d878e13c41a983d3013e110c1708a23112a224c440801f07da1fe43fe86250a12257c2e6812b0ece14541858813049a007228ac3c70256145400e412b9072007c6568377025514561258514803b0d4c1e983c7003e34ec1bb801c8a2b0ebc1898f368a1314241d7444394462254854889311020f4c00f87f90ffa355c8a083af088614261818dea89e3007c3fc87fd09e2403c6ab44f185c2007c3fc93350bfe11ce2798d4482bf007c0af846b8ff230720afc01f0ffa306c0de83c7122a304c87683fd112a057c41c8daf182d057e2ff801f0782225441c90a902be117485a80e507ef1ba43c38a2522d90df61c48940866f110c44a42c598360f648628c62837b05fc00fc1bd132a007c1a9830507a60fcc03983bd2836224c44a8897110221e440e8deb131a245c49e862727120cdc1be87b101564bb4162437d860a37ac48b86270b9a42dc08789ab015e02b48fa81970a5e165c3ea937114ad0cde4ca801f06a60c141e983f300e606f41de941b112622046f589170a124e2431683f1112a21e44c6893d0c160544313850b0bd2225c40e88310c2a11cca0b8f7101520cdc3d887bb0f8242dc1fb810f1356449c72f863b0b2e1f5c3d386b30f0e295c11c8a630d750cde305850b0c4e3c64208810f024a4afc2c585971e0d007e0de837d0fee265431883370c1611ac30c85fb13c6007a235c37d066e29ec1f9837d0fee0cdc0c5868909e10df61f98809037a28c40de850900f20b841fe88971062225443c833707d626541be87ef0f8a1fb454385bd12ae41843aa905c86fb0fac1f9837d0606062c121862b0d121e1c54385bd0b410df61f5837d06fe043c03081430b2e255c3138f3312110cde1f58073132a24f4235851500f20b841fe8895112e21e4418881d066e14244c6879502861f5418190928a2b24f44ca87f7135a18c2284c3f3031601cc28487f700f213cc316450987e60e441f586170c62) (q (ReplayFast.packedGroup 6 0x11602280291f7a1224730404580523ef423d846f1f6e3ee490583831f861f2c7e240299f6a00a48fc8e60805318dc1f98fb908e210f424c8fb70052011403c84fb09e601cc2a484d1115a444c26b84210cda19c428c8fbf248a3f0a2a4c6990d2a4bfa21ec3f31f7211c424c8fb70e9a1b2c0628f0d087a1da47e084d90e7622bc446848109761dbc7df443d8d2a1a747e087711f450fe6002843c87e748047b784930376398423e81371f6e48d47a6427b8a7a15242b2895100e60f4c1e187dd0fb60fcc45c8791060a0fe44f982d1112622542e4819d1102222c854823f26b61ba413d880903160bcc5b582e90eda1ec450987048acb152429e854b86920f0c4c283f30aca1c1452a83d51236152c4498895112e21b445b90a9106220748ae893b13220f44054856711d61db44da86891172257ca488dc90f22169c30d85c50faa1f643d887b50f66199478c8729052a0a5c2709237048e26ea2b3c60b07a223ac344895f0b4e278c6fd456587e61f7440485eb0eda0b6c330899107a223aa2a5c783135e01cc45c454982ee1fdc4e5453d907a1ff429e86bc8a871ad43da87d68a7b13cc60f45279312149c829856320c9149e2ae89b68a4b439ca224515868200f409d40e981d20d02284d3230b31140e2d389fe82130b1408444ff9f660e249d344f789ee1ff449c44f796ee13cc5b4432f865e4572278d22f09a10c46188907489db13b41c682cf172113b61c68bae88c7118c35f441f88c6107a273c46325391086231842089af118c8d1444d88c61132268c4632381112623184488903118c281401d89020072241c483003911fe23f801c80db01b400e44c789ee0072257c4ed003912ae2d8801c88fb11f400e447b88f60072243c487003912962d1801c88e311c400e446f88de0072236c46d0039119e233801c88cb119400e448b89160072244c48900391216242801c88f31ae400e4417877a2582035c41700d5076e17281da878f05441e34337a2960cda175c46f05d511ce92d8a88817f0fa405f446b87d21e6a1aac62706a91186257912e8093012453f445f8b021dfa227c6270b9911163fc807288870f9c39544398bfe13420edc3ef03b510be04686e0883711e400e43ffa04a1d6c81143e184960f841dd43fb97da17a2190c3fb06422bea1fdc0a5014e2e4a038c07100390486090927287ef37a43df877b226212d452943b98bde0ee449443c98afe16144d343c7a8b205921dcc7550eb6410a107c4d728d1083601f87372962083c3588bf9041a0a6629280cf28ad09ce14c82731d810e3616d838c873f0e7c5c482d5174d0e7e16982db180d0a4e00e839701060a4a1c6c2df059631721b0c7ad229d04f66b5934c827704f47b0813902763942086c10d06810d4e35886a503b90d062b284ab00390cde92c929705690cd616c82df0f490bae28188bb117a000449542d7900a1d34162900f0e150b1689987ff04df01cc03c84f30c9506de27f801c82f336f4227412b8bba143c9f1405b87da452c54d826f23ea273a00fc7ff031a007c00e87ff0c564bb4942874d01921f7403991e1072204ac00181c100b6001421690d5289e178c4ea817880b7007c00e87ff0c564bb4942874d01921f7403991e1072204ac3a281b713560b14a30805b0eea15f2162c01f003a1ffc3a680c90fba04ac315807307224bb494291e1038206dc4d5860f0042035c0b241b78382000c0578173061605e4214850f13a905e62dd8a1b20b2418c2ae8f94825718ac23092ec824b0fb442b9138803f1ff400f87ff00e60e4200fc01f025604940578463010601f401c84cd036e05e43b780cd1dda11bc77441b7a2aa0cd20bcd01f08ca407200fc12b024a02bc0b98179036e0b1431b801e858b05cc057846307da45549098a6b04de47d454d8d99125e194432286ad076a200c31b82d70f5234c420a859a836f118c14991550c6e280a0bcc12502f204ac231874d019201cc3ee81b705d60b14177c0cf019a38e2175c0af02a63fd48aa826f23ea1ddc35688ab098a131c2b685a0836f118c149826f0b9a47d2095c12b08c604948fa81b70c521732095c2ed05de0e542318083025506de17782ed08c6020c09280af08b60e54095c775025628da092c7ff024a118c17583ed036e0e44039862502f6513c8cd830c836f0bac4d5810f036d0a0651d828085d7118c1768083072a0baa092c12505da0bbc1ca83368533031414c433788c60bb404182eb80e2391c14cc0c11c710a4e9a48e8708e24122092c3ed272a043c09281b7836e0a3606380cd1d8106de77080c10531049609287ff072104961f69395024a118c0db807305260a348bd876905710a3631b828c85270fb49ca812508c60a4c03e821b00720ae43b284cc85270a4c1ca8393030201ca16ec76f09990b5e44f8f76858b39ec238901e8527118c04180710f5d09b6254828d003909ae13588dc815722e42d38791121e02aa130c9a109763b9a121c5a706c1079e0a985e9011a05ea0eec4a50dfa00720eac261003906f60468a40833709043c885a7140e1f643ea868f0f621ecc3218f1910c21ca414991e7009207520afc445102a13843998864825712242389054803f296c23684711d15007600e812b1002007c1e389950ff6403c318401f82be060c0af817d003e23dc4ca807303360d4c3fd863114ae) (ReplayFast.packedGroup 6 0x16e10d82c100b651ec1d7405b80b6012410082db015a200c1c98d22815b016c10082df05b634cc38d86bd09d20d6202dd323008101260e1821b004601243d082e10759012616d80488083086c011820105b601040e180498cc202f2020c20105b6086c0118153015a0a040bf8041157e17fc86289e10091010610d8281049602b4312820100460b04020805b015e049c27c40af8046086c1cf817f05b6257c25284af157a078c64c4041843602b43ee80230582010489081271a62040c0578121072e49c414c40418582008c10d80ad050216e4100824b05be0b6c1f4833705920104177856f09d21af2020c5b904960fa4020839f0842109c2188e11237a128a213d103053110863b7876504da3844a548550873f054c862404184960fa40a9839700823f1a164c2db0ffa0d62140c0ad04020b4c16d8c0b02fe166414085b90ade0e7c2748c08850312bc60440ad84020b4c16d80ad037202fe4018c10815b080416f82db0436008c0a982c10ff234a469990c51a4601bc0bf8ac5194239dc1c980ad158e346414084cc815b05fc5628d2319420e4c076862507d220ec4188147027e165c087817b015e02b41648d8b072e11ac05f84ab0ee24e7ca208ebc87271c4c164c4e91a3108061c9820105921fe45d842c984021ff4170820107261fe45ed42018726086c01182c103861e843ce824b05c20b2410041218c0225348554103824e04d489080ad015e18a430085b3241e04848fa89590616040c9af43938436054c01183930f42109c0dc842105dd109e3fe87a08843403c8628b9a8727086c01182e10726070c1d6c66104010e4e170821b02a6008c3fe81b9049605fc54b900f1f660f6210dc21b0ffa285a177c17f03c32a3c16f8ac28047008c50b81c3049607841c9818a83c3008c0e18a17058207849db8421053107861258007000a4f0c0f084d304f1031e06383ad05de157c2b18f3c85df2f8c7814023872a0bbc175842707de092c1609445276e2f341c78022884f1ff410d43ad9e7e3d0c2ae8f0882730ebc0c240238582008c14c80cd051a4edc01a8ec502723b1c0b99434804703341d682ef1dd6033424f849b092a0a347738ee91dda4edc02984d30cce008c01a8ecf1d8a3784477911310a2139c079897c884301cc1c7441f898e12bc4c841e1853207841c743f38c6e09b21d6c2c101060e5414c40b981720b8416d8b0687270b041f6812502f651143128073071e083a1c1ce3b090a38f205cc0b9169d0d665d482df1a410cee49f887c85d71ff40dc4249806e4f220dec6010a16483c0de85e8843737b427641d3875a01e416786c2832b01e40ca82d9140106e60dc82db05be0b4c60741b983720b641708b86837306e45d740b985be2bf2024cc9b05b62e72022c04505c20b6c5e740459a4e0b7c5d5402f890e106c73e4001870601140248fb505d600bc24e8fbd00023eec3e887cf1f863f14493836b1e9a04e47b7404580923ed4175802f093a3ef40008fbb008a0dac3e78fc4808b0bac01784b909223ee424e8fbd1ede013c022800105d600bc248821b0fda16444af404985d600bc2488fb900023eec05c8f4d02723dbc24e8fbd0d220d6445988611f6a044c7d180510f9e10247e283950fda07d47e081d300920a0c4888f0c81733ed4175802f093a3ef40008fbb0fa21f3c7e1924b1f8901360bf8072805f0bac0008fbb1f6e00bc24b8fbd0cce1f443e78fb51f863f142c492af1ede3e8c349804d02723d3401a833b296a3efc25d875b049207d423188ef11da23c488980b9111a107c8fd81d3090214641a482830152021408583911e1a05f49e0424980023eec175802f092e3ef43e88fc30f9e3f147da85891ede04e494c8f4c805f3ee401786990d3a3f147d192af1f6900be00082eb1f723edc7dd8ecd005e12f41f98f6f072609221f9cfb71d9a12f401782eb00023eec1ac8393915a444c2d6842086b3086c1758449089a136c26c80511e1a3f047d182b122b10bae0008fbb05d611b47dc43538c4215c2175d2c100b200047dd86a31f7a11fc93f8fb6843700042d38fba800318dc00040459d963f04014c4d9117500067da83f31f6e00a47de854905d6086c0008fb900523ef41f98fb70cce01141a98fc50aee0d647658fc10d1a118a1a9c0291f7a0fcc7db86670436011434784630f961d343ad8fc3229a3efa175c04500023ee424a8498843701140008fb9092a39841f980291f7a07d46d38353087a155c21380650ee23b2c03c8891224500061f98fb7005211040ee8001008e11a4766821b00523ef425e83930ee23b2c7e084d905d50e4e0148fbd242e228405c821b0d223e8c12f80510a3601cc14193ad072511a61f98fb7005211040ee8001008e086c7de86910fd63b3490b863911421d3423980b90ee23e8c91b84690f6e3f1210dc0291f7a01140fa84d7043615262a488ee843707d40148fbd0d22199c022846309e613440288fa304363ed226bc6910cce22b4458911311ea118c27d85bb0a32107a000c3f300523edc0228fbd0ab2135c0fa8001115a152688992171d990006348844d0892000427484f31e29135e2ac83f300523ef47db84d71e1a012c6ef8ecc89af01142ac80291f7a1a4476692171bbe228402891a11f4611243b884d91f811266730843d818a3c321f9c04509360e0e73080cb1d99))))) (q (q (q (ReplayFast.packedGroup 6 0x1764598419f84b243a427d821a833b03f408f880882db03f408f8809024a4dc408f812501fa074c03986bb05fa01341f48153063e05b40aa83bb0216299c0ce819f1dbe3c620cfc7c506be25fc6f3419d8c22054c7e794730db61b7478c8909265602aa0b6c4ef04ad04960c6811f80e605f43fd838682070ef4417883110f2225c4a140fd8ffe062c3ff807301fa06343fb8a1b0e4e040c86791210f8a24243e380a316d61ca408f8125126a228c0798dd10b5a3d7448f80cf230d049609289ad164603d2092c93307aa0b344f890db103617ec9cd854a823f27dc447892113b203cc1668f5c820703f403987ff031a1fdc3938a1b009a16ec4bf9063023e040c4fb825313b20b3481d8ef305e61dcc110886b212209947f9411f84621b2c0388eac8207257c31580730206047c45293e713d60f543d892ed01e9047e3ff895f0b3a040c039818d0fee1c9c50d85bb12fe418c02681b30e3e4214136822b044a13a426c903b1276425416682d527fe1d145f3410380e61ffc43d895e81fb1d3406487dd00e61ffc1c88a1b0e4e0bac71080fd00e61d3406487dd0ffe252a07ec04d0e9a03243ee8a1b01fa24dc38f88a507a6194c16884e904ba067449d8bbd103503f64d690c912b5036e90384911da901fe14583fa809b05fc039804d0c1e0594026807f024a10a49ac842d23a6042c081860f02fa054406d9203023e0be41f68155053a05ea06dc429085a042c06d80fc824b01340be84cd024a05b49ac8773023d05b60be804d024a183c26584b5099a065c1cb81338ee6518414c4125809a183c26584b50bbe1334081817d06020fc4092819728c20c3402f8a3903b904960be810306024d6408fc3970531040e0bf804d02fa040c2668d1d0e262022081c04d00fe4e6c29b842d0852474c8b480db020616ac38989c32632099a081c04d0c1e05f40a88df101fb1314055c62b0bd101fe0bf817d009a01fc9cd80e500e206dc25780790e2a192c38885ab0dc6047c44b88310956051a03fc04d00e2020c0be930100fe0e5c731407f82fe12bc1ae404d809a05f4081807f2242049c48487c5072e4b7a03fc0fd02fa0e5c0bf812500de257c08180411172237410d8259033e01fc73d8e6305f21aec055407f824a05fc45c817d0436067c12c895f11ba0e5c081804128c201fc7da927105f24dc4055c0ab04a503f60bf817d024a0e5c099806f020601040b683fd113220a40f680fd0ee609820f6c53703da39ec5b587750ee650547478379098247aa0f6d461256105b60bf817d0b3d04960bf812509ad04ce27d8078824b05fc09287f70f3904960bf876d0fbe05f43d080410bf60ff485c88c4820705f40bf804109ce1d3406481030f421f7c3b6816d0f45040e0bf84e70e9a03240be838f008201bc0998103083e04940f1859f07a609ac73d82f904b2277c38284c703da514a135c0c90a36421c0b689910ad61c120b6c3d313bd04960be817f04d6237402084e70266040c45c83fd112a21e4182831b0e9a0324092883d033e0bc419187870f2e03940b6893a824b09ac1f681330c5201bc273817d071e01040a8825905d2092c2638e7b024a085c7a3426b82fe05f402084e702061d3406485fb03c6167c1e99490826705fc273874d01921f740be838f0082257c099859f141e070c44b8831020642f40f189c703661ec42ad8b6b203d04ce3a680c902fa0104276813305d209aa276c3fd112e20c408181190a05139e0bf817689af01e427d876c84d72094280826a81db03b41e244c78b6e086a25ec0cd1ddd12ee90d84d0893306dc24c449d945e466a24dc57b1b1a4f9c24bc70709ed119e80e901f08ce4082248c4910d8e1b2424b8499898e1af224bc6750cf21332249c637206d124636481b6887b265c2ea88930b8238c2218c43d1ac21bdc619400f9346151c3228431001e453a207c5f7081d11a61a08469099911ce2d68d1a88d711ac23e847b1d1911ae7438489209911a643f86dd14bd118e5e290c115251136a05948085130a2422c826c88934b448dc87f4887b1bd43798c1e88771af46c486fb18610a2e14585e884c326842608260865f356c6ac832f1ac110c63238433096d00be017902d08fa3a02213ce270f3103b607682c4884312941fac07102890f160c6809b8e4213cc04d43ad8de60f14814439f80e617c21acc9c106b10e4e162878086b30d641c3c40905d50d663c9835912421de449b88a507a6432a1acc35912b626943c04359935a251491389a885df195c7fe91c685d71c9c21d808514363d8a0d9c1b3116a173a16bc50b0c0e17fc3c890e3250e247c072881d0342153c23c8a9085a729ec69542c98f22279c1fe42818966297a0d4c24b23e206a213dc24b07ce4314868425b892a124ca0a42498c0e190210dc27b11b908063fb875683c7192c27488b883c30b5c4d441c3a32a0fd41e1888e82670fb43d0806f02a239ec0998661049651141dd8249276d04ce45187a1104a01fc4eb4121950a272a081c71709d2254205fc7f70b3e094c867813307fa257c44a93d721520e1c46b9365015502be02082c1271625ac12880730cc2096c3fb859f04a60b544d6881b0c163f72005c00b01e902b629a940e80b70334775404985d6070a020c0410092080416d82d300b606e405f817f0a11016e10082db009205fc02d87fd03c1) (ReplayFast.packedGroup 6 0x3d6499791ba82db0b648af411b90fa21ac8a492e281eb01e44048073031606340058177081a02f417083fd112a21e427987170c961c7c182898c815f059c0c3818b00d701ac0578115081203d408d80cd1d8d046e2048857051903d603580af022a1fec0cd840b00e6102403c817d09e639ec8a1864b0eae01541829279226a46b438f406b80d61fec313840900f201cc205815112121f1439480e707560b3c05280f51b3e071414a886f10e642a4410918b036e36042df40f587ba029403c82cf12121ca43e2840900e6043c0b48845109242a443884f30c6a479c0db93a510aa3b5c13e877d257a46dc2df40e79212102403c8073081605f40a885450e8e4e94198873f01ce0dcc09482c727863b5c03c82990a4601ec0b7823507fe1d7c25e40e78f8a102c4c99341047a0cd45d940af80f201f6279871680d7102420180790816066c3fd817d0006045c035812f00fa450c16783ab049603ac19b8303015e1c5c2d381eb23b502be08b90f3023620b44cf814480fb04bc001811700f201cc8a182d9067622fa035c16d00d6102420587fb00fa039c05781cd268228243f6896a815f0d240fa8003022e01e40ca83ab1d76029442481b709e621c40ce83811efe03d43968755015e3e248238f84833b071410f82950eaa3e22073c07d02da01ac3fd8003022e102403c8073081605f40ce80e70756102c0be82cf014a3bfc0299429076e147c1088f8907021d5407ac7ed1f19039e08b8079002e00449e080e70aea03d44ec859d126501f60b6817d145e015403e812d062a01ac204840300f201cc2058151274a067c0d681d924721514967816f046a0ee20d6c017080601e40ca890b07563fec12b80a51e5e1b7c3a88f2c833f05f40b6812d062a05449d2823f1ea601ac3fd8409080601e4039819d27360eac16780a511be13ec48c81651172272c305822682db01ac3fd8003022e1024039840b033605f472b812f145e05b40ec819d267d05b603c8e7b059e0eaa035c7fb0006045c204807900e6102c0be816d042e04b48a182df066a0b3c3ef879d0f9a24fc3c8824b0f463e5403584b0833b01ac2f5419b80ce05b6204840b05310236046887e82bf0b341708c8a829f03147a0414d890e106c73281f71ce50496243846d08363a5a091c6d5092243e2090c4191211047e2678223099a44c425988e708e903c6087841881ab28a424886d4817f0f6c71440af80a213c2005c00b0ffe002c3fd8079015e13cc3ab40af801605f404d900f0589028603982c5201e0492005c11f031a01349ae800b15aa028406a8745015e02fa06ac17701430284404800b0c56047c3f48427291d0286005818d0382047c305804d0e8a0bb49c58fdc8017047c0a680a11356048c08e800b05a609a2005c0a11356043c08f818d26ba05343fb800b0d12257c02681b301aa0dac1bc85a70b3e0f5416681c3112e20c421081450d96019c0ee820f150208e206ac11f0d12257c2d3814d16d6047c0c680a11356043c9ae87f70016167c16683fd112e20c40a2806706190286050859f023e0634893814d0c16013431583e902a603546958f190e8228d476d83170ef6023405a884b03be0e1206ac0f10299028608f818d029a4d743fb800b059a0f540e1889310da028c02681f50d12257c05080d513e2090439486d905223c640c880f104b2002c16683d50386225c40e88952152224c440886d02421be40cd88d681e329ec08f40d58142047c0c6814d26ba1fdc00582cd01460f540e18897103a22548548879112622dc436868912be05b41de80d5033a06cc0a789b110d6215446287910c36169c2e287a70fb21ec43d986651e321ca414b874909c2091c1228327088e03c40af414f823e1a244af804d05e627b42de8a7b029d06760b680a1023e06340a6935d0fee002c16683d5043613a425f9491040105b608f818d029a4d7445f864b03c627b425740a1823e06340a6935d0fee002c16680a307aa070c44a90a9014205b49c0935b0bf622fc10d89ed095e192a0b6c11f031a05349ae87f700160b34344895f009a21ac17985a70eae05b4274821a82db1d3438789ed0b7a40da050c11f059a1d349ae89f11e421ca40508f1914f614a4502400b801627620a6c14d1356043c31588f9023e1a240d9818d03a601e44af804d02a6202452683fd112e20c421081771b66212c9b892eb096a039412a8533027e05bc03384a8829f05cc121414d831a01e452681d3101205cc08f868912be169c08f935d029e05da092c79d01da01bc09282df03c201e2092c2191cf5047e092804d02da2b5407e8073023e20240ce87ed065a44844bf814c833b03f408f80bd00f20b841fe8897103a0494404861100e63c6448487b112fe13ec0cf819d1171067e07e811f00f220240928611017a0b841fe8897103a3c64484897f0f62257c27d912b0f6224ec0cec7d5102e47420b6c62b01fa01e40398125009a05b412c819d0bb2067c3948f1912120bec496897f0b76198c3dc81ad067e07b4115905f0e9e41720f6c34903da41747f68ea706d2404c34b842283db0d243a7868d20be3fbc7548369084640520cfc16d033a03f403c8073024a176408f825903a618ac0268349033e07b478c890905f625fc2dd86630f7206b4830903921163fc41b492ad202e259475541ed81fa05b40ce8073024a)) (q (ReplayFast.packedGroup 6 0x46004808f147a0134006800b03ca0e3c0308065002201ac0a8807314f216e4149407392be022c293406b80125254004800b00d600140328061147a144c2d9847480d700240398621001a002c0a8807d00d645e48be406b801a092c03580ff142101f612586af06de07c2039c0d901d5003600487fd00125254004800d02a2351c31187f900160b940ec93270bc245f2006c00902a2351c311800b03b2076c9cd932722f9002e0048073001a01341c8803d00fa092c0bf809b05d2002c8ff806a801704ec00593dc81370024039800d009a0e4401e807d049605fc0a883ef0c46351c04d813b001605549938ffd1e8e45f4328827f14ee46ac28a80a10511026e070812f06e2240489b4073801200340268391007a01f4125817f0c0a05441728073273604ec09783ef1b0610bc15a4073801a01341c8807d00e6026c36582e5092229bc87780a18012181402f803d001a092c0a883ef1a8e0bbc0aa899b0e3a042c214864081370034026839100fa0b941258fa907de0ada045d3271a8d01f601e8009001a0134302815100fa026c4af808b05ca0e3c10b873500b235dc293408b80120034125817f01160fbc292408b97d20284537809b12be003403e808b0a464bcc3f680c70485022e0048225014229bc04d895f001a01f4125817f02a201dc7a8808b056614ec522852681430024537809b049605fc15c949504f2089411486330012014c059831f0a46442c30281510a8e17a429c84a103d2168204dc009001a01f40bf860502a2188404780350a2616342c780590e6a0b943f685e922160ae2047d4950011022e1f782b480fb00240bf912d01ae5252039c2e50475017e3fc8008801b00243fc8009001a525201ec637001100ee25381d4801b054412583e722de00342f592c911a61cfa006c00902a2092c1f3916f069201340bf8259072e0034003800501fe00ec01a803d00e609fc02f87190166257415f405f8e4e0e5c42c8363282a10548088fd320a23a4c83586930ce500360a8827b001201341cb805f02a216ac006806b055201f40bf80f901160e04a26898700f21b541f980088117054412583e722de1a9c61d8a3480fb37dc6cf406b84964884877400d80120e5c1f3824b057e4edc03580d723a600347fc84b506a501ae00483e707020dec18a827b00d607a403c86d507e501e6513800880d7002431085b30379017e004804d072e054412583e722de01cc02f838104f61fb415f80790b6601aa03cd3b7072e092c4af81e900f2002431b8a4301963a2a03cc597094a308c13f885906c609b2039c5510cb61c347ab405fa3a65134026839700be1b54039854108d501ce00491d301ae51340bf824b00d6261c136405f8012474c06b944d07ce092c2dc806b1ff2017c15f406b801218140a886210a262bc4506405f801205fc4c386d6809b060c004402b8daa1244366401fa5964d8a00ac341113e369a005c537131e0d02004c0090ffe062c004800b00e60e4401580fd031a182c00f89570b7a01c400a8e8a803f0634026800901fa182c0058073072200ac1f8862b02a61b2c02f919f02e6007c5b592ed1e32083ca0b873d00ee266409585e9096e27b415e8554803f01340058371136601ac075801e80d70dc402683f102a601ac36582f319de07bc8e7406b82e6467c1f8862b04ae4c8202fc00901fa0634305800b00e60fc431581531356017c0f3808b01c20eea02fc00900e6002c1c8818d009a017c315806b25da02d2035c009031a03f4305800b00e60e4401589b300d6059200fc00b250a26cc3a680c90fba3b4400f872480bf1b2ca30805f00ba2ad411c8a8103b901ae02683f102a603e407f8197264e0c2c09983bb19de095a015c07300160e44004874d01921f7407e850b0c5200ac2da83f1031a182c03589ab0822079c297834500be065a035c1530a1618a430585e907e205cc31f808f051a2ecc9908b6a805701cc0058391005609cc0c6806b001203f407f80f900560fc40a9850b0c5201cc00583910c1617a4026885708c20c2c9b093bd0f821eec1dd807f0dca282c949406b801203f48d6818c8057063400480fd0c160056a308a588013002405e826f002a002c03c834711262204015895f058601f200ac18b001301ac076802b00e60e4c04d80a1058201e416c82cf078a257c3fd83e5073e0eac0a9800b0236092c1f081b327ea02bc00480e701ba0c643e4801481cf054c1f0862b068627f2004c009289e4ef400ac4091ebe00547b240af82aa041401d93c8814301cc035839301da0f14015895f081610240c3800b0ff63d643d58f830232403c4a2409b909a01ae035817d00f213cc32a402b80e602bc04d80f502121fec31e879100560284472402b813602bc07a87fb073e054431e8627021243fc27b860b12a610240cd840b0c7a1e4403c836510be00ac16789f509ea13ec475402b8c7a01e473d902900560eb4475402ba73612d401540a18ff60e7c205863d00f2242420480e706ca0eac42f82cf205222ac672409b81ea05f404d82c5063a03b41f1807902da0eac7b882cf0816002ca0b87fb02fa026c2048f59014204144aa803b046505b60bb80f508161fec005817d01360b1418e835901da18a40a980790ae2102425a84df02da046c6a3824b02de0b7c0bc87a305ae1e720bcc24b11a64cbc0bc416f8142) (q (ReplayFast.packedGroup 6 0xf4002800300e607d41a0820d085610b429b889f114e24bc4278223120a480c57780b108aa46447d2802502720bfa012c2e9016a09ca002c03d0009001e13b84cc800b07d478d8341041a0ec2001c03d000a000c0fa8083068100160fa86a30da619ec00180050eea00aa002c1bb242600f4017400383ea494400181cb00e6133c95f806325a200f40c6400381ea07d40e4807300060014343803f0a6e06fc2b9827126ba00f451a84cf0d5a102c003912f081607d40c28df5072a09ca003c02523fa0612002d21303ea07240019415080e00f40fa81c92426504c24284871d6607d40e4841d000a484ca098487090a39aca0a866f090e12140e48e3d04ca00b437f88fd1032001c0d34003807a07d40e4921311f650541439413000644bc05240038392041426280730b0623a438d8002820b0f24840400380e6041400180e7161e06f207ac1f50392484c0ff921303ea0724497803f0ae60ce439c803d01ea06748dc9081020a257a0e5c67f12e5067673a819d2069072602c92c2838b369c4b4876103f900060e28e63000208247e641c5838a3a341028e7a838b080c1d241a584620e5a0c3c4ab07e9049625181248153061c054407f8e9a01fa0cec48509123a020cdc51702ad00ae351802a832b018c13641918cae4c32068c64901a1062e218843a826308547c381308303050c1d1883282ff33b49f38cf4809f2a647b940299f2241748299061009e1d54014417781c2062a018c17d006105763ca87911af9052650f93e709ed04de9f390c907aa2c62099c497064216b4271412b81b24962054cb5f01522c7a082c487038a12142af8e5a814b02940fc40d380e6133a052c0c1018a0e0a049c05f0125028e27481808127028404980a30309024e051807f09d2024c6c48b6f0bf601340bf83c307ae029400185d5149205dc1ec889513d2046a052c07f09d2028c0498b6f009a05fc50f8d88814702cc049809b02fe01fc2748ae527da20e444a8d89074e4a347078a2318f230c406985eb19e5024e27d807f80fe02840bf407f8d7a13cc6b0849905c20f0c082809316be0f5ca1c8893107e368c00180d901ce35841e186bd05c250e44498881107e0f5c03e81512626356428589530256028c0528c6707de04cc03289090f62338c3f9807e82670634087935d11e632ba095c169017e043c0908ce2820b1af42798d6107860b84569809316be0f5ca1c8895107232c40608709000604149898d5881271af427984991ac202cc56983c3025617fc0a482e10fb613cc51583fd2646224c44a88971ab220e48548831103a03240828cb108ba42d421c895f0196024c3ad86f10dd61e2428285a70a863dac3eb83b30ac2209a095c0dd01b23564077832e81a7066c27484fb1791021e28380ef02ba17e4272406d855a33f408a8b7c8087348469186f51811007617e8bdf003900c60708340804b12cc25a80b108ae008200cc34b220e510a009c30113160bfa007cdf50309001e18e8396800b07340e89213000a001c80c81910086003c0fa806d039226f42b980130e7203d47b48ef708b2420489792d123721a2c7d08f45033a00c41a780d3010e0652007d2132032003c9528dcb1f4200c400c885b10a204ac07081370ae63da477b8ff71b9a00943318645034a453c18e8a3c8257003c9528fa10396150409b8f68801f121c8444007800a1a8c8fa92430eea0c32002c4cd039a0744261800520fe1a8c8fa80c51e75001653880e7001e04cc0038005229e371432284370a6a04aa0e8c1cd1d621a8c8fa8e4d018238fa0e6c0711d3a07342428ea8839b073407085731cda19a42bc8e5d0aee00c43598e3f242600b473c81c90032216c42881a5063a1f2c75c922906c107360e5853f1d72372ca55400f801e20420e5c45b08b219141fc41c5890a121c75b41c3872e30f41ca41c1846e2f546969421190906f6242848714c101ae03991292166035c010401d80d640bc81a801d1d0506c618881b10ab615747ce41b1906a3e620cfc4c91635062e07380c9219902360c5808c824b04940cf8e9908ca3a7a0d6c08b05f5067e238847d20e9067680c8f45051e425a0cdc6bd09e62ee20cac80f10b6075a0c6c7ed2261062e242846d083641da0c3c0a7014a319a0a6c1b1092208e2017c02f029a39a20c1cb4b09e62d3a0c0c4f30d79055e039815721d505fe0bf86bd09e6343a0bfc4fb09d234820bec0e70056048c616417981ce509a0bbc4e909f634846c493e71af50236046907508de41ea046c46508f6420a004c08d0011047e08f800882df25d4004416d88d200220b2c49300110556225800882770d4c004413383960022095c9fb0011046e7198008821707ec00441098c1a0022082c377001103f68e2800881f3406c00440f5a1560022076c87f0011039e310800881c316cc00440dd8b72002206cc5b7001103263008008818f1ff400440bd8c4a0022059c17f001102be403800881432004004409b83020022045c633001101f6302800880e7180c004406b80d640b42418e8080d7122c23f8e7c80cb074400440618012188c48493ab05f5004600486030d3e063c850874a801b13ac004400b80125254004801100d60034005804d02fe05448ec8397007a01842ab807280c30024125801102a2002c1b7803d001a01341cb817f00d647644af92590a4d) (ReplayFast.packedGroup 6 0x10b4068892f072a195c3288073001a3fa4030400d872e09b41ca824b05ee0f9c07d85e7002e0cda002c0030c9207d4086842d01a209b449783950ca2005444f8e751c3e07142d38005252e448c0e080630da1001603980e707ed000e0fa8003001a00f405080c7005201e4092826d0cf210b436b86cf0312004c0118df3003e0e5401a889f1cd200dc00280b70c9a16b424b4037872a02f41f481c310960474093819a806b0e5403992b9005a0fa46fa9193038500b605b830c8053003401e800304da031c7b6401f83ea0e5c7eb801e804b022ca11402383ea004c1ca8397073a07d495940218016061200cc1f503ba3b0c000401380de004c1a4800d000607d474480191d22008426c8e7b0eb20b6c69040199d1207d400c80230ee2083a011c1f5125e3f9c00f401985fe0aa415282830032391c73884db0d3a12ec0eb4013801a000c0fa8013007a1b5a009c00d0006004c0378e88802707d4009800d00de008617f84b91d22136434a801909a222bc44684810eaa1d447468e8f0cea49ac032401980a2012c73882a31c8d004e0fa802328c6003600c81f50026146c4d581f50106000c95a842d099a03b42f1802101b2003425086a1004a0d8a010c1f50106006400992b5085a03b425984cd0006109401e84a1031e19d44f24019818e07d400c80830026000c010803d094210a40148217025a145c142807303ea05444af804d05fe0e34121802d0fe24c52016c0ab077100ae1e78d32805300640fa8217025a004c50a80210106000c01e851b094210a420e802b1f5e00a2015c38d0596321463f80cd0b4e01340438aa480533ca477f8f270aba257a010c1f50106004c00c802b03ea127c010926b000600a420481f505fe00fc4af4029803200ac0fa849f004249ac001852712bd00860fa85d6803307d40018019295a00840418025005200ae33a93d4805349ac93480ec804b1b04362802a804300640fa91f6803307d400c80d9010500660fa8083014207d400980031c22006417f82f9256a1c4c11190008033000c0fa84a10856384495a85911b7a000c0fa8e112952004c28d84a10852227c5c281330b29004e0fa800300e6009404180190042039c06c840b00520614873802d119a01ec95a90ad0b2240042f180350942133c47d87730fda48ec180801328ee002a01ad4ad01d900b601a939a8053020c20580d901ce00a49db817309ba38443b98675005900a61f6817b256a10b40238e10804307d401280830006008405e83ed0052026c0bd92b5085a00dc023c4cd05ba08bc1ba8012805300841f680bd03ea020c9db842d09ba00a416e8a38805307d404193b7085a000c01b402183ea439c01e81f5004a00a4a56804705ba13341808c3b045e1a94010404788160092014c1f5004a085c09680190106000c2508e11119a00a417380468053000c012801903ea085c096808309423844466804900e6257c18085ed049614dc0c283c7054e12e42d38028809307d41748047913e17b44af401983ea009420280190073031c180401983ea009401e84050106000c1748019017a0fb4023804902f6044c01c40498106240c0b98e11021619aa023c3ed05d2101410b8083008e240c7fc82a31c22042c93581c2808f0fb405e82e9080a020c0bd842506ce00e6085873f002500660fa8025080a00e400c8083030a002c9cd944d0216003c09a839480734f0c481401983ea009410b812d007a10140018019054e456c3f681c2803310144af82e904b2020c25c8039295a001c1ca8397008e0f9c18e801900264abc0d84039880a020c70888cd00410096012803903ea020ca5493b7085627e2012c1f524f6000c0128037807a1282012d4ad004a0bd439f80370572299435283e7057500de26680ed0bc612cc05886a10106127c360800d14be257c8b880af0372090a012c025049609e2012c0370cf60094058869f0d4a4edc15c403f871a090a016d26b0b21002600490a6800b0ae41f382b7076a09448728a328007000c03a842b03ea031c024800500e600b4058800f0966133c36f81f50392025c1808001050e00fc1ad8556807f07d40e4803e805b000c03a81f50392031c02480050d62505401681f500ea072400180c70092001435894150d52193c215808b014902ae04589a680eb07d400180c70092001403a86a90d5a1ac4055825f0816019417f40ab83ea03b42ef84b30c8a1024052c2fb072901d600180ed099a07d40638049000a30ec4c08075014a125412d802d007d029607684b500e607d485d85f31ef6097c2048395072e104c8c8818480eb03b40fa92590aae03644e989090fda1682024c6a3091e0d8c266403f83ea0c040248da6805b10140ff402b80e602c485087010d9d008617f83ef0025005e07384531f5900160fa802d113e000c215800f08a21154002400f80e602c461d94a6800b07d4016800300560014216848d0392448c03a81f50e72227c9cd8537065610b4039800f04462414010840901c606140ba81731eaa0c32007c1f5113e1ce429b832b085a10a447d84c51b5209d4389800f002e145c017c08b02ad003e9cd8021005e0f7c007402f80e600bc06f80ab025d00be9cd8401030a0ebc1c68530805b07d4001802b005a115401e84d3068100b601280b10d021332015c6a3091e19ec0588025896603b2002c1f51e36)))) (q (q (ReplayFast.packedGroup 6 0x50c4af806708e6026413940a980da006c0b380c5149238b44af8893107e02bc05480bf19c502be0368167016e1f749cd824d015e126c01180e10a16065c0308453200102be1e187dd017e10f40bf8101191d003e026806d001a059c05b8093273603940db810b001e071a036c3d707ba3162007c7c512120fac026803d001e06e4354826d01221644525808c8037006c02f806d186602bc69183d7018a0d1c4af889303be20fc06c80df1e3a02fc0b481af021e24243e2800d0b220754228800f0125037e02f80af1a4601b40cf8ae7068e224c00d8c3302a2092c018800b01d60fbc67a91f1060643cc1728bcb0006024a062c2e10899006e02f80af04b2067c6918ae7077e4f5c4af81df0112006a04cc50b01b246dc0d0802f01fe0d5491540898a16024c013c429236e01f40dd84cc803702bc69183bf033e2b9c9eb895f03be03640368853112e20c444a88c1112620fc17083d704b2059c6be85ad0112009c0cd81a7038a000c5e5801b1afa16b4810903b02ba330c1c48098811335f42d680af1a460efc9eb895f03be03640368853112e207417083d704b2059c07a80c520421d6c3a889b912f21f6481a90390f62330c3c3869f0752000c5e58231043a12447248089016d03160578d23077e067c57393d712be096407a806d1afa16b442988971062224c41f83d702ce037c00dc1310036026667a802b822a02fc06281448037077c6be85ad01b2012c00487271986006c0ae814e804f16b4170905f206e03b401581a901be0a0c7549015045a25b411080c5211210747f780990d6e14b401341df836e01b2057c19f015e0134573407180e2051a0eec07b185637e46be419f8142399a0cac12b1a32301c55d82af05c5027e1e9809e82c71a24008407d82a201f42598162818f01540ca4035818e00d2015c0c70055009606380248003031c0004023818e008a010c0c7004105f6063817c8307031c0cf40a3818e028a06ac0c70305024e06380928117031c04580d483b7031c19241d7818e251a0eac0c724d9057e063815e8357031c0d541d3818e13f20e8c0c7011651ba006c0c7001907360638f1e8397031c5ef41c9811637ba0e2c0c70a41070e0638c6a8383031c50a41bf818e37c20dec0c719b102ee06380ba8377031c43341b9811648720d8c08b26d106a60638f78834f031c90a41a58116163a0cec0c70e95066e06387228323031c55b418f818e315a0c5c0c71a0506260638d268303031c61b417b818e33e20bbc0c71b2505d60638c7e82df031c575416d818e2e0a0b5c0c7169d059606383d882c7022c2f44157818e310a0aac0c7162d04f60638ac28273031c5524135818e2bda099c0c7151504c606382fc8257031c35e4129818e34ca018c151006103b60638bdf05fa0592018d0c500150076266828101d900560638031002a0074a4581248077031c018c50b02ee00c2014c08b0866142c2b8817702ae12cc136935d12de37bc014401d818e022c01d801d07de112200ac08b018e4bcc00380d5018e0fc400a4123818e048a016c82b03090046008802c81c7191433b90ba805b022c1f584291c5e1fd43f082fb0f861f4c61d867702dd0046063839d0852017c0398129030a06cc03c84a10022431401681a501c619dc2e84129818e4d74124800b115606443a540b18a163c646de80b10cee081a056c08b015a4a0404641279b7a4caa083c9f321be22543c386e91072041c93240d3811601cc07680d30bd214440e540918116031c3e2812701b201cc02f890924d206145bd80ed01a6435404891d4824f036409493b48013022c06c807300be24249e180b70562002439f895d04c60fda004c42b021600240b6411f81ba15ba08ec61f02d5044e878800a80c30184097410d81ba04c2035c05500d50416039811e80970f9c0254043818e010a07dc3ef035103d6063818a808b031c02240b9818e02e2073c0d90279038e0638f8a81bf031c7bd408d89420232068c0c912a503360708212817b037446740b581ba058a058c0c926d902960638b6e8137031c5834097818e2f6a043c0c7179d01ee0638d7a80eb031c618406f818e2b92036c0c71b11018e06392b680c303742e5405d818e2772028c0dd12e1013e1ed85c68097076421f8389061e03ec5398a528093031c24c404793b6249201fc3510b4e045c1cc8180806f000c5d440359806340c37d8c00805b1534084850f12a900ae42e822b1e9d00a62148197229e22ac947402580da13cc02740238a16038403884ab08f205dc0be8ea680430f04015401f89b648ca00cc0c71a410056050849d0106001c248821f0462005487c8380802b257c2528083000e08c4926812f1f22257c00a8466802f210c7b54015822e046459c82e100d9004e2878154800f00f40464005932e0f5c47f400183ea000c0688649000a001c0008013041a10b444f8537005a000c189865103ea005448e801900ba083a00ac39506724aa451f85e50f09004e0ee812b02190006003800503ea000c0688001072e0e541b3831306d2004c14384430049004e001800d9fd20032003c00503ea000c17f830105420a6c1ab8020800b07d400180d1000a0bfc1808013000e14dc0c2831301d5004e12581f510ea0bdca0a400d81161f82002c03d03ea000c068892f072a00343de8004801b000c32481f5021a) (q (ReplayFast.packedGroup 6 0x862798abc803312bc037400780be001a00bc005008202e2003c00702b2005c011802701ba00644af850b012610a40d091b7005e06140108689083248ac0b9802d80d609ca00cc0190782001c1a38895107200b40ad88971062169c0658146805b008c01380e501fa00640038347112a20e49f6807e804f001c2798019068e22644318895215220e41708a2d0782005c0ac80270bfe403c65881930fca504465d80cb01ca1ba43ad878724ca118c10581be804f001c279801905c228b46be40218d1203640d091b7245602c200cc0070042024c00393230046047c2798d1a802f001c0ac80170032009c48a8195023e06da013c007002e0082011c1b7000d00660038019002e37e4010c4f31a45006600b8c0b2646304200bc00705c228b400b84f303b9005e0038347112a20e40ac8897103a005c0db83cb01ca024c21480b5034206140848e0d12be1e1c0dd85a70faa1b6c9f54017a8da001c00b84f31865005e0038347112a20e456390a90bfe37e429e801700a206da00bc0071bf20b8451684f31855001e003805f0032005c010817714d20602010c5f9218221044928d9d2312055a00cc05f000e06249918128802f005c02f800702b200640b28727010a076c0eb900f001205dc2d680811ece03644af4019800a005c02f8021000e006401184f702ee011404383fd112a20e48548ac708ba04ac3748003037e0c4c6d881b50729008e86085ad01de21046fd89251b3a025a00cc05f000e006400290c1108224946ce816d02a620e444a8a2d1446057c0c580fb0bd5006601081770bfe0df40bd83d3020e506a00bc00500be0084003882f106220e444b8fb1158e13dc0c481770256054c48d8e0f201e0ff40ba808702ca03ec0e9401581b22074461852b0a0a4de40d24009895601c2003c01502b2061400380dd0012005c0b2900f00be00640ab80230082057c0b185ea8047002400b8165201e017c00c8157002a05640c2800701ba4cd42fe81630255006604e82d52089005e02f8015061e05640c283e9073a001c06e80090d12257c2d38017112a20e49f6812b023e006c0ab8019013a0b540318ee280370374008401987124fb409584290d120fa406e815705aa0f2c81080e5026202d4084810d039e0764498850d01c605cc15f87c31df1005e06e83fd00820e2402d401582b206140048017002a04ac9f68839108222544928019088a062c9b78f7d07fa1ba401a818f05821d0c02040198012005404f812a802b005c1ce8159030a001c06e8009078210a400a941b112e20c440e801912be142c09d80cd005e2b841d04019a5e22674072878702110056003811f0029005e00380dd001205948078017085200542d4889510f24604124401780120594807812b27da20e444a8a23002b017c0c54007809200f40ac8185002a006400b92f3000e036c0918f18803305640c28015086a00b400bc3f10366022c13640158a16005401784de802b038401d4009801212bc00c40098012047c00b4009825613a400c40058142399c050931f009a00244af801b000a476c4239109108a045c2d3861f029613cc00a8a1f0312141c26a9056803700240028167003612bc04980bd130e04b403c401b92be00142578093003603f2004c0050012008c05140098012009c4848729007a01340a88005014e059c25780930122110406984ad031a043c08e4027804e013401b4009804e01340028167095e024c0048037832200dc072808e806f001430f918d108e20c408a813f009e033c1e88188805705447d9402982a23bf4005402789e60012011c0e102a2034425a8023085246dc0d0819702021334a5a81c88047017c28580e102a200ec0be80288037039408b85a7003600f46ed8ec9108e032c0a0401b807a03047644015802a005e02f8128802b05449eb872f089a147400a839b02ca030c0b881bd00be057c8628156802b045c00b9480800b028498f8151000a006c3ee802300ea00649fb928d0a3a0f5c9f388950256257c03d90a90a160384007817d00520052011c093263e001400d87dd005600dc2858027004500de015803700360014604895f0b4e010c64c91010f2200fc23c80e501f9010e9ae931e8057001401b8c0905b2006c1e687dd0086059c2398d1b22ba1e3c0888919123e2ea4464881d009600ac4af861d022e26740d1930b19aa430c64c402b8036001460483cd1a36457448f88c3106217dc239802b193205840798949036e1ec40a1850501b203c4032404b816e04c46c680ed034e3cc2015c01b000a30241e68d1b22ba247c4188919107e4c7c0888ba908e6012c0158cd4806f4c7c0a880050036059c1eb83c305c250e49898895215200dc0a48c2b00ba257c96c938d0b82259c0878115197631cc676830f069900de0db800f8fba10a406e800f0202092405d84cc801f037421480b50aa638343c386e923490016002816705090016026800f003600641eb93e700f600149ae800a800b00641eb801b27ce01ec1e18997112620fc50f895f0a1603840b381c1000a02fc08781210379003e0a8801b009a003c125803100160fbc8f8803707ae0314716895f089e174c1eb93e71ab2338c08d81150f0e0a7a01bc1510496002c8f88093022600da007c04d02ce02dc036800f0152363466a8115017e211c418818701264e6c07292f12762) (ReplayFast.packedGroup 5 0x17c44a90a90016003c008800c801f001427d82e103060f545b38b2d05921d6c6e4400b8016000c00081b700be0d1c44a90a901260036002800f006900260018001036e017c0a880c90a1600243e2890901f21aa40d8819d00160222004c001000606dc06e805f012601848db8179067a0412001c05f000a001c099800126ba0014006812b02da001c099800102ca00240d583fd112a42a400780050005002600287912736002c07281c302060db400486e926a90036002816d000e04cc94685fb02aa00340b2800b0f22070c0e690da801b0014000800726ba04ca000c005000e017c01084f7000200340118015026605b4095802702a24f9c946830f039a351c0aa4015800a0d1c44a90a91b3a13ec5b3400d800a000401084f700be16bc1c580050b5a00342fa801702da2cdc170834701e600540db4017935a367402381648003001402f8021000216bc25c84f700460036002800d02da26b40b2400d800a16b41708347033206dc44a889710d221e446090a9106220746ce87d912f62cdc35a86b701e614b44c683bd0652051c1838309069600cc03488a11152202c4068819012a4672000c005004213dc02f800700022a345418133008e3672000c00102a20ccc9cd80f7007a005c085800d0052044c1f78477003e07440748127015500a6002800700be008427b802709e6035409b8b70803f00a4032400d82164e6c07b8333061e00c4015824f1c4a06b434d800d033a388c34f80c70555005e0028021002d0006002802109ee017c00380010b322a34541840f02650006002802109ee017c0038001004e007c01190c9006b13cc5b84023800a008406a401f800a2d1c59c840f1615000600280210002005e0db8003895e0292000c00500be008427b85ad007a000c000802b003e0e2401180172875008e8b981d90262392200fc005004213dc02f809b15f22bf42078b08802f00ac1c4814d259a1a6c22f807c80070c3c199807300560fac01a800300aa4ad41c48017259a1a143e291d8802f087c46681d903e6072c8bf400387d600ac187815100e6008c0018735071210fc0e7837f04224a4c3de87c5224a02b427f40038692015c02c805300ee0aac00b87bd2066400c7948003003d00d68cd8a590106015c21f4027800a05b40b590c90321008e09881cf00710086059800700421664011805f000e04f40b7813505aa385c3c640218042017c00380b302a6009c0b7813527ce26b486483d502ca06448628138804f001c0598023804613cc56f402380420d1c44a90a91b3a017c059800709e62b9a010c0b3000e008409e40158206105c44b8143118e043c988801512bd))) (q (ReplayFast.packedGroup 2 0xc0008005012605cc003800912be169c06e8f91023206442798ab2801310a406e815301a246dc0d0922b001205cc0bc80e713021332004c50b005e00b44d54005800e06dc00c4003800a03540c2800126ba000400181b701ba00244af85a700160e4409780251f21002e4af85a700060d1c00081b701ba) (q (ReplayFast.packedGroup 1 0x7404640078002001406e8003012610a400480071356002c06b80128017512470e8124800f000400180050126002421480dd000e0e540d99398800f) (ReplayFast.packedGroup 0 0xa1000602cc04980010006001c344805f000a006c0d9842901ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36346 : (runProg 6 (evenMask 217) (s36346,get4 s36346 0) p36346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h64 h70 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u127 Z3300 127) 128),(R Z7567 u28 28),(R u1 Z3 1)⟩,⟨Z999,(R Z4524 u103 103),Z999,Z999⟩,⟨(R u80 Z1638 80),Z5450,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3572,Z7761,(R Z191 u76 76)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5061,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1833,Z5570,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6822,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3821,Z504,Z504⟩,⟨(R Z1253 u72 72),Z5199,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5700,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2763,(R Z7057 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u80 Z813 80),Z4254,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨Z2231,(R Z5824 u103 103),Z2231,Z2231⟩,⟨(R u113 Z2934 113),(R Z7321 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,(R Z7636 u28 28),(R u65 Z34 65)⟩,⟨Z1026,Z4564,Z1026,Z1026⟩,⟨Z1734,Z5474,Z1734,Z1734⟩,⟨(R u109 Z2409 109),(R Z6521 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3632,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨(R Z1865 u104 104),Z5606,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,⟨Z1327,(R Z5227 u103 103),Z1327,Z1327⟩,⟨Z2152,(R Z5728 u103 103),Z2152,Z2152⟩,⟨Z2783,(R Z7096 u28 28),Z2783,Z2783⟩⟩,⟨⟨Z905,Z4330,Z905,Z905⟩,⟨(R u29 Z1472 29),Z5348,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2249 12),Z5962,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,Z7383,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3458,Z7674,(R Z87 u70 70)⟩,⟨(R u29 Z1044 29),Z4607,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z6734,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3708,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨(R u40 Z1940 40),(R Z5628 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2660,(R (R Z6890 u28 28) u70 70),Z2660,Z2660⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4159 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1355 u94 94),Z5252,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2177,(R Z5763 u103 103),Z2177,Z2177⟩,⟨(R u127 Z2818 127),Z7155,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z933,(R Z4390 u103 103),Z933,Z933⟩,⟨(R u29 Z1503 29),Z5386,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),(R (R Z6058 u28 28) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3042 127),Z7508,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7714 u28 28),(R u65 Z128 65)⟩,⟨Z1108,Z4659,Z1108,Z1108⟩,⟨(R Z1817 u103 103),Z5546,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6794,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u8 Z1221 8),(R Z5166 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2003,Z5670,Z2003,Z2003⟩,⟨(R u113 Z2719 113),(R (R Z6971 u28 28) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4219,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1391,Z5279,Z1391,Z1391⟩,⟨Z2208,(R Z5794 u103 103),Z2208,Z2208⟩,⟨(R u40 Z2859 40),(R Z7241 u28 28),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z971,Z4447,Z971,Z971⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z7529,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R Z3316 u124 124) 128),(R Z7581 u28 28),(R u65 Z21 65)⟩,⟨Z1008,Z4533,Z1008,Z1008⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5456 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2361 109),(R Z6450 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z218,Z3579,Z7818,Z218⟩,⟨Z1158,Z5068,Z1158,Z1158⟩,⟨(R u40 Z1837 40),Z5579,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2574,(R Z6830 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R Z508 u76 76),Z3854,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1261 29),Z5206,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2096 45),Z5712,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2770,Z7066,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4280,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨Z2235,(R Z5833 u103 103),Z2235,Z2235⟩,⟨(R u60 Z2947 60),Z7337,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R Z7640 u28 28),(R u1 Z39 1)⟩,⟨Z1031,Z4575,Z1031,Z1031⟩,⟨Z1749,Z5479,Z1749,Z1749⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3641,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1184,Z5118,Z1184,Z1184⟩,⟨(R Z1869 u104 104),Z5612,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2613 113),Z6864,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,⟨(R Z1333 u28 28),Z5233,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2158,Z5736,Z2158,Z2158⟩,⟨Z2787,Z7111,Z2787,Z2787⟩⟩,⟨⟨Z920,(R Z4338 u103 103),Z920,Z920⟩,⟨(R u29 Z1476 29),(R Z5365 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2254 60),(R Z5986 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2994 u124 124),Z7494,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R Z7688 u28 28),(R u1 Z100 1)⟩,⟨Z1065,(R Z4627 u103 103),Z1065,Z1065⟩,⟨Z1786,(R Z5513 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2508 113),Z6741,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3716,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1206,(R Z5149 u103 103),Z1206,Z1206⟩,⟨(R Z1971 u104 104),Z5638,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2670,(R Z6925 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨Z2181,Z5769,Z2181,Z2181⟩,⟨(R u127 Z2831 127),Z7176,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z944,Z4401,Z944,Z944⟩,⟨(R u29 Z1507 29),(R Z5393 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2301 45),(R Z6074 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3049 u124 124),(R Z7513 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3528,(R Z7719 u28 28),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1117,Z4686,Z1117,Z1117⟩,⟨Z1821,Z5552,Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6799,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3773,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1231,Z5173,Z1231,Z1231⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5676,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2734,(R (R Z6983 u28 28) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z745 u16 16),(R Z4224 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1395,(R Z5285 u103 103),Z1395,Z1395⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨(R u128 Z2871 128),Z7278,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z981,Z4470,Z981,Z981⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6210,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u128 Z3195 128),Z7536,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z7585 u28 28),(R u65 Z25 65)⟩,⟨Z1018,Z4538,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2365 109),Z6466,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3613,Z7824,(R Z244 u70 70)⟩,⟨Z1169,Z5079,Z1169,Z1169⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R Z6835 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3861,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2775,Z7085,Z2775,Z2775⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4295,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5329,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2239,Z5845,Z2239,Z2239⟩,⟨(R u60 Z2959 60),(R Z7346 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z7649,(R u1 Z44 1)⟩,⟨Z1035,Z4596,Z1035,Z1035⟩,⟨Z1753,(R Z5484 u103 103),Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),Z6654,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3649,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,Z5129,Z1193,Z1193⟩,⟨Z1894,Z5618,Z1894,Z1894⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4138,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2164,Z5745,Z2164,Z2164⟩,⟨Z2803,Z7115,Z2803,Z2803⟩⟩,⟨⟨Z924,Z4349,Z924,Z924⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6014,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,Z7498,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z7694 u28 28),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z4632 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6753 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3733,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1212,Z5155,Z1212,Z1212⟩,⟨(R Z1975 u70 70),Z5648,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2677,(R Z6949 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4183,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1381 u28 28),Z5268,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2185,Z5775,Z2185,Z2185⟩,⟨(R u40 Z2843 40),Z7205,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z958,Z4414,Z958,Z958⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨(R u45 Z2308 45),(R Z6090 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u60 Z3066 60),(R Z7518 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3540,(R Z7725 u28 28),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1122,Z4696,Z1122,Z1122⟩,⟨(R u40 Z1825 40),Z5557,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2530 49),(R Z6807 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3795,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1238,Z5179,Z1238,Z1238⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z5682 u103 103),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2745,(R (R Z6989 u28 28) u70 70),Z2745,Z2745⟩⟩,⟨⟨Z750,Z4231,Z750,Z750⟩,⟨Z1402,(R Z5290 u103 103),Z1402,Z1402⟩,⟨Z2219,Z5807,Z2219,Z2219⟩,⟨Z2879,(R Z7309 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z986,Z4495,Z986,Z986⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5434,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2332 45),Z6354,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7548,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,Z7618,(R u65 Z29 65)⟩,⟨Z1022,Z4553,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),Z6482,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z258 8),Z3617,Z7835,(R u8 Z258 8)⟩,⟨Z1173,Z5093,Z1173,Z1173⟩,⟨Z1858,(R Z5600 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6841,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3873,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1299 93),Z5223,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z2779,Z7091,Z2779,Z2779⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),Z5336,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z5858,Z2243,Z2243⟩,⟨Z2978,Z7353,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7669,(R u65 Z65 65)⟩,⟨Z1039,Z4601,Z1039,Z1039⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨(R u49 Z2491 49),(R (R Z6720 u28 28) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3684,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1197,Z5138,Z1197,Z1197⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨(R u60 Z2645 60),Z6875,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4147,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1348,Z5247,Z1348,Z1348⟩,⟨Z2172,Z5756,Z2172,Z2172⟩,⟨(R Z2811 u63 63),(R Z7125 u28 28),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z929,Z4354,Z929,Z929⟩,⟨(R u93 Z1496 93),(R Z5382 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,(R Z6046 u70 70),Z2279,Z2279⟩,⟨(R Z3025 u63 63),Z7503,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R Z7702 u28 28),(R u65 Z118 65)⟩,⟨Z1095,(R Z4644 u103 103),Z1095,Z1095⟩,⟨(R Z1812 u103 103),(R Z5534 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6772,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1217 8),Z5160,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u40 Z1983 40),Z5659,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2682 49),(R Z6954 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z671,Z4202,Z671,Z671⟩,⟨(R Z1385 u28 28),Z5272,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2189,(R Z5789 u103 103),Z2189,Z2189⟩,⟨(R u40 Z2850 40),(R Z7227 u28 28),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z967,Z4433,Z967,Z967⟩,⟨(R u29 Z1564 29),Z5410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7524,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z183,Z3564,Z7739,Z183⟩,⟨(R (R Z1142 u70 70) u94 94),Z4704,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u40 Z1829 40),(R Z5562 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2551 113),Z6813,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨(R Z1248 u72 72),Z5193,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5689,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2752,(R Z7029 u70 70),Z2752,Z2752⟩⟩,⟨⟨(R u80 Z759 80),Z4239,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1406,Z5296,Z1406,Z1406⟩,⟨Z2224,(R Z5818 u103 103),Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z992,Z4518,Z992,Z992⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5441,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7553,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3304 128),Z7571,(R u1 Z18 1)⟩,⟨Z1001,Z4526,Z1001,Z1001⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5452,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3574,Z7776,(R (R Z192 u72 72) u76 76)⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1254,(R Z5200 u103 103),Z1254,Z1254⟩,⟨(R u40 Z2051 40),Z5703,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2764,Z7059,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z819 80),Z4270,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1411,Z5308,Z1411,Z1411⟩,⟨Z2232,(R Z5826 u103 103),Z2232,Z2232⟩,⟨(R u113 Z2939 113),(R Z7332 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R Z7637 u28 28),Z35⟩,⟨Z1028,Z4568,Z1028,Z1028⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6534,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨(R Z1866 u104 104),Z5608,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2604 113),Z6851,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z3878,Z555,Z555⟩,⟨(R Z1328 u28 28),Z5229,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2154,(R Z5730 u103 103),Z2154,Z2154⟩,⟨Z2784,Z7101,Z2784,Z2784⟩⟩,⟨⟨Z906,Z4333,Z906,Z906⟩,⟨(R u29 Z1473 29),Z5350,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),Z5974,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2991,Z7489,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z7678,(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4616,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3710,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1203,Z5144,Z1203,Z1203⟩,⟨Z1943,(R Z5630 u103 103),Z1943,Z1943⟩,⟨Z2664,(R Z6903 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4163,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1356 u94 94),Z5253,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2178,(R Z5764 u103 103),Z2178,Z2178⟩,⟨Z2820,Z7156,Z2820,Z2820⟩⟩,⟨⟨Z934,(R Z4391 u103 103),Z934,Z934⟩,⟨(R u29 Z1504 29),Z5388,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),(R (R Z6059 u28 28) u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 Z3043 127),Z7509,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R Z7715 u28 28),(R u65 Z129 65)⟩,⟨Z1111,Z4675,Z1111,Z1111⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨Z2522,(R Z6795 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z455,Z3764,Z455,Z455⟩,⟨Z1223,(R Z5167 u103 103),Z1223,Z1223⟩,⟨(R u40 Z2031 40),(R Z5672 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2720 113),(R Z6975 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4220,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1392,Z5280,Z1392,Z1392⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨Z2867,(R Z7245 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z972,Z4450,Z972,Z972⟩,⟨(R u93 Z1582 93),Z5422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z7532,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z7582 u28 28),(R u65 Z22 65)⟩,⟨(R Z1015 u28 28),Z4534,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5457,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2362 109),(R Z6451 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z7819,(R u65 Z232 65)⟩,⟨Z1160,Z5069,Z1160,Z1160⟩,⟨Z1838,Z5582,Z1838,Z1838⟩,⟨Z2575,(R Z6832 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R Z509 u76 76),Z3855,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1266 29),Z5210,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2110 109),Z5713,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2772,Z7082,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4282 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1444,Z5322,Z1444,Z1444⟩,⟨Z2236,Z5838,Z2236,Z2236⟩,⟨(R u60 Z2949 60),Z7338,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3403,(R Z7641 u28 28),(R u1 Z40 1)⟩,⟨Z1032,(R Z4589 u103 103),Z1032,Z1032⟩,⟨Z1750,(R Z5481 u103 103),Z1750,Z1750⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6554,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z320,Z3642,Z320,Z320⟩,⟨Z1186,Z5122,Z1186,Z1186⟩,⟨(R Z1870 u104 104),Z5613,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2614 113),Z6865,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4126,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1335,Z5237,Z1335,Z1335⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨Z2791,Z7112,Z2791,Z2791⟩⟩,⟨⟨Z921,(R Z4340 u103 103),Z921,Z921⟩,⟨(R u29 Z1477 29),Z5366,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2255 12),Z5990,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2995 u124 124),Z7495,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R Z7690 u28 28),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z4628 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨(R u113 Z2509 113),Z6742,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3718,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u8 Z1207 8),Z5150,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5639,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2673,(R Z6946 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1374,(R Z5260 u103 103),Z1374,Z1374⟩,⟨Z2182,Z5770,Z2182,Z2182⟩,⟨(R Z2836 u103 103),(R Z7177 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z953,Z4402,Z953,Z953⟩,⟨(R u29 Z1508 29),(R Z5395 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),(R Z6078 u70 70),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3054 60),(R Z7515 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3531,(R Z7720 u28 28),(R u12 Z149 12)⟩,⟨Z1118,Z4687,Z1118,Z1118⟩,⟨Z1822,Z5553,Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z6800,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3774,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1232,Z5174,Z1232,Z1232⟩,⟨(R u40 Z2035 40),Z5678,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2736,(R (R Z6985 u28 28) u70 70),Z2736,Z2736⟩⟩,⟨⟨(R Z746 u16 16),Z4226,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1396,(R Z5286 u103 103),Z1396,Z1396⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨Z2873,Z7285,Z2873,Z2873⟩⟩,⟨⟨Z983,(R Z4482 u103 103),Z983,Z983⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5426,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2329,Z6218,Z2329,Z2329⟩,⟨(R (R Z3209 u94 94) u125 125),Z7537,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7612,(R u65 Z26 65)⟩,⟨Z1019,Z4539,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2382,Z6470,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z249 8),Z3614,Z7825,(R u8 Z249 8)⟩,⟨Z1170,(R Z5080 u103 103),Z1170,Z1170⟩,⟨Z1852,Z5594,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R Z6836 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3864,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2776,Z7086,Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4296,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5332 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u60 Z2960 60),(R Z7347 u28 28),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7653,(R u1 Z45 1)⟩,⟨Z1036,Z4597,Z1036,Z1036⟩,⟨Z1755,(R Z5486 u103 103),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6658,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3651,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1194,(R Z5130 u103 103),Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z5619,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6870,Z2628,Z2628⟩⟩,⟨⟨(R Z563 u76 76),Z4139,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨Z2166,Z5748,Z2166,Z2166⟩,⟨Z2806,(R Z7119 u28 28),Z2806,Z2806⟩⟩,⟨⟨Z925,Z4350,Z925,Z925⟩,⟨(R u93 Z1491 93),Z5373,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2269,(R Z6030 u70 70),Z2269,Z2269⟩,⟨(R u60 Z3002 60),Z7499,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7698 u28 28),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4635 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,(R Z5524 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1213 8),(R Z5157 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5653,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R Z2678 u124 124),(R Z6950 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4190,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1382 u28 28),(R Z5269 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2186,Z5779,Z2186,Z2186⟩,⟨Z2844,Z7206,Z2844,Z2844⟩⟩,⟨⟨Z959,Z4422,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5403,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2312 45),Z6113,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7519 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3542,(R Z7730 u28 28),(R u8 Z160 8)⟩,⟨Z1125,Z4701,Z1125,Z1125⟩,⟨Z1826,(R Z5559 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6808,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3797,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1240,Z5183,Z1240,Z1240⟩,⟨(R u40 (R u8 Z2040 8) 40),(R Z5683 u103 103),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2748,(R Z7019 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u80 Z755 80),Z4234,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u128 Z2881 128),Z7310,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z988,Z4498,Z988,Z988⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R u45 Z2333 45),Z6362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7549,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3331,Z7625,(R u65 Z30 65)⟩,⟨Z1023,Z4556,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2393 45),Z6486,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3618,Z7844,(R u8 Z259 8)⟩,⟨Z1175,(R Z5094 u103 103),Z1175,Z1175⟩,⟨Z1859,Z5601,Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6842,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,⟨Z1304,Z5224,Z1304,Z1304⟩,⟨Z2145,(R Z5725 u103 103),Z2145,Z2145⟩,⟨Z2780,Z7092,Z2780,Z2780⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),Z5341,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2245 60),Z5864,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2979,Z7355,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z7670,(R u65 Z69 65)⟩,⟨Z1040,Z4602,Z1040,Z1040⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨(R u49 Z2493 49),(R Z6724 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3689,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1198,Z5139,Z1198,Z1198⟩,⟨(R u40 Z1936 40),(R Z5625 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u60 Z2646 60),Z6876,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4150,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1349,Z5249,Z1349,Z1349⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨(R Z2812 u63 63),Z7132,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z930,Z4362,Z930,Z930⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5383,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6050 u70 70),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3037 127),Z7505,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R Z7703 u28 28),(R u65 Z125 65)⟩,⟨Z1101,Z4651,Z1101,Z1101⟩,⟨(R Z1813 u103 103),Z5537,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6773,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1218 8),Z5161,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 Z1984 40),(R Z5664 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2708 113),(R Z6955 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4206,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1388,Z5273,Z1388,Z1388⟩,⟨Z2197,(R Z5790 u103 103),Z2197,Z2197⟩,⟨(R u40 Z2852 40),Z7231,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z968,Z4435,Z968,Z968⟩,⟨(R u29 Z1565 29),Z5413,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z6122,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7525,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3566,Z7748,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1143 u94 94),Z4715,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 Z1830 40),(R Z5564 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2552 113),(R Z6818 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3816,Z495,Z495⟩,⟨(R Z1250 u72 72),Z5194,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5693,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2754,Z7039,Z2754,Z2754⟩⟩,⟨⟨Z776,Z4245,Z776,Z776⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨Z2225,(R Z5819 u103 103),Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z7316,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z993,Z4519,Z993,Z993⟩,⟨(R (R Z1630 u16 16) u64 64),Z5444,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z6402,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7559,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3305 128),Z7572,(R u65 Z19 65)⟩,⟨Z1002,Z4527,Z1002,Z1002⟩,⟨(R u80 Z1649 80),Z5454,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3575,Z7779,(R (R Z193 u72 72) u76 76)⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨(R u40 Z1835 40),Z5573,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3825,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1255 29),Z5203,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2768,Z7061,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4274,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1412,Z5313,Z1412,Z1412⟩,⟨Z2233,(R Z5828 u103 103),Z2233,Z2233⟩,⟨(R Z2942 u125 125),Z7334,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7638 u28 28),(R u1 Z36 1)⟩,⟨Z1029,Z4571,Z1029,Z1029⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z6542,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3635,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨(R Z1867 u104 104),(R Z5609 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2605 113),Z6852,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,⟨(R Z1329 u28 28),Z5230,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2156,Z5733,Z2156,Z2156⟩,⟨Z2785,(R Z7107 u28 28),Z2785,Z2785⟩⟩,⟨⟨Z907,Z4334,Z907,Z907⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),Z5978,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2992,(R Z7490 u28 28),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,Z7679,(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),(R Z4623 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1782,Z5511,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6736,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3713,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u8 Z1204 8),Z5146,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1956,Z5633,Z1956,Z1956⟩,⟨Z2666,(R (R Z6906 u28 28) u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4169,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1358 u94 94),Z5254,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,(R Z5766 u103 103),Z2179,Z2179⟩,⟨(R u127 Z2822 127),Z7158,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z936,Z4394,Z936,Z936⟩,⟨(R u29 Z1505 29),(R Z5390 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),(R Z6062 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 Z3044 127),Z7510,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R Z7716 u28 28),(R u65 Z130 65)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R u40 Z1819 40),Z5549,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2523 49),Z6796,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,⟨Z1228,(R Z5168 u103 103),Z1228,Z1228⟩,⟨(R u40 Z2032 40),Z5674,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2726 113),(R Z6980 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4222 u103 103),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1393,Z5281,Z1393,Z1393⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R u128 Z2868 128),(R Z7246 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z979,Z4451,Z979,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5423 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),Z7533,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R Z7583 u28 28),(R u65 Z23 65)⟩,⟨Z1016,Z4535,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),Z6454,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z7820,(R u65 Z233 65)⟩,⟨Z1161,Z5071,Z1161,Z1161⟩,⟨Z1846,Z5589,Z1846,Z1846⟩,⟨(R u49 Z2576 49),(R Z6833 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3859,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1267 29),Z5212,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z5715,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z7083,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4287,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1450,Z5323,Z1450,Z1450⟩,⟨Z2237,Z5839,Z2237,Z2237⟩,⟨(R u60 Z2957 60),Z7339,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7645,(R u1 Z41 1)⟩,⟨Z1033,(R Z4591 u103 103),Z1033,Z1033⟩,⟨Z1751,(R Z5482 u103 103),Z1751,Z1751⟩,⟨Z2435,Z6574,Z2435,Z2435⟩⟩,⟨⟨Z340,Z3644,Z340,Z340⟩,⟨Z1187,Z5123,Z1187,Z1187⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6866,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4130,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1336,Z5238,Z1336,Z1336⟩,⟨Z2160,Z5739,Z2160,Z2160⟩,⟨Z2794,Z7113,Z2794,Z2794⟩⟩,⟨⟨Z922,Z4342,Z922,Z922⟩,⟨(R u29 Z1483 29),Z5368,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6006,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2996 u124 124),Z7496,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R Z7691 u28 28),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z4630 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6743,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3719,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u8 Z1209 8),Z5152,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5643,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z2675 u124 124),(R Z6947 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4175,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2183,Z5772,Z2183,Z2183⟩,⟨Z2840,Z7203,Z2840,Z2840⟩⟩,⟨⟨Z954,Z4403,Z954,Z954⟩,⟨(R u29 Z1509 29),Z5398,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2304 45),(R Z6082 u70 70),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3055 60),(R Z7516 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z157,Z3536,(R Z7721 u28 28),Z157⟩,⟨Z1119,Z4694,Z1119,Z1119⟩,⟨(R u40 Z1823 40),Z5554,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3793,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1234,Z5176,Z1234,Z1234⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z5680 u103 103),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2738,(R (R Z6986 u28 28) u70 70),Z2738,Z2738⟩⟩,⟨⟨(R Z747 u16 16),Z4227,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1400,(R Z5287 u103 103),Z1400,Z1400⟩,⟨Z2217,Z5803,Z2217,Z2217⟩,⟨(R u128 Z2875 128),Z7307,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z984,(R Z4483 u103 103),Z984,Z984⟩,⟨(R u93 Z1593 93),Z5427,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2330 45),Z6246,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7546,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,Z7613,(R u65 Z27 65)⟩,⟨Z1020,Z4546,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),Z6474,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3615,Z7827,(R u8 Z250 8)⟩,⟨Z1171,Z5083,Z1171,Z1171⟩,⟨Z1853,Z5598,Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R Z6837 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3866,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5720,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2777,Z7088,Z2777,Z2777⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4306,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5333,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨(R u60 Z2962 60),(R Z7350 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,Z7667,(R u65 Z63 65)⟩,⟨Z1037,Z4599,Z1037,Z1037⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6713 u70 70),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3668,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1195,Z5133,Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2633 60),Z6871,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,⟨Z1343,Z5243,Z1343,Z1343⟩,⟨Z2170,(R Z5753 u103 103),Z2170,Z2170⟩,⟨(R Z2809 u63 63),(R Z7121 u28 28),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z926,Z4351,Z926,Z926⟩,⟨(R u93 Z1493 93),Z5377,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2270,(R Z6034 u70 70),Z2270,Z2270⟩,⟨(R u60 Z3007 60),(R Z7501 u28 28),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z7699 u28 28),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R Z4636 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1801,Z5527,Z1801,Z1801⟩,⟨(R u113 Z2514 113),Z6767,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3737,Z429,Z429⟩,⟨(R u8 Z1215 8),Z5158,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u40 Z1978 40),(R Z5655 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2679 u124 124),(R Z6952 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1383 u28 28),Z5270,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨(R u40 Z2846 40),Z7211,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z960,Z4426,Z960,Z960⟩,⟨(R u29 Z1555 29),Z5404,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z6114,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7520 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3547,Z7734,(R u12 Z161 12)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨Z1827,(R Z5560 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6811,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨Z1242,Z5185,Z1242,Z1242⟩,⟨(R u40 Z2041 40),(R Z5685 u103 103),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2749,(R Z7020 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u80 Z756 80),Z4235,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1404,Z5293,Z1404,Z1404⟩,⟨Z2222,Z5812,Z2222,Z2222⟩,⟨(R u128 Z2884 128),Z7311,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨(R (R Z1627 u16 16) u28 28),Z5438,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7550,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3333,(R Z7633 u28 28),(R u65 Z31 65)⟩,⟨Z1024,(R Z4559 u103 103),Z1024,Z1024⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R Z6510 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3619,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1177,Z5097,Z1177,Z1177⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6843,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨Z1307,Z5225,Z1307,Z1307⟩,⟨Z2150,(R Z5726 u103 103),Z2150,Z2150⟩,⟨Z2781,Z7093,Z2781,Z2781⟩⟩,⟨⟨Z883,Z4322,Z883,Z883⟩,⟨(R u29 Z1470 29),Z5345,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2246 12),(R Z5954 u70 70),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,Z7360,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,Z7671,(R u65 Z70 65)⟩,⟨Z1041,Z4603,Z1041,Z1041⟩,⟨Z1762,Z5495,Z1762,Z1762⟩,⟨(R u49 Z2495 49),(R Z6725 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3690,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1199,(R Z5140 u103 103),Z1199,Z1199⟩,⟨(R u40 Z1937 40),(R Z5626 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u60 Z2648 60),(R Z6887 u70 70),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4154,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1353,(R Z5250 u103 103),Z1353,Z1353⟩,⟨Z2175,(R Z5761 u103 103),Z2175,Z2175⟩,⟨(R u127 Z2815 127),Z7138,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z931,Z4378,Z931,Z931⟩,⟨(R u29 Z1501 29),Z5384,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6054 u70 70),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3038 127),Z7506,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z7712 u28 28),(R u65 Z126 65)⟩,⟨Z1102,Z4655,Z1102,Z1102⟩,⟨(R Z1814 u103 103),Z5538,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1219,Z5163,Z1219,Z1219⟩,⟨(R u40 Z1987 40),Z5667,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2713 113),(R Z6957 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4210,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1389,Z5275,Z1389,Z1389⟩,⟨Z2198,(R Z5791 u103 103),Z2198,Z2198⟩,⟨Z2853,Z7235,Z2853,Z2853⟩⟩,⟨⟨Z969,Z4436,Z969,Z969⟩,⟨(R u29 Z1567 29),Z5418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),(R Z6125 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3569,Z7752,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5057,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u40 Z1831 40),Z5567,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2553 113),Z6819,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z502,Z3817,Z502,Z502⟩,⟨(R Z1251 u72 72),Z5197,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5694,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2755,Z7054,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z806 80),Z4246,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1408,Z5299,Z1408,Z1408⟩,⟨Z2229,(R Z5821 u103 103),Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z7318,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z995,(R Z4522 u103 103),Z995,Z995⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5445,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6406 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7561,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3306 128),(R Z7579 u28 28),(R u65 Z20 65)⟩,⟨Z1005,Z4531,Z1005,Z1005⟩,⟨(R u128 Z1650 128),Z5455,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2360 109),(R Z6449 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,Z7789,(R u1 Z195 1)⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨(R u40 Z1836 40),Z5577,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2558 113),(R Z6829 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3830,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1260 29),Z5204,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),(R Z5709 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z7065,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4277,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1440,Z5316,Z1440,Z1440⟩,⟨Z2234,(R Z5830 u103 103),Z2234,Z2234⟩,⟨Z2946,Z7336,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3361,(R Z7639 u28 28),(R u1 Z38 1)⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨Z1737,Z5477,Z1737,Z1737⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6546,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z309 8),Z3639,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1183,Z5117,Z1183,Z1183⟩,⟨Z1868,Z5610,Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z6863,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,⟨(R Z1330 u28 28),Z5231,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2157,Z5734,Z2157,Z2157⟩,⟨Z2786,Z7109,Z2786,Z2786⟩⟩,⟨⟨Z908,Z4336,Z908,Z908⟩,⟨(R u29 Z1475 29),Z5364,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5982,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z2993 u124 124),Z7491,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7680,(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),(R Z4624 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1783,Z5512,Z1783,Z1783⟩,⟨(R u113 Z2507 113),(R Z6737 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3715,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1205,Z5148,Z1205,Z1205⟩,⟨Z1967,Z5634,Z1967,Z1967⟩,⟨Z2667,(R (R Z6921 u28 28) u70 70),Z2667,Z2667⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4170,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1359 u94 94),Z5256,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u127 Z2828 127),Z7165,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z941,Z4395,Z941,Z941⟩,⟨(R u29 Z1506 29),(R Z5392 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2300 45),(R Z6066 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3045,(R Z7512 u28 28),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3527,(R Z7718 u28 28),Z141⟩,⟨Z1116,Z4679,Z1116,Z1116⟩,⟨Z1820,(R Z5551 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6797,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3769,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1229,(R Z5170 u103 103),Z1229,Z1229⟩,⟨(R u40 Z2033 40),Z5675,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2731 u125 125),(R (R Z6982 u28 28) u70 70),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z724,(R Z4223 u103 103),Z724,Z724⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨Z2211,Z5798,Z2211,Z2211⟩,⟨Z2870,Z7275,Z2870,Z2870⟩⟩,⟨⟨Z980,Z4452,Z980,Z980⟩,⟨(R u93 Z1590 93),Z5424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7535,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R Z7584 u28 28),(R u65 Z24 65)⟩,⟨Z1017,Z4536,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3596,Z7823,(R u65 Z239 65)⟩,⟨Z1167,Z5077,Z1167,Z1167⟩,⟨Z1847,(R Z5590 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z6834 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5717 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2774,(R Z7084 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4294,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1460 u76 76),Z5325,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨(R u60 Z2958 60),(R Z7344 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7646,(R u1 Z42 1)⟩,⟨Z1034,(R Z4592 u103 103),Z1034,Z1034⟩,⟨Z1752,(R Z5483 u103 103),Z1752,Z1752⟩,⟨(R u40 Z2440 40),Z6582,(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨Z343,Z3645,Z343,Z343⟩,⟨Z1190,Z5128,Z1190,Z1190⟩,⟨(R u45 Z1873 45),(R Z5617 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6867,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4132,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1337,Z5240,Z1337,Z1337⟩,⟨Z2162,Z5743,Z2162,Z2162⟩,⟨Z2797,Z7114,Z2797,Z2797⟩⟩,⟨⟨Z923,Z4343,Z923,Z923⟩,⟨(R u93 Z1489 93),Z5369,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6010,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2998 u124 124),Z7497,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z7692 u28 28),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z4631 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1791,Z5517,Z1791,Z1791⟩,⟨(R u113 Z2511 113),Z6752,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3724,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u8 Z1211 8),Z5153,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5645,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2676 u124 124),(R (R Z6948 u28 28) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4182,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1380,Z5264,Z1380,Z1380⟩,⟨Z2184,Z5774,Z2184,Z2184⟩,⟨Z2841,(R Z7204 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z957,Z4404,Z957,Z957⟩,⟨(R u29 Z1510 29),Z5399,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2305 45),(R Z6086 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3060 60),(R Z7517 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3538,(R Z7723 u28 28),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1121,Z4695,Z1121,Z1121⟩,⟨(R u40 Z1824 40),Z5555,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2529 49),Z6806,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3794,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1236,Z5178,Z1236,Z1236⟩,⟨(R u40 Z2038 40),(R Z5681 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2743,(R (R Z6987 u28 28) u70 70),Z2743,Z2743⟩⟩,⟨⟨(R Z748 u16 16),Z4230,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1401,(R Z5288 u103 103),Z1401,Z1401⟩,⟨Z2218,Z5805,Z2218,Z2218⟩,⟨(R u128 Z2877 128),Z7308,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z985,Z4487,Z985,Z985⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5431,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u127 Z3243 127) 128),Z7547,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z7614,(R u65 Z28 65)⟩,⟨Z1021,Z4547,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5466,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2384 45),Z6478,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z255,Z3616,Z7833,Z255⟩,⟨Z1172,Z5084,Z1172,Z1172⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6839,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3868,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1293 93),Z5218,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5721,Z2133,Z2133⟩,⟨Z2778,Z7089,Z2778,Z2778⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5335,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨Z2965,(R Z7351 u28 28),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z7668,(R u65 Z64 65)⟩,⟨Z1038,Z4600,Z1038,Z1038⟩,⟨Z1759,Z5490,Z1759,Z1759⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6719 u70 70),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3680,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1196,Z5134,Z1196,Z1196⟩,⟨(R Z1920 u103 103),Z5621,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2639 60),Z6872,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4146,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1347,Z5245,Z1347,Z1347⟩,⟨Z2171,Z5754,Z2171,Z2171⟩,⟨Z2810,(R Z7124 u28 28),Z2810,Z2810⟩⟩,⟨⟨Z927,Z4352,Z927,Z927⟩,⟨(R u93 Z1494 93),Z5378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,(R Z6038 u70 70),Z2273,Z2273⟩,⟨(R u60 Z3009 60),Z7502,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7701 u28 28),(R u65 Z117 65)⟩,⟨Z1091,(R Z4643 u103 103),Z1091,Z1091⟩,⟨Z1811,Z5528,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z6768 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,Z5159,Z1216,Z1216⟩,⟨(R u40 Z1980 40),Z5658,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2680 u124 124),(R Z6953 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4196,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1384 u28 28),Z5271,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2188,Z5784,Z2188,Z2188⟩,⟨Z2847,Z7213,Z2847,Z2847⟩⟩,⟨⟨Z962,Z4427,Z962,Z962⟩,⟨(R u29 Z1556 29),Z5408,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z6115,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7522,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3563,Z7735,Z177⟩,⟨Z1134,Z4703,Z1134,Z1134⟩,⟨Z1828,(R Z5561 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z3810,Z491,Z491⟩,⟨Z1245,Z5188,Z1245,Z1245⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5688,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2750,(R Z7022 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z757 80),Z4236,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1405,Z5294,Z1405,Z1405⟩,⟨Z2223,(R Z5817 u103 103),Z2223,Z2223⟩,⟨(R Z2889 u104 104),Z7313,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z990,Z4514,Z990,Z990⟩,⟨(R (R Z1628 u28 28) u64 64),Z5439,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z6382,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7552,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R Z7634 u28 28),(R u65 Z32 65)⟩,⟨Z1025,(R Z4560 u103 103),Z1025,Z1025⟩,⟨Z1733,(R Z5473 u103 103),Z1733,Z1733⟩,⟨(R u45 Z2397 45),(R Z6514 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3620,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1178,Z5098,Z1178,Z1178⟩,⟨Z1864,Z5604,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨Z1316,Z5226,Z1316,Z1316⟩,⟨Z2151,(R Z5727 u103 103),Z2151,Z2151⟩,⟨Z2782,Z7095,Z2782,Z2782⟩⟩,⟨⟨Z894,Z4326,Z894,Z894⟩,⟨(R u29 Z1471 29),Z5347,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2248 60),Z5958,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2989,Z7381,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7673,(R u65 Z71 65)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨Z1763,Z5499,Z1763,Z1763⟩,⟨(R u49 Z2497 49),(R Z6726 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3691,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1200,Z5141,Z1200,Z1200⟩,⟨(R u40 Z1938 40),(R Z5627 u103 103),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2651,(R Z6889 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4156,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1354 u94 94),Z5251,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2176,(R Z5762 u103 103),Z2176,Z2176⟩,⟨Z2817,Z7143,Z2817,Z2817⟩⟩,⟨⟨Z932,Z4386,Z932,Z932⟩,⟨(R u29 Z1502 29),Z5385,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6057 u28 28) u70 70),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3041,Z7507,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R Z7713 u28 28),(R u65 Z127 65)⟩,⟨Z1107,Z4656,Z1107,Z1107⟩,⟨Z1815,(R Z5543 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1220 8),(R Z5165 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1996,Z5668,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z6959 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4211,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1390,(R Z5277 u103 103),Z1390,Z1390⟩,⟨Z2199,(R Z5792 u103 103),Z2199,Z2199⟩,⟨(R u40 Z2856 40),(R Z7239 u28 28),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z970,Z4443,Z970,Z970⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2319 109),Z6130,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),Z7528,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3570,Z7754,(R Z190 u72 72)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5058,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1832,Z5568,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6820,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z503,Z3818,Z503,Z503⟩,⟨(R Z1252 u72 72),Z5198,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5698,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2757,Z7056,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z807 80),Z4247,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2230,(R Z5823 u103 103),Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z7320,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z996,(R Z4523 u103 103),Z996,Z996⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5449,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2339 45),Z6410,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7562,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36346 ok36346)
