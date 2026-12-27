import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 130855843250256) (lf 57349)) (node (lf 11611234443) (lf 10469310492) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 1144019866924679232) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 6124958618387998687240) (lf 7986864231) (lf 7986864231))) (node (node (lf 9195012228) (lf 3408225) (lf 9195012228) (lf 9195012228)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082829) (lf 1098963530357309448) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374758) (lf 6051171644292049518604) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1130534358286712852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 6789194534027151147028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 1116987276527599660) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 882806692436803640) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366109) (lf 114360350015526) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 11543085096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 1144030862041055304) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 82472499068936) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 3195245) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 882790748511567884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 747674511205515276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838659603) (lf 14362632278) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 954848888547246108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885321) (lf 10403102742) (lf 8120885321) (lf 8120885321)) (node (lf 136905775538391) (lf 91269531746326) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229502117) (lf 918833290969448500) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 95662746697774) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 107762542280772) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678910) (lf 7674737344151785357360) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 98967589650476) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 9150666041026793046100) (lf 5436416071) (lf 5436416071)) (node (lf 136355549880548) (lf 7231916385199915925512) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7527046286980775231620) (lf 3342709) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 16107044936) (lf 64325255864341) (lf 64325255864341)) (node (lf 16107839692) (lf 1130494775464869902) (lf 16107839692) (lf 16107839692)) (node (lf 7852679251) (lf 1044912086612508684) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825377289) (lf 810737553593761820) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 864791188308672552) (lf 8120639541) (lf 8120639541)) (node (lf 680011) (lf 16845668388) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 6789149506826970382372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 963869282075738164) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1044949473161969744) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 11677532206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 7674737322161552801800) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 16643981390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 16845488142) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582258228) (lf 101164599672846) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 103914386137229) (lf 123156241842216) (lf 103914386137229) (lf 103914386137229)) (node (lf 499763) (lf 1135019264605519912) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 1044925280752042020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241161) (lf 138549404860494) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702576) (lf 1080963973643829302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 16846323828) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 936856481880997956) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1099005860212736104) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 97926681115943860034904130) (lf 8855392024062220468288) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 639585921125171208) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122436) (lf 3162467) (lf 1122436) (lf 1122436)) (node (lf 11215908654132681343016) (lf 138550545711156) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 936861435992506508) (lf 16845438984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788341934) (lf 639588120148426764) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136348821) (lf 589859) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 738675561106538518) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618382004) (lf 7305739396888977145876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 2056347) (lf 954857684640268332) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1044936279022436408) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 11140956198) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 12885426216) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 1144031961552699464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 8560027915313891016712) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797121270128132100) (lf 3342701) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1044920335097200652) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312604388730732592) (lf 96766418878476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118209782145159) (lf 16107462768) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 810742494416699432) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967253) (lf 792723704772952100) (lf 8120967253) (lf 8120967253)) (node (lf 140204444672183) (lf 7231952421693516349462) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026915284114751620) (lf 1116991674574110772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980123837) (lf 7084369478396991160372) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 1130537660042870852) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 8560226095687728234544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 112161729380396) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899528713) (lf 9298239994716249522262) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 792708308456046600) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 93091568025198314593337364) (lf 13690847308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 882790748645785614) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 82472901722126) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683465875464) (lf 963856087936163868) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120639529) (lf 1116992771199516712) (lf 8120639529) (lf 8120639529)) (node (lf 1810635) (lf 1130504672680280102) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 6789194542823244169252) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035923583015338118) (lf 116553870278723) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 15570526312) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9076689898154307928120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651750) (lf 117659421818926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1130504670667014152) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 936823496532164616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 747682760227078164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 9530343438) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 157236471513110) (lf 139648916504616) (lf 157236471513110) (lf 157236471513110)) (node (lf 417835) (lf 1117010363385823272) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 882802294390292528) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437688) (lf 130852890460196) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 31338833158153) (lf 1144030864524427348) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575601) (lf 7896125297933001785398) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 5534653800828964536328) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 130855037943876) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 16375513196) (lf 1335429)) (node (lf 59926403964941) (lf 10469621788) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115943859833552900) (lf 954875276826345544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 6493920521460625080328) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 3309923) (lf 5033287691) (lf 5033287691)) (node (lf 132503030849709) (lf 112162400469046) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806791) (lf 666609718919331852) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 81373255860236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087519248530) (lf 13691543628) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 810733698323644444) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1130511268676403222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511255) (lf 134150351650836) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 1008901984982138926) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130537659237564472) (lf 8523620447) (lf 8523620447)) (node (lf 139104999932092) (lf 8560118009296671146032) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 14227767336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126458200121538) (lf 1080976068271784012) (lf 126458200121538) (lf 126458200121538)) (node (lf 108807751488355205353373736) (lf 6494001586253917896712) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 136352327729216) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 1071941932861472780) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789224625) (lf 8560172032700990390284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 1135001672419213352) (lf 4362543159) (lf 4362543159)) (node (lf 8120967241) (lf 882795697320525860) (lf 8120967241) (lf 8120967241)) (node (lf 140204310421719) (lf 107762206408726) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 918834390481076278) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 864790089333997620) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1130517868967493702) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 1044931877821808688) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 123156845821996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 698136016694919176) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 828737105475076104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 3391869) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130531059349127182) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 95668450738216) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 112155286896680) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 8121147497) (lf 7231952429390097743908) (lf 8121147497) (lf 8121147497))) (node (node (lf 31338833174565) (lf 138549404860488) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114341567) (lf 9150539922645040398388) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 138005084799084) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 127555697705016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1130512367248523272) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 127552476479496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 1335336) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 139652204838996) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 828747553519894548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 6493929535256949604372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1573020) (lf 810742501865848876) (lf 1573020) (lf 1573020)) (node (lf 1548459) (lf 810742495758942252) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130531061630828592) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 8560081975002093977638) (lf 2056315) (lf 2056315))) (node (node (lf 57728186064937) (lf 1117015863829921888) (lf 57728186064937) (lf 57728186064937)) (node (lf 869299194305118384) (lf 9150548930943806783542) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 6789032397843495747592) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 13288439878) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 954875284410613892) (lf 963886874261880904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564880044) (lf 123157516910646) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028197523471) (lf 1130494775330652172) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856716849) (lf 738667311950757900) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 639043) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7527046286976412385308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167561) (lf 1130534358420930582) (lf 5839167561) (lf 5839167561)) (node (lf 69826975162423) (lf 90170020102166) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274378863047984037892) (lf 1144009973803499566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 9150539918246993887276) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 1130512371275055172) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 7305793455477668479024) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 16643981352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120453701) (lf 9150666036628746534988) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 747672312182259720) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987412517) (lf 639048) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 16845471756) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 8560181039900245147660) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 188437) (lf 17046683715) (lf 188437) (lf 188437)) (node (lf 35737953542185) (lf 98960878764072) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691900407449786155080) (lf 90170356236324) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204310323383) (lf 127553416003606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 8855301945472603127860) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1071953475720282160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221931) (lf 139649520484396) (lf 131403519221931) (lf 131403519221931)) (node (lf 7047094345) (lf 1130485978969063432) (lf 7047094345) (lf 7047094345)) (node (lf 62129722466349) (lf 7674728314962298044424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11678113926) (lf 3506557) (lf 11678113926) (lf 11678113926)) (node (lf 134702591025301) (lf 14227767374) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1130534357884059662) (lf 5704818709) (lf 5704818709)) (node (lf 66528305913909) (lf 8560081961807954444302) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312397) (lf 10939334696) (lf 10537312397) (lf 10537312397)) (node (lf 136351858475188) (lf 131948912115752) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056403) (lf 137999850242086) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 882795694166409252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663433) (lf 954875282128011340) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 8855446060660679245876) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 134152767569976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134925950981) (lf 3359067) (lf 40134925950981) (lf 40134925950981)) (node (lf 62125695688749) (lf 12080185396) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 1130531058946473992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 134149546344456) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704491029) (lf 11678277678) (lf 5704491029) (lf 5704491029)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 1130512368053829652) (lf 5839052823) (lf 5839052823)) (node (lf 136905641205941) (lf 6789140490831622602772) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1835200) (lf 94568939372588) (lf 1835200) (lf 1835200)) (node (lf 1564843) (lf 9297969755648862617644) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130534360165761072) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 101166210285606) (lf 2089211) (lf 2089211))) (node (node (lf 3154485291) (lf 1135039058432458864) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 954868679756546112) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 630578721870413832) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8781695128555888640080) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 134154378182736) (lf 90117)) (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751))) (node (node (lf 9195012228) (lf 3490145) (lf 9195012228) (lf 9195012228)) (node (lf 62125695672361) (lf 123157382692916) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724033677) (lf 1130537656016338952) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 6124958620587021942796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283283) (lf 12214362166) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 139653010145376) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1130537656821645332) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 792714905525813268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 1135001675037114412) (lf 352291) (lf 352291)) (node (lf 2056371) (lf 8265006130714777223212) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1130511270958104632) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347516) (lf 1044926380263669798) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 11677319208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834058006599) (lf 1080981565829988424) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143932933) (lf 3244397) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557187603) (lf 12885491776) (lf 3557187603) (lf 3557187603)) (node (lf 100949364644900102929432590) (lf 1130511268005314572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 91268860657676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838659591) (lf 14362001475) (lf 5838659591) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 1080949679992668188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712777) (lf 16845553686) (lf 712777) (lf 712777)) (node (lf 136905775538359) (lf 6789194535126662774806) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229436549) (lf 954862087988478004) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559221) (lf 963865983540854830) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 138001863508036) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443547838) (lf 891809490490933296) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 100067101294636) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 9298239993616737894484) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 7305703361494888349704) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 16643981384) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430988) (lf 792718756098211854) (lf 131956429430988) (lf 131956429430988)) (node (lf 7852679219) (lf 127552744914956) (lf 7852679219) (lf 7852679219))) (node (node (lf 172041) (lf 819744752848519196) (lf 172041) (lf 172041)) (node (lf 4362543145) (lf 100060390408232) (lf 4362543145) (lf 4362543145)) (node (lf 12765696389844770111562) (lf 792724804284579878) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968232630) (lf 8560036937906308562980) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005338427527) (lf 1080969474624847936) (lf 127005338427527) (lf 127005338427527)) (node (lf 516151) (lf 1080962874132201524) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 16846028880) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002893914660080746552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 112161863598126) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 792718755695558664) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 16912449614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 698140415546802196) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 107761669537806) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8117414155484147122316) (lf 131952334995496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 136347495546920) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 11141341222) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 9076843009546522525732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31339370061861) (lf 963886874261880899) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047669808) (lf 1135007169977581622) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 16846340214) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 114362363281476) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 15570141288) (lf 1106053)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926090784102505085681668) (lf 8855401031261475225664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 78074452492296) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 91882494649641645491191848) (lf 139650057355316) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 990906280989769868) (lf 698136016963354636) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712696983726) (lf 6051198665889813790732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 589891) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 138555109113976) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1130494776001740822) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 101165002326036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 918829992434565166) (lf 1400995) (lf 1400995)) (node (lf 9224227824150015983770) (lf 1080958476085690412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 1130531062167699512) (lf 16980353181) (lf 16980353181)) (node (lf 139105000128732) (lf 130853024677926) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 589864) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 1135039055815114824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 738665112927502344) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049483) (lf 3211631) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1130531059214909452) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 9002839847275296391180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100065692762246) (lf 16107044931) (lf 100065692762246) (lf 100065692762246)) (node (lf 3825655861) (lf 94562832187432) (lf 3825655861) (lf 3825655861)) (node (lf 794709) (lf 1130500274499485732) (lf 794709) (lf 794709)) (node (lf 136905775440087) (lf 7305739397988488773654) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1026919682161262724) (lf 1135006073083625524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12685058221) (lf 819754093060210740) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1130538759554515012) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 936845486764720176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 11543363628) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 9298240000213807661152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 9002803816279254106120) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3187075) (lf 5301723143) (lf 5301723143)) (node (lf 93091568025198314593222676) (lf 116561923440716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 1130511268139532302) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 1116982328255512604) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 105557948629032) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 882796796832153638) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 8560081973902582349860) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981061849222) (lf 117658683621448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1040447) (lf 8265060178308352278580) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 16846225512) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 108863999754296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 10134610055) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 123156980039726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 62129856700463) (lf 114358336749576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161207443) (lf 100066497421366) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1130494775867523092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 130851414065166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 157236471513102) (lf 139646432993320) (lf 157236471513102) (lf 157236471513102)) (node (lf 11585104751533025017898) (lf 1080987063388209192) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321693) (lf 1130511270421233712) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933496) (lf 134151425392676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57728185999397) (lf 1117010366271782998) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559225) (lf 9298077847537477845046) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 6051162634893771505672) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 134153572876356) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 16509747308) (lf 1597573)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 1080976068271767624) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 666607518889443336) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 12214452278) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523106831) (lf 1130484879725854732) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946225) (lf 6125057699778824273932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 13690830915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968418967) (lf 85766739132444) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 891797948437413910) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827109511223) (lf 6125057705276382412822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24741763391493) (lf 1116988376039227438) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 12349300792) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 828759095707631664) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123812) (lf 14362001448) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117661100425350) (lf 1117004865827618892) (lf 117661100425350) (lf 117661100425350)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 138551351017536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 1098963530625744908) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957392) (lf 882782500026875916) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117659959222406) (lf 16912769148) (lf 117659959222406) (lf 117659959222406)) (node (lf 66524816023607) (lf 819750793317302312) (lf 66524816023607) (lf 66524816023607)) (node (lf 794697) (lf 891802896575283236) (lf 794697) (lf 794697)) (node (lf 140204310421687) (lf 108861718052886) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25841275035655) (lf 954863187500105782) (lf 25841275035655) (lf 25841275035655)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 1044943975603830854) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8781695110963702595632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 131952938975276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047028805) (lf 1130481580922486792) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478765) (lf 9002839845076273135624) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597698182) (lf 3416479) (lf 9597698182) (lf 9597698182)) (node (lf 103916265447573) (lf 136353133035596) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 85221681496078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 6494001589552452780046) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1279072875734867988) (lf 98966985670696) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 105565532897460) (lf 5235081256) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1044926383417786406) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 7305739405685070168100) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 22542605918217) (lf 139646433034275) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292335) (lf 9298113875234985246772) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1269868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 1098979471933669432) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 139649654702126) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 1098953083654602760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1946329107) (lf 11544059948) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508503) (lf 123159664394326) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1130504671472320532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 6789077440436839301140) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1835164) (lf 819749701120606252) (lf 1835164) (lf 1835164)) (node (lf 1548443) (lf 7822230229749414133804) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 96767426002992) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 792724801130463270) (lf 1024123) (lf 1024123))) (node (node (lf 57727649128457) (lf 1135030262339436640) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7231754255613330292744) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 130855172161606) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 136349911810076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026932878448541828) (lf 1080980466318344264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 6789077433839769534472) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685166) (lf 131953610063926) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364644900102929465414) (lf 792718755963994124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 90169349013516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 450583) (lf 14228414548) (lf 450583) (lf 450583)) (node (lf 9076653869361651925158) (lf 810733699665920028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712789) (lf 1130537656955863062) (lf 712789) (lf 712789)) (node (lf 69826975031351) (lf 6494001593950499291158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 819754099167117364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 9298122878036193493036) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 936856485035114564) (lf 778319) (lf 778319)) (node (lf 14093884496544365527102) (lf 8560172052492199690288) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 16912449576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 4899528773) (lf 1117024657037197390) (lf 4899528773) (lf 4899528773)) (node (lf 131957033582820) (lf 9076545756577952743432) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918820095354028164) (lf 3195253) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 14227767368) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716465226540220488) (lf 1130485979371716622) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132506722107568) (lf 891789699281633292) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 3825393673) (lf 89620666974236) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 954862082686615592) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1071946881670430756) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 10067214358) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120682653817520134) (lf 1144014371850010678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 9150449850652492824628) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 11812044848) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155303) (lf 98967723868206) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436416009) (lf 738675560167014408) (lf 5436416009) (lf 5436416009)) (node (lf 68726792429613) (lf 8560172030501967134728) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95667109314694) (lf 3539325) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 14362001486) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 1130537656418992142) (lf 7852433429) (lf 7852433429)) (node (lf 68727329300533) (lf 8781442890692871716878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12684861589) (lf 13086818344) (lf 12684861589) (lf 12684861589)) (node (lf 136352328261814) (lf 136347495497768) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 8121032761) (lf 107763145932836) (lf 8121032761) (lf 8121032761))) (node (node (lf 57727649128487) (lf 1117004868713644108) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806208975238779568176) (lf 864791188845625398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 15973179502) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 135252279214136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899282953) (lf 3391835) (lf 4899282953) (lf 4899282953)) (node (lf 35737416622121) (lf 112162266251316) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344237589254090412032012) (lf 137997836976136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735727) (lf 135249057988616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704687637) (lf 11677491246) (lf 5704687637) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 139652339056726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 1044920335634071572) (lf 7986667543) (lf 7986667543)) (node (lf 136905641074869) (lf 738671709997269012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15033958556) (lf 107213927071788) (lf 15033958556) (lf 15033958556)) (node (lf 1564827) (lf 7527091331768779194412) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130537658700693552) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 107763280150566) (lf 2056435) (lf 2056435))) (node (node (lf 3154468875) (lf 1135043456478969976) (lf 3154468875) (lf 3154468875)) (node (lf 1614019) (lf 963875879145504832) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 76974940848136) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 127557308317776) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 135253889826896) (lf 286725)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 6789041405042750504968) (lf 7449927719) (lf 7449927719))) (node (node (lf 9195012228) (lf 3514795) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (node (lf 990906280989769924) (lf 1130538755527983112) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080995317913796782) (lf 6789041407241773760524) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 136355548954736) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 10403086356) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 96766955749396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 1144008874291871788) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 918828887084433452) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 891813891691561016) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675216444) (lf 9076843010646034153510) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 12080021544) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687948871) (lf 1117010363385823304) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500509225) (lf 6493992579054663139336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217805837) (lf 3260781) (lf 42334217805837) (lf 42334217805837)) (node (lf 7717953587) (lf 112163071557696) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 1130512367516958732) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7231916387398939181068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 8855392004271011168284) (lf 1515577) (lf 1515577)) (node (lf 991319) (lf 747687708499165220) (lf 991319) (lf 991319)) (node (lf 140204444672231) (lf 9076590800270807924758) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 810742502000967812) (lf 1008905283517022260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559213) (lf 1080959575597318190) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1071964473856475204) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 9002902917461288992816) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 105564659515436) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 9298276022413756923988) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 7674638242969750470664) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 16912449608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16107962577) (lf 1130500273023090702) (lf 16107962577) (lf 16107962577)) (node (lf 16577896691) (lf 9396125708) (lf 16577896691) (lf 16577896691))) (node (node (lf 466965) (lf 85766739353628) (lf 466965) (lf 466965)) (node (lf 66524816023593) (lf 963870381587218472) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 1130500274633703462) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 747687705345048612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 819750800901554310) (lf 1116998271643877440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341879) (lf 1135006070465953844) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 138004279427176) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 107764488110136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 11677581358) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181295691) (lf 1130500272620437512) (lf 7181295691) (lf 7181295691)) (node (lf 69826572574823) (lf 108860778528776) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 17046683726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187076642734132) (lf 1044913186124136462) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 157234323701774) (lf 136350381572136) (lf 157234323701774) (lf 157234323701774)) (node (lf 516147) (lf 1080980466318344232) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 16845684774) (lf 6510321749) (lf 6510321749)) (node (lf 136905708437736) (lf 127554355527716) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 26940786647049) (lf 1117009266760155220) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187618913452080) (lf 1144014369366540342) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 5239505895649074839560) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 130857453863016) (lf 1138821)) (node (lf 59926672416811) (lf 10469572636) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 8855446067257749012544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795126824) (lf 105565330604086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 990904631520952460) (lf 1130481581190922252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 1597512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 139654620758136) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 828747553654112278) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 1044916484659019796) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1466531) (lf 918841538044854318) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 1135001672419442732) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 138001058201656) (lf 1826911) (lf 1826911)) (node (lf 139105000128700) (lf 134151559610406) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 13690830888) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 1144046255204073544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 9076536749378697986056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479093899) (lf 3244399) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 85221547278348) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 101164465455116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657878806662) (lf 16643981347) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136309) (lf 918828887084204072) (lf 66524279136309) (lf 66524279136309)) (node (lf 696393) (lf 828752501791981604) (lf 696393) (lf 696393)) (node (lf 136905775440055) (lf 9076626829067826954262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 8855256909476329340980) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 13154607172) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195139) (lf 8781587024572645507120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 116559775957036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416069) (lf 698134917183275016) (lf 5436416069) (lf 5436416069)) (node (lf 1126030764498567338) (lf 96766150443016) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301985295) (lf 3219847) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740197) (lf 117661435084876) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 6789140487533087719438) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 1144003926019784732) (lf 1269907) (lf 1269907)) (node (lf 136901614297269) (lf 1080969471201902632) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 1130511269750145062) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 792723701618835492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707295297670) (lf 136350381572168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 8855355988668131672116) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 130852286480492) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 131953073193006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 1130511267736879112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438324271) (lf 1044909887589253128) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161436819) (lf 10940022812) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 136353669906516) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 792718756500865044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 134149948997646) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288081174635397134) (lf 783720904101576748) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1564861) (lf 1144050653250650152) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1130512369932877872) (lf 6241820749) (lf 6241820749)) (node (lf 136905708339384) (lf 6789194543922755797030) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 57727112224777) (lf 1117010363385823299) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559217) (lf 8855392018564662329398) (lf 12953559217) (lf 12953559217)) (node (lf 15638241477) (lf 6124949611188743929864) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 114362497499206) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 134156391448686) (lf 1138823)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 131948912164936) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 81372987424776) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607917) (lf 116560447045686) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028331806735) (lf 738675560435449868) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 6493992581253686394892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 13691805772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 954848888546983964) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 1130531059885998102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440148023) (lf 8560027923010472411158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139809902597) (lf 1135002774548742190) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389140541) (lf 9371864818334892130348) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 16845832248) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 9076626843361478115376) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 15033172008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 126457193447558) (lf 1144026463994495052) (lf 126457193447558) (lf 126457193447558)) (node (lf 136905372803301) (lf 7674593206973476683784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 1130537656284774412) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957360) (lf 107761535320076) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 95662343831592) (lf 3825655849) (lf 3825655849)) (node (lf 991329) (lf 1130512369127571492) (lf 991329) (lf 991329)) (node (lf 135805995245751) (lf 114359276273686) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 56628003282983) (lf 1008906383028650038) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091037) (lf 7822284277342989189172) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1130531063107223622) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 9076843016143592292400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 136350985551916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 4899512329) (lf 698139315229851656) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930637) (lf 101164197019656) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95667109314694) (lf 3441021) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 137998239629326) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 8560036925811680657422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072875734867980) (lf 100066497314856) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1116998273120780468) (lf 116553870278696) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 1130531060959739942) (lf 1826971) (lf 1826971)) (node (lf 8121147449) (lf 9002839860469435924516) (lf 8121147449) (lf 8121147449))) (node (node (lf 57727112241189) (lf 139646433034307) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 8855401024664405458996) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 2056300) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 12348915768) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 100067638165556) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928820162573) (lf 1130517864806744072) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 9127690248) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 82473304375316) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15033958556) (lf 918828892922937388) (lf 15033958556) (lf 15033958556)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 138000521330736) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 96768163708966) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999369) (lf 1144037461594194016) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 918839882200711232) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7674476113383164837896) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 134153707094086) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 138548935098396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 8559964864919107715080) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 136351656640566) (lf 131954281685164) (lf 131954281685164)) (node (lf 100948774286038799349235726) (lf 828747552983023628) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 6494001588452941152268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 712727) (lf 14227767363) (lf 712727) (lf 712727)) (node (lf 9076653869361651925142) (lf 864776895194464284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1107970730551590934) (lf 6510272585) (lf 6510272585)) (node (lf 113038991888536552793096246) (lf 8560036930209727168534) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414894044026257412) (lf 864790095440904244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 8855446056262632734764) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 1044942876092203076) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 882802291236175920) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 17046683688) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 1135039055815114830) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 91268592222216) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828891447050372) (lf 3277173) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 14362001480) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 738675560569667598) (lf 132506252353741) (lf 132506252353741)) (node (lf 1990771) (lf 108861046964236) (lf 1990771) (lf 1990771))) (node (node (lf 188425) (lf 774708756574732316) (lf 188425) (lf 188425)) (node (lf 66524816023605) (lf 1080962874132037672) (lf 66524816023605) (lf 66524816023605)) (node (lf 778315) (lf 1130537657895387172) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 135249997512726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 105557948629027) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 532543) (lf 918833285130944564) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 130853695766576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 100067235512366) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874249) (lf 1130493675550572552) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 882780301003620360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 15033172046) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130538755930636302) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 96766553096206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345237) (lf 116559171977256) (lf 14832345237) (lf 14832345237)) (node (lf 136352328261812) (lf 138546787188776) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056395) (lf 1098969578946330662) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 108862657576996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174537) (lf 1144026466477916236) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806208975238779568176) (lf 8855301946572114755638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 16846274670) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695688745) (lf 12080234548) (lf 62125695688745) (lf 62125695688745)) (node (lf 100344827939109294114947084) (lf 1071941932593037320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 5460875833932270125068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465157) (lf 12080930868) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 90169885884436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1335331) (lf 954857689941966892) (lf 1335331) (lf 1335331)) (node (lf 2056383) (lf 9297978762848117375020) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 11812429872) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 108862791794726) (lf 2056427) (lf 2056427))) (node (node (lf 7181033515) (lf 1144050655733727352) (lf 7181033515) (lf 7181033515)) (node (lf 1630403) (lf 1080969471201968192) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 5460875831733246869512) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1071971067906326608) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3326247) (lf 1071984262045859944) (lf 548871)) (node (lf 15772016811) (lf 98966515908636) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 8855355995265201438784) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 8559928836122088685576) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122438) (lf 3539297) (lf 1122438) (lf 1122438)) (node (lf 62126769446953) (lf 136351522422836) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117504253868195217548) (lf 10402988040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 7305550241306580729868) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 16845537300) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513076) (lf 7231952420594004721684) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 94563235069996) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130512370469748792) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 127554489745446) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 12214255656) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834057990151) (lf 1135024762163740744) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820872) (lf 6789140484234552836104) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 12885540928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 936833944040112140) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488242360368) (lf 9002803818478277361676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 783720896249823272) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 1130494776941264932) (lf 6510256201) (lf 6510256201)) (node (lf 140204444672215) (lf 96767089967126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026919682631049378) (lf 1080962877555081268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559197) (lf 1144009971320029230) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 108863462883376) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 11543314476) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028807) (lf 9371954913417183887446) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 8560081958509419560968) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3342711) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593337380) (lf 17046683720) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1130504671069667342) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9002677718788222386190) (lf 16443662547) (lf 16443662547))) (node (node (lf 466953) (lf 954852741669879836) (lf 466953) (lf 466953)) (node (lf 8120705081) (lf 1080963973643681832) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 91270471270436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 516143) (lf 1144013269854912564) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 9002902921859335503928) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 7010555477762724118670) (lf 116559910174766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99740291179273090748661770) (lf 828747552714588168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 8560226073697495678984) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 117661971955796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130493676355878932) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 127552879132686) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 157236471185422) (lf 138549404860456) (lf 157236471185422) (lf 157236471185422)) (node (lf 516139) (lf 1080981565829988392) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130504673351368752) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 11006738468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727649128485) (lf 1135023665269669972) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575609) (lf 918834384776822838) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 5460866824533992112136) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 13154222148) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 15972810860) (lf 1204357)) (node (lf 24741897609229) (lf 112160655638556) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 112155421147208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 6124985639985762959368) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3260771) (lf 2885804043) (lf 2885804043)) (node (lf 106114751783085) (lf 12214403126) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989720716) (lf 698139315498287116) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856946281) (lf 6789068428839538032652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954848892909928580) (lf 13690830883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 139654889193596) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1130504671606538262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 9932996628) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 954858789453594670) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 918828887218683948) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1130534360702631992) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054572732) (lf 7231952435987167510576) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 639016) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 1144052852273938504) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487591464) (lf 90169080578056) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 137998105411596) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 7305793435686459179020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117659959222418) (lf 16644333688) (lf 117659959222418) (lf 117659959222418)) (node (lf 35737953558569) (lf 1080958476085461032) (lf 35737953558569) (lf 35737953558569)) (node (lf 991317) (lf 1130504672546062372) (lf 991317) (lf 991317)) (node (lf 136905775308983) (lf 101165136543766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 864791194952532022) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 9297978767246163886132) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 16845930564) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 114361021104176) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 117659287601196) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 1130480481410842632) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 123158993305676) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1044920335231418382) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 94568939094056) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 1116998268757737512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 8121147509) (lf 96768029491236) (lf 8121147509) (lf 8121147509))) (node (node (lf 26940786663461) (lf 136347495497795) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575599) (lf 8855392017465150701620) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 138004682096748) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1044936275868319800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 891797947497889800) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 9076842994153359736840) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130500273425743892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706483601589) (lf 6124994653782087483412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15101075613) (lf 878297596391964716) (lf 15101075613) (lf 15101075613)) (node (lf 1548467) (lf 7527055302971760164908) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1044931880975925296) (lf 8389369941) (lf 8389369941)) (node (lf 136905574121656) (lf 7231916401692590342182) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 31339370061833) (lf 1135024764781297750) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953526449) (lf 8265105215404137693238) (lf 12953526449) (lf 12953526449)) (node (lf 15638241445) (lf 6493884492663606050824) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276964839618) (lf 139646433083464) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 6051207670890045292552) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 105564995961004) (lf 117659958689846) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028197556239) (lf 747682759690207244) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913457) (lf 6789140486433576091660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519248516) (lf 1335374) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 774704902646890524) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 137998776500246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 9076536757075279380502) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044227608610) (lf 1135014320159031342) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 8855392013067104190508) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 14093884496544902529086) (lf 101166881374256) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 16107044904) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1035945575395639430) (lf 8855392030659290234956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 8560036922513145774088) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579237) (lf 13690830920) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 10403020812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 7674737324360576057356) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675913) (lf 17046986878) (lf 1543675913) (lf 1543675913)) (node (lf 8120639543) (lf 864790088797028392) (lf 8120639543) (lf 8120639543)) (node (lf 991305) (lf 1044925283906158628) (lf 991305) (lf 991305)) (node (lf 140204310323415) (lf 1044917584170647574) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540153895) (lf 1116992774085738550) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 108862053908550) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 127555160834096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510375) (lf 138550008840236) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 7305793433487435923464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11678113930) (lf 3473789) (lf 11678113930) (lf 11678113930)) (node (lf 134702591025317) (lf 139651667968076) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1071941932995690510) (lf 7852433477) (lf 7852433477)) (node (lf 68727597867061) (lf 91268994875406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020038557708) (lf 105564055535656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1116998273120780468) (lf 117653516124200) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 91269867864102) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 101166076067876) (lf 8121131113) (lf 8121131113))) (node (node (lf 31339370061863) (lf 112163272900684) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325167) (lf 9298122882434240004148) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 130854232637496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 130851011411976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3557007381) (lf 13087637548) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258007) (lf 136353804124246) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 891797948303196180) (lf 7986667591) (lf 7986667591)) (node (lf 136905641205973) (lf 6493992585651732906004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15033958556) (lf 918841537910636588) (lf 15033958556) (lf 15033958556)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1071953478740197424) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 828753598149492774) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 1117024659922944112) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 105558351347776) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1044949470007853136) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 1335435) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 139648446742556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 1135023662652096584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 675614718144200712) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3178861) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 1130504670935449612) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722499121) (lf 7305658327697637818380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 14362001443) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 7822284264148849655836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794711) (lf 1130538756467507222) (lf 794711) (lf 794711)) (node (lf 140204444672243) (lf 9076545764274534137878) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413499013) (lf 98966985834548) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 9371810776238875213870) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130531062973005892) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 107763951239216) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 95669054717996) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 9150548947436481200212) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880550) (lf 6789194527430081380360) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 918828892453707914) (lf 3309941) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 15033172040) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430988) (lf 747682759824424974) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986913395) (lf 8560226075896518934540) (lf 7986913395) (lf 7986913395))) (node (node (lf 466967) (lf 783715955829489692) (lf 466967) (lf 466967)) (node (lf 3825639465) (lf 1116991671687872552) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 11007123492) (lf 1007711) (lf 1007711)) (node (lf 9372063017957968363734) (lf 6494001601647080685604) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100617059360903) (lf 105557948653632) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 954862082686779444) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 16845946950) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 134152230699056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 105564793733166) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028745) (lf 747682759421771784) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 107761266884616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 16107044942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 10403037198) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582389332) (lf 8560117990604973473806) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14832345229) (lf 116561319460904) (lf 14832345229) (lf 14832345229)) (node (lf 516157) (lf 139646433034280) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1130537658029604902) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 114360215797796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57728185999399) (lf 136350381572174) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 963870381587365942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130538762775740532) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 108864805060676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9195012228) (lf 3375457) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446959) (lf 116560312827956) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 5534662810227242549260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 136354475212896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 137998642282516) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 6789149498030877360148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 864785691287486508) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 16845766704) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 8560226090190170095654) (lf 2072701) (lf 2072701))) (node (node (lf 11745468587) (lf 1144052854756982908) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 1135012667535720512) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 6051171642093026263048) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 13959528528) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p28703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56402280c2845f0fd430384f7085508a611782290715451e846884e8e8b1d0c3a2861521b1201643e8804a27f215489f8626a28b154424251438bae18b28a0c6150e921734345513f90fa226a89ed0eb112944ee1f985e509ae103a28ac7410cfa174a289c5130a9e145284fc075213d44e62648510a26f1b142f885d2a26b1364207483d87f620f2895c2f9225544ce1f781708f8f181c27f842a864321f43e3431f863e0ddc19051318bd61d8c31e512b830244aa3e9c8c30fa544be007800b025544b6005812ca25717fc02e81ba88630ff4218443580de10d2174c7270e5204ba172c2e906de0b92894c7750b220f2c3cc908ba04a05a231bc075211504ce2f68636817b00f403f8015017904be0998017025d138e39484e2a24f061c02381a497770d241a18bba8e1b038c08647098e1a16fc384480b9172202a892c5fd0c5906b62fa81ac89c313842b05123812602e2185c6c50be21c1a183c30b060e0e2a890c3d30631447e071812ca06709443ba9032913b20cc44e419982fe00cc10c8198a23b038c0894fad812603423a3c09301791d0e3a185c70e8d3eae7d58fad0d1e3ea286bc3cf21ad446e474883186d620fc418511985fa238c414c8c91051445e3a0873f062e143a88ac0930175444e26586ce9177233445d4f958126034a3aacf950ea944460c582010049443e17881baa21b00642e9510b8c1610a61fa8428a2130fd4030842a8fef1fdc45ec8af1179441e154838aa20b062430c85d2a2071a243e1510186e6158287fd0ff15121b5453f50ff8dae1b6457747f380fa1fcc87ec8cd0f892076461881ca1f718ac0dc90f98d12225240cc8cb103143de0ff8266a1eb12c451750f39b220af468150f18ba61dec3648560a1df183431c50ed82fe421c0ce440d87e61032875c8cb109943a60bf81988f071dcc3c150e780ca0202363c77b0d8d43961f985db089e1032363c6c70ac1438e2ed84530c591e3e380878e8187038c08740bf817e003406150e18ef2168c39d87a2a1bf0f0c08d8168a1730f1c066816a8dfb0eec85c46eb8dfa1bac2e950dd873e19743c350db8b4e0f84441888510751e463bc83a90afa1e4286cc5a121a5435e0ff828f04d943563bb85830de61e4a45ac5730caa22d2869c77907a21e9208bc5870f210446088800f022d02260c380410be60b5c0d540878112002c04350d1809a10623d7c01d002e034a3d6c0090f5e1eb27dac64708d910de03984369f23169c3cd87d7a04621fa285c8c90fad10de1fe850b0c3610da3aacf910eaa3ed27cac75b0ea23e52867c3d70f4d43362f68416a19717bc31d50c98d2e17e431750c783120c340e544e387aa1e8226fc4df09c61582862c1890c260722861c3a702e54306096801d01a542fe158838aa17b160424550bb85520c6a85cc39507c142de46588948f4f1de43d34cd987f6061c0278024917f13242b047b58f6a22fa66bccd919ae158285ac5f5009e106a859c87d109142c600e80d0a15f1ac414d50ad919a1fca3fdc61121491ee6072838a84b71ee43fd409b829e026a12bc25b04ae0e2a43bc8af10ed10ce1fe8432a14b0ff421a509f87fa42923f2d09f0fc942ae331826ca1531274853c7bd0fd540d6069801d025521a681a8868a14b187c21a50a38c3a072a0e6c18903994286071812aa13f237c43f509d820e0404012509b87fa10da84cc8750b4d425e1fe861f086d42560c4861f0399424e42287cd91861f32432c8df10c9228e46188a2a12315f41d7908f8eee1e42846c8cd1085422e30f81caa1131f6c44047bd8f7a21a2404c8d3101121d646888808f771eec43a5087909221f43fc5085874a4172841c82511921f723d0c7790f41420642188cd112d41fe0a780d2a0fb09fc530507b8dae0e6c3c248dd91ba1a9283cc8251192235283bc7bb10520bf283ac6150d0141ce0ff82688c8316ec3a0463f8c7e16ec32050718b8e1734340506f8b7616f4340506d8f7e2362835c09d20b941a630a8740a0cf1a9c46ec8dd11be22ca832d0450cae235c35288b78f7a22da822c39d2089418e81188cea0a30e64828506186460dfc138505f831606341c5505b8eea16641df866720b60f7a82ec1ff046d40763ba901ca0b7406c3cd501d8cce407282cc7fd1196210281ed03d1581415e1438ac0a0ab1ddc1d9879291131dcc444505380d6034a828c7730aee1b5c3c25037877240da827d03b07bd413641b87db91a61f6a825d03b07b92e361ca83911719208e4698822a0930ffc2008560833f02d40cf8238a08f0ff430b8073086941162bb86570f0d410e154904183fe0eac1c5503f8aee054a81ec285148d40ee4688836a073033455c503785420bf2444c5770f0920f62f8841c8d13232c3fe4687a0360d7a06cc6870b8a1a2206bc0d7002a03623e0c7c11079205e3e088168f571eac44485b8a06740cc3cd503591722392819c8e5102722e4409503181c60092817c4c909d922d63528787116a234646988d0a05b0f840b5902b906a40a646f87e4a04f05ac812c8e70fdb22143f6502391be2372810c09d046d407e1d58232a03b0efc2cc879b07c2406e46e88df10691efe3df87e087cb29540528ad287c712c42c785a686bf0f941af83e2a03315ac1c981529873164c1de8168986730cc61c84a91875405e19883b907c530ce25884b71865) (q (ReplayFast.packedGroup 6 0x1a248a581b8a06f099481b44e580be13928f5c3ef02f1102e0468473081547a61e683f0a3cf00d4239918b897621bc436908d21d6462a8f2c2a905bd478e28f8af6a3c3081c2e951dfa10216ba8eec4fb0e3944fe89f8428a3b7420431351d98df613a2849c5e1011a00d410b80a921261032872c47121c9475e2f5860f0eba18e28eac57b0b59474e2d28172a3a315f426951cf8bae1a6c89f51cd8b4a05e28e5c5430fb1428e2bc84ea824304843d4440b819e428c2054103820603ba8e4c5d90eb218b286ec03521b9471e2f2840ea38b047408d8bdea38709040dc51c186da0c8a004c009019d46fe02191bd8bda106a8ddc60f0ec218f28dcc043236b01a404051af807244ea3e9c2af01dd00263e98008a28f451c215448789d6155c243463180ce4112317c285203916be31885af0c5d139e273883ca33b01a4219503580d240d269aca2f095a28d204dc46b013534ce6998d350ac141861e99060a31710342d78428a29b0194873800f025944de87d85db0072225c846840ea26b40a40b451178bfa10a2887c059048217fc0dc50fb8bb618aa402c80522a1437623990e4a0cb41947da507b8bb21d64318506590ae201c0dc504584be40de30c81c8a06b184484d45158c2a145246fc61d222d214602c8850916b1dcc45a48d38ee64192465c045235d23262ff90fa909b175c42648c58bfe443a461c06b206922e61fd91b4915f111c8ce48938c1a4632448c6932315223e029914c911b0fec89b47c787ea1f1a442c77321b91e3e3bb878e8f131dcc3c4419782fe065a0cec17f0339066e0bf819a88130fcc204440b87e6102a208c3f30821220e1939036837b06040de442b87ea10aa0dcc18103711e5e3ba87968f3b1dd43ce47998eea1e6243ec773208921ee3b9907a8f0b1dcc3c2442d87ea10b23c3c7730f0d1e6e3ba879a907f114c89a47ef907e1fba3f1c83f0fc5218644288829067221443042a790660a9a3dbc8330f6d1f3e41987ce8f9320cc3e4446790fa119a3d9c87d0f65215643e885490bf22e442f48259192209240fc8d3103d1ec646987b090bb234c42e454391be150a413c8df104d21e645788c490e3230c43847a991961ea22dcc8930b71216644885b8905f223c2dc482d911a16e22a1c8790a85207e43d854288cf2164233436b905e0daa3d8c82d06d50a9e40f82a680131ec400447a98f5200223d9c7b300111ede3db8008a36f182c03084930851460e30b8430a2d3016c8c1515180c24542889c44922d110d61fe8434835b061c0d6510b8ef6444a0ccc5e303313ed6030910a87ff0ffc7da41178eee045a85cc59b217143461fd90d0a19b0fec86650c780e2431a3d2c613219503be0a680ee8d9f1dec367479f8ef21e7a3d1c7790f451e363bc87a4839306240e441c78312071a236c3ff08d9058e0a581628357061c0d541a7830e069a0d4c187035107160c481c488330fec20c441f87f6107a326c77d0c991e2e3bb878c89a71ddc3c542b3831a0aca200c40109a506960c381a48f271ddc3c948898742222220dc3fb0835105e1fd8416862f01c418b514f80e2453a8b6c06d22d943861ea90e0a12b01d484a50b587f642d282ac58720a946d6241841aa347132428650a38fa2210211dc453234506ee2ff8181214606ea11ac23506e208ea8d9c68f0c4d46c603490a4a26b00e489a51af82b2043400e80b8a1f7076c87d51ad80d246ae30b90a4a16f019c03f4315862a04aa3fec5fd0ffa42dc892504387a6410a3f0c7e106d62214417515d856a044a455c06722c1201e4198806909b07c445547fd83020fd43fe884d0376457421551a9807e439a8d3c303071546960318080a1f70604121869721f543e687c862aa34700e487190812269443e0ef8753221e428e87c862c862f062418b90a2a183019486051a183120c3c30e81c6a2c306248b0513587e6176c89a519ba09a0f6a272c3f52335138627284e0881f0fcc207519f830206ea8cec5d90eae44928ccc1892331466e27c842a8c6f06241878636a3330c3431b519780de426a8cac5db0bf21a5c31551618c3a458284bc075212d22763e4889d0c55233644e87c891571a7431545038a12140a445c6430ce216e445588cd1115464e2c084ec9f2316447c8518d8d5a18ea456d1790c752146120860b03020fd424c918d115a230c4288801085a04940de519182a2463e1ec8170a31b126432186930ce1228646688a08fa3232c3e8518b842e178423b9170a313010c040482b91be20ac1b5518787de0a728c2c3ab05cd45360c081d92299460e3018499085146062e68684a2ff062431b48c78e3a231c40344f38e5e0c7a277c4ef0a8e13ca8bec72f0a2510761fd841ca2f700fc03f51798b7a1a128bbc60f0c7145d62ab85510a19206640c87fca2e700f4040510f8302443a8b8c6430cbd45be0ac8170a2db097486245c98b92172c0124805900a2152281c5030ac1210e4668843227545ae38f85d2a2d3015411748c79066231a8b3c3ef05352126466888b0b71072e0c481ca8f6b1ed442451658bda18f28b1c01d0181443e304910ea2c30c3c0e5515f87e600bc207515d89ea0bac098515b8fb61f9a8acc207071543f687e8842a2af058408a5155805e44ea8a9c1810c120be40dd51518302182c0dd514f8c26431a8a6c2410371452e11e80daa293) (ReplayFast.packedGroup 6 0x25d4245848d07f600940c48d430b96170c4a781d51ade1aac31d49759a5208640a6814f12ea11dc6b483fb004a170c20d4915993635cc2af814d0a9a053c0c38cd9004a12346b484771229263664b8c8b192a090410a896e8b8305340a785c092f3355c1b98385046e4ca40a6814f12f2085410b8c95030e009410b814f029a085464a8cd90a9a157c2468c97070a0dec83f82671916265c120865d1319265e64b838506e60dec2a682671916090484789968b8306a40c385c1004925e61b98385046e4ca46ab8da10a9a157c246907f12f125de1de83de92eb05340a7897512ee0092653cca708ea11c46504ca7994e11dc6cd4979870a05341bd814f04ce25bc4bd802512f2452c4ba497b92f625dc8a5c0cd199211dc6454db79b6e073c0f28c5e9b6f34940ec8c5a9b430dcc1c28237029e05341fd802512f20dec83f932312de033466f4d5786e60e1411b9329029a053c6568d571b4200940c38d390426073c4a74da186e60e1411b93291aae32b40a783fb07fa36846db80350c1601849968d39042617a40e790e922961fc2996c5c10351452e34491c30372452c6695329829a053c0c480251ba64ca42a6855f07f6123410a8977196e0fec995c4771b594ca62e09329042e23da994c1a9192925be0a6814f12de25b40124cb3842a325264ec14f029a33646508041009631346478457226e137465985f30282069c64e4167823a059a3c7c583075e1e3a0d3c2d7034d4c9e0528154a64b1df43238560a647062c0c48266a643042c37d84ee8dff132427546ed8dda1bfc2e95281878a4a0298fc5f109ce10740598162844b155c2a88510843f08941b1821ea63b3e3c22a8e3e889f11442278e70a6373f8c72f845d1fc94c662c286f326270ed43c94095812a1582970c58b25c13d861c8827726253d167158f6103c23d1298bc3d7262b1c9c137c5a30f4509ae137837904d54c4e0fc8220a62319ec985530f850a196446ec4ab11b94c362d0930b87ae1e32984c3dd260f406c3cc53058dae1b6460f53038c3a071a980c4d101dd4bfe1d4908ea5fb029411052fb8cd24be61e5859d0f354bde2d190d2a4e70334128c25124e61282955c0f125554b8e1ce927d0dba1f8c46d92e2a5eb15cc3c352f38eea1c4c150911b0f314bc60df8358a5df1b2c07252ed81f63c42975c79d204a05b2855c0c52155205640a8250a5d31ca43d148158fda2052973c1b10495055e971906d02ad4b961b482c6a503164494052e38cba15cc3c452e1876a423a442c57311094b7e1b4820b058d4b7636e9078a5b7118c23e52d98dea1e4a46ec3bf0cce166446e52d7837e4482958c59525614b561df8798a56b166495a528f91b64a3a969c39b0dba1e12968c3b3211d4b3e1d992baa59b166c1e592b4a5970ce414383dca59319a43cd52c785520b8a962c5510915412e8258784a5871674941526fa0761e1a23cd26f08f14b062318478a57f0a8483cc39b20f21e1295ec8290fd14aee2be908ea57317c420d52b78c32071a7b8c1d31ee14ad6333879aa56723443c252b18e221e62957c59b019a05b2956c4c90a1d4aae36882e2a553118c25052a780da0092952c6d50dae2efa46ec8dd0f354a8e85384a0a5171dd438d82a125154a861e590270f314a7e30d843090d321a424d52998b32118c94c529d8cde1e6a94dc0f702a541e683c82c8a5331e6c43484a0a52f0dfc1195295899213a2949c37904654a462b786d50f094a3e36a8888a51b2384263881ea517446c3ce5289879e09b2943c71b0f314a1608f82fca5070f14940c7130f3149fe15c882a84470ae4111527d872e15b405280ff02ad49ee9388156a4f341bc93bc60d0c7549d60d78268a4e7205c435527190be1f7a937c83311b149b62f981a6a4d711b42b052698cba2214052926791ae217c23e52658096069218ec1190e1e0c72931c5ef034d49860398432a4bf17a490d525d8bde01040d4525b83c6486a92cc5ed0c7540c60359030a4af182c0dc47f38fe6486a072c0e5056542c6175823d026b01ac8588134a4ab01ac096426584ca036a929c5a10f45494603791aaa38f13748e3503780da40da8c0c5c7230100ae01584552411493e02381a8a47b17d491e524d8d5604ca919c04b246545762f4915ca2af01148ab524b809617cc16e81aaa493012420c52478bea013c20f4095812a0ffa922c2b30b7e06aa921c02900a201f2920c0e305aa044a91fc2d7035548f6027841ca477227403e5081a102103291cc47f0ac148de12e8faca46b092424748b98bda22e2273c04d09cd22e602488b8a46717bc918c2d5035548a615f9228a45f01cc3fd522d8bd21032915c611086948a62f3819aa44f11a432652258c2218ea911c2a90639440e3028053049201f488181b8a4431ac414e521f8c3e07223e5c7a90f9602a290ec06722e5486e019821321d148662f981aaa42f0aa41e9831ca42b151428852138b764292908c3ab20b9483e2f781a8a41b42b444b862aa417212c12d819aa413136420752078082439a902c4f9088210aa901c5e921d2421c20752018bea06aa8ffc379046d47f688d8796a3f71ac431d51f98bea06a28fbc22d035147d603487faa3e7010403f51f184120a728aec03b081e066c26a915c891f17fc0f081b8891312242a4848ea3df182c0308243092241928f6c60b00c2))) (q (q (ReplayFast.packedGroup 6 0x29453d4c7d870a0dcc0a5814f017602fc0238232887f10fc2144c6b807a02ea628c26301ad31362af814b0a9a053c05f80b9009212125cac1d300f92e462ce816a971f483c4cb4b798bae07843154b778aee0e843c34b6f824a1c6c68e4b33a1722cbe81583de964f01d490f43e587ca286a58cc14b02e1265e4cb8d4303e6354a4cbc1d903c235ba4bdca3d12f31674961902521bd25be0eb82ef1665257e3559276922b40e453048f78a22426a44ecab7141a0294523481b940228b40528a208feb1a6424884ba8f9b1f343fa8a4504f22aba3fac27704fe294a3f9c14b02e51f365368a3f050a297a3d4c34d05c51e9626b895e8b931724637843d18d5178e0528a3e8b93115c6d645c1809a1c320e6c0550855069e0a6814b0096043a0a0c147190d03ce2fd87510c59029e0a6814f0b91009e0138d7c805743b420640279ba617041b98385046e00ac05380270ab61534021803f09d6157c2468cb7042e03cc23b8b91028207348d58cf68283052c07c8b1881e7156c2a68043007e13ac10b891501e6329c5c2852d172103ce8d58d9701e63674099c6ab098103ce2f1869d03ce17f422381a6804f0dcc1c282370b8200ac0538cb7042e009c0a091ab18de1e9423b891518d6178c0268c5501e642b444b813318ee1a740f385fd088e18aa099c46f0a9a156c866813309d91e96053802b0b820dcc1c28237196e46ac6378217004e073448a8c6b009a315407987f50f9a1e9483f8c508f4b023405441cd8abe1534201843b091a2e120d3d20d0331050610b8373070a08dc2af854d0916265c63940f38bc6063c10b8199033a496c6db81e70586319c30c8c7722623202053ccb7005617040138373070a08dc0d38141014e03cc83f8cce81e7015434e85d703e6112c2fe923a814f01541fa8217004e02340e687a51b3a013c0268d3719f605fc0f281990fe21fd43d487cd01e6029a3d2c43f16dd073634e85d703e6112c2fe889d2485050601391ab042e36cc34e81f30f4a1ffc40d828d047a1fcc0268cf712f233348878d4f026e050430c81cd1a260c346c247f38abe153424688f71b2d1e962eb855f029a15542a6855b029e423485681991a6633646cb826588ee115c20641a7834e07942f1921b0ff20c8401585c1004e053c3fd87a50fe6490c02a8053199a09946a747a5889236f2099c46f219a18341b986ab02661d8c37d90d50f4a364c15e8d048f4b2ddc32a8b78834f1e9410b807706e60e1411b81a71b6e28820d3c217005617041b98385046e157c0a6854d0ab6053c66c804b0bde12344bd896f034e1e4c2788b2703b2352c6748d5d08ee13745c84b27965a2cc465386550d562cba4b7c2171a8e36040ec896e92f7085c0f7897a8f4b051c3d2497ba6562cb23d2c02b0c1a17041b98385046e0724593897b0cea1e925b7c47721252c9e696914f027a34224cbc475149125ee306801306e60e0402585ef24c644144bd82e30dd218f24bdc3810ab645844bd48a7914e42cc206497b834e1b3a4bad0ad1035245648a804f0086316a48acc6b008234c247bc477149100ae1c2837b005641fc13640db90aa22c2015c02b122a036c4bd8373070a08dc2e088f7193625d24c6c8cd00f925d60a78975164d25ee62d8db703e607243098d3681b7245401580db1b6e07940f381c90c2631da06dc97b06e60e1411b85c1005623dc64d869303321fd440e898d029e036c66f497b922a0dcc1c282370b8200ac47b8c9b192a31340f28373070a08dc0a78cad164d24561b98385046e170401588f71936245464a897b03ce073c65490c5192d25ee2f18693004e052c87487f5103a25e46458245231e0a2a48ac54d0abe1704021848d06e60e1411b802b11ee1a4c64d814f122a25ec0cc87f511462074448898d01a233224c6c245051925ee021814f1a6211dc5b78975848a034465e4915808625d4698847716de090c48a8d2492eb010c0f381cf12ea11dc6ce90c51a9525d60e785e3007e1a4c321802702962c6432f88a904b624540ce80f719d123de64d855f0a9a32c469d897518fa010c2468da508ee2cb40f381cf11ed25d60f28a2092df11dc596402b8b820dcc1c282370abe05342a6814f19b20104246802b1b4a32c463e8477042e2cb40ec81f311ef356c8628dc6805715342af814f029a336424685c1009601041b98385046e1a4c47b8ca1189a323c2f0802b192e07242fb8613195207cc64e402b83b200aa47bc14f042e23dc23b8b6f122a036c4cb491596de15541bd81c90c3a1e9c5ca866f171d23de10b8c6b11ee352c0e486131b3a07cc51048f784860764593402b8486181402981b90ffe423401545c186e60e1411b85c1122a0dcc1c28237029a0dec0a78975131a326c4b78269031223dc012496f9936053c4b7897b1b9a09140688cd292f725bc0a780db029a053c4cb8189004a0fec4bd4cad848a036c6454c9b993632cc656498d92ea24541b98385046e157c0a6837b0a9a053c24683fb004a06241348979132e25bc64d898d1959326e10982171a71265e4cb82450482356a4cbc55f0aaa15342ad8cbf0486335a4bcc14f01b525d648a8373070a08dc2af814d06f615340a78d73193635dc6948975043212341fd8025031209a46a1896f0492036c661491586e60e1411b855f029a15340a789791ae6326c48a8d290432) (ReplayFast.packedGroup 6 0x4e5e3358814a72b18743a0537587a20fc2719c7e326e907ae7198e2303d638da9c9c5590a9613aa9c7c7df1016087a840c47721013dc682683de9e9715c49c74e319c623d2c7b88e469c6338c40f081ed1e7d4e462b88393271f03e40a9538d80c6019c1335293a5260fc29c5ce4d1eea074c7a74e319c4a07547185389a5c205ca9c3c3cf051e0fc29c2c6190d054e0e33192f8a7030e8481f537f899e1c8437482aca1170f2c2ce908b25f14d461e59350a6fb38f472681db1ce14dee15483189e0b393478281371e4d4de68149348a6670e842bb9332a6ef04e470a537591b61e229b9d1fd18d207c463c51fd98ca359c0fa8d7085db0bb48fe5347a68e38f2901c585240538166ff8e0503d6381a9b8c63921de183c3d0536f8c1e1d029b6c3a1207e4a3e3f1928ea6d7046c79753698b2e0f2c6c0812521154d9e7e89365a6ba077c0ee8e70a6c70b3c1c55361904e1f628fec3c105e2091c8fe535f91b21efc6c2535d9ef238f40f48f46a6b70aa4394831aa6b300f41185357879e0fc29a8c1ff04ce41cc062866326a22e429aac06703954d4e1ec8178a6a3409497c534f89ae3f129a6d12f21cd4d2e08d82fca4b3161492c53498b3a437a84ad303212a07140388512a68f38bc0ea8e70a6530aa499690430ef64ca29a2c3b906620f7a9a1c7f70dc54d061ca8784a67f1cec3d3533d8dea36f299dc70f1b2d4ca6154904307a61df48ed50cf8cfe433a7b0cf6107222024994533986f208e294ec59925394cde91a88e8a66b45fc289431d9b2e0c740b4532b877e4caa855d2f921562e42999c78720da353a998c54525894cbe3be820307154cb61d581a10df20b82995c8cf11b60bcc91a523b816e48ea994c83707c14c9e0d086f905c940b62cb902ca08305341559040a64715dc1d0815320da22220afc80b0fbd02560af80b701294c7e03881c8a627166c86f52f5a09a0f828bcc3bd068e2cbc6ae4bef8b7645e2367c11d17dd0ab615686cea5cb0b84171804b03514b7e15580248ecf1be43b352d38756410482f82ad0ba5205685c83c7102948ee2c481628e731ce491d4c4d8a9a157c626848aa3c3417c8f0838aa593011c90752c380da072a955c2ad07153bb677387571dd94a9e1c5905f2543080c2e9528787564a1a94dcb2f21bd4a5e81583daa5231b242e9436986d20932943c233059b0b341c552598212058a92bc3ab0b1202dc0b182d5046948fe33f85d2a4771ccc2e952378406489a91ac7c107bd48b61de816aa43f0ec4905c0b7046d1936101864ca3ef011c8fb5209824a48162cb8168a4070eac08480b702c547e632a92f4a3cf0d0c1af51db8ba620cc0e0831aa38f08d411c81ff053520ce391872d0ba52036419880ca3870eac14881a103fe08ca33ac6750cf2174a8d9c43923cd3e463ba8f9086cb10f41b24d4788be351a5bcc5ff16f1466e1cb92de8f531bec3d44d738be235ca8bbc3c9259134ee2fc8d3a9a67179c699443f80aa10fa0b3c59702cd45ae2ce92a0a2cb0e6494d51638bda47ea8aec05f2409455e0299234a29700ec9014039807248228a3c05923850a9e0c282a688cf0fdc233510f873a36926cbc59d1b2d36061e28d809ab70ebc6ad4d4f8742353a886c06d246d43e60349172a13300ec916509380c2495a832c56f25a540e630892589da711548aa47c780be1f1a701c4990d26180c12286430ce1373602791f89b8f0ea495d4dbd8b164c4a0d6c04f035936de1e59029204636da3ebd2cd0fae0f8a6dbc59d1b2e05a438781190a2136b62b384b70b4d086e972821a9b4b15d49934da18aea466c9934d9d8aea0f7c8269326820f041c0b147a9855204243d44d9b8b3a233c46d902920461f040b592f9048a1bf26cbc3cb0f3136261d085770fb623440a992ab111136162b780f90742054a6c0c595250d35f62d083d50f4535de2bd84bd0b5935ce20b8589263d0bce2ce9029204605a417987989adf1bec2764d69868e0d7a6aec597023a05a26adc6f50f15024e134826d01264a9a6abc3ab252e0b826a9c3952521353e2bb81549a97166c3d1879f076e198c951816a8e4b1c948b5424b86d20ee41ed82ed04950d962fe802f0bb60d94892852f0a4a451c2074365805e225c44a908d21d6103c180c51b03990bfe180836505fd0586022816122c6455a247c053091d351e2ed91550eae476a6a1d08d215a457269dc5d7236534e669c8d3b03e607847694d3b9db2076476a4d399c02380c0ed8e06999b05340a78ccc9a6f185c3404d338586066a698c4911f6934b600590a49a5343e40dc4cd78bd2335a692c5e900763492669c06119a5335e01d8cd69a4b471c161920a9a3b00ec2f490e89a2701bc83f4d0980da3e52682c01b22193366309863a99af103484390e899a7182c8324ccf81f603e45034ccd830e011c0124cc9a1d61392661c5db081932fe84c8786996736dc6a18d2903a6318a633ccb318ee317c0ef8c6698b7332462d8c5f03a2319a65eccc3197a31da659ccb3197d332666481e903ba3492664cd4703a634b2661ccc31aa6074c69b4cc383c207b46924cbf9b1207846a34cbd98be075462d4cb383ea07746a94cb18c1e4592656cd891a6e07446a94ca1994207ac0ef8d24994334b40ea8d46993b1d848bb4c978c2a1a1264ac06b20fd323e2f9923e991717bc8fd4c819482)) (q (ReplayFast.packedGroup 6 0x105c86885f105c952862f585ef05c1527ea468aa4a93b17b420e549ba0564ec2a4cc39d05023682376c3af0dda1e4a9e0c10f2781525e20d80110ba50aae15483d50631040e1558102a92b0ef41f042dda16a0b72a49c5690ace2b5216ec4eb05ba13a28f1c53523c552465158aa304f62982953c3ab254d4d9e3ed910ea6cb11dc5c242d180d247ca166c2d1059907ae9b39365292207540f681eaa923389c0f08f40a91f14d42998b5aa6f701ac036937aa91b298c13b8a48a91740a486f52df875a052c82f92df0715522643085a6a90f40ec1af539d872a4e749a054859aa60e5482747e58b4e1f940b5548386860cc451354819c7e050c780547f8a562aeaa3ec391072a295aa3dc337151951e69fd915b2411091e1e38246a7d31b9c9f4546da21e41349d846f38b061bca9c7c0a50cb24e3c8874369a6921fac409866904fa06c41b4946ca8ef131c28b54758a9a4bfaa39c19105063d3aa38c659014a087a9f8c2a101ee4fc4a3681d328c94fc6150839901ee4d249f882c4a8db0f2c08d946ca8df1f6c6a7809d0469418e8bb906323f151b69e19348848f40a4413882b02ca091c17d424d8cd2167415083c50eea09e4a2981f911c21f9c126545fa0c61e1a407d3ed10f90936407879d28be0932a35c2a128a52ede0c88bb6a8af0e2c18182668d9f046c367543f8786515aa02c5f30e0d3b9e773875b1dc10086a1f80210ba54dc62f9870a81d30c4c07440d5801a0352948c00d0016034a824c1ab002e16fc1594edf8bde4dc2068d04925221582010cd0500420342702ce0503ea5012766cecd1dbe07b470246f185660e2a365c6f10f1503a607486cb05654af61e192bca4770ec491d546983c23dd2083c585076202c40834e6783aa399a9dec3c5277950261e99408973b2dac0c88b9ca82f0cfc7ab42b7872e083c15f82b7282d519e936878aa8cb0f142ce811b0a17142c0b454638e5e04b2a11c3cd284543561d490d4a8c309247ba42c9871e0b22a2fc2f902d151762388c12a8b71b443b2423f847e0bea878c61b21e151669a4871328af1fa4a2ac8292695514e0fc83970f614d2e150832b26954e8e1e593a32561514619582c8a89f02c40b1544d91a247e2a25c8090f620ae410e5449823a3cbaa23c72f0ed15116363870aa8870ecc08b5441864e4a5aa1fc01f00320342a1ec727227150ee8ad9164a8730cac17e54378b7a1c1a841d08322c94fd61c5818f053e0e6407b93f522c950d6022810ca8671b3426882b2a80f0a3c1e783a5280d50c607882c4a7a30f2c9e842b185620c6a9e4c3bf2791007600e800f017550be00e80baa15740a481190aaa0f31b742b780fb20f150861c79420a77b16549de542d873647e2a15d3fb20da419291ac3a1246950a619d8f7122c948d647088e9223248d2a13c72f0ed95096862876ca8470d3c1f840fd823e03f281fc7db22c90aee46787d9073240fc15d8888a817502c41a5421877e507e19e83dea83b40a48118b9125f20314a0e44cb89961d229f9c58727e550763318270a8371b143a0541987521e4a9f9c6f109a54cfe1ea933e9b4b18442e946f38de6134a06ac00b01a91f8615087e11b4944661d093f29b03082c41547b7a8064ffa07ec3c50e3644646c040f581ea03f43db54179062236c3c15415877a0f6aa09c1bf04cd50460ff905d0466011ca07c5ef0355442e15886e7221550363b485eb0ed9502e8148b90a81340a4811831d06fe42aaa03c1ff20d623843f390aa84a719a47eb424f84a60d9c127540583d23b3aa01c7e311b64142a00c5eb0e154ffe2bb9164a7fb1bdc3b753fb873215c407f8152a5bb15dc07f92dca7ef13249fb53f987720f7a835c7db20d542ae1e590aaa7ef1c3c288520987864822835d06b1a9d4ad61e292b4a403013c90053f58fba209416253f38fb6234481f82c111114af6092859705fa4af40b4535785264d5a9f8c8250fd14fbe0c88f56a7db23643df9164a7d7003c00b807ea7d31bdc2e94e338aee0e847198d4ea7cf011c90c46e5808e011416f46e1a692456c8874221844220d22d8c6e50b621b829f2c3bf256948fe33e923ea7c70a747cb53e182363c9a9efc00b021d4f761d78792a7b70b8c02582e0a7b340949a4524f82b2493a179c3c505e61f629ebc59d079605a25c8c3cb17214f569e0804105bd4f4e8978080a7a30f7c8159348a79f077c71e44e384be138a9e6c205015a026a9e5c5ef0bd60b920d1c663018a09aa082c10503460b929e4d3370f354f1e0c5818904d14f162d187a6a7874af417d5027a5f20f2c2ce90269a1309b46848268a7830b7c9d581a8a77f018c7ca53bd8e361e729ddc2a90df21ba48ed51598efa45629c1d02327061dd41e1902920462e4417b80c5105607dc13653b9879e0e8c1f842f7878a16746cb82f702d14aae3bd92aaa76f09b4133861903954ed61d792d8917f160445f53b3a2f645cc0b152858e2a4a129d8c39107c14ebe37d93a98b0a4ea2927d3ab249e0b7a9d6c8cf0f0d0c762ce83cb2052408c18e52e987aa4ba29d5c2df0be60b8a153c2a70b714e5e0fc9396a753042481753a78ae619543c4436b8fda0daa285c7e90a1605229d2c8e70f394e8e47387ed1ab908868118d9682bf057c11053a1877e0f829cfc06b02554e7681d83e0a73740ec44453998b0212129b6c0f926d9) (ReplayFast.packedGroup 6 0xf747e5828108762e2a29cc63504a614e45dc8b3d06861d742f687810a9218d429c8bc30ec23f1421d84551faa3f2c5ec8e5521f22f342c0848c8f0318d429c8b3d04a62ee43b085ed179e1e049a78bcf10ee2f0a441c03f216d1e0631a853917862cf41298bb90f0221de1978bad0e5e14645ea47818c6a14e46048bc28a731d743b085ef0c6a17b41298b2518562e5c5ac8bfd067214e460d86dd1fb114e619c8fd90a92135419c839b0e1e301c5ce878127323d5c0ca913b108e21dc29c888317c21ca461683bf0b2a2fce99b92d48a731c3c3a5950b0a721644a4492d491070ee419c839b20ae0f7441a8827023e220a5cec3391fa92e5e3ae87610c6a17b41298b97181a312c5ce87610bde17b4603860f17e618d41298329057e2f743978c36980f3f1415f8f5a973b0cfc2a48b9d1f86301c21d84550b023f1c72990f90919312e3b085ed181a0ce4621c60f188530362f687610c6a094c3078b4d181a312c5a383271885312e3b085ed0c1e1cbc61b82bf18872fcc7e24c378bda17bc7ad8f5d08aa40d47174c0d8c6a094c5a6833b181317b43b0875d18192e5e3ae87610bde18d42f68253164a30ac5cb8b4d16ca1b746048b47064e30367e1843b08aa3032604c72f0a322d9a5cbc75d0ec217bc31a85ed04a62c94615860f172e30dc60486dd18860ca45ee872f0a32302a621c43b08aa3f1c8d88c42986f1d743b086350bda094c2f78b2518562e5c307833917e710ec22a8bf2981b1d743b0860f1f8e46c47294bf39caa2fb68d88fca972f2e5c60483391f892f6623b8e551f9643e47564b9d9fa63f0c21d845508ee3f1c72990f91d552e5e36e8fc30a320ce41948c0b0e5e2f72592d2e11ab61bcc365878b27e6134c2be8b25181a2ff42938c08964b2c945ac8b231786306c5c58c13067203fc0c880a51df2058474b4b25964a2d942938b6a964b2c9419c8b9717b12c965f683b9164a312c5ce8b978a4e2f3a592cf551ea2135c5928b97293230da5cecb9d17b12fb67278bed0a4e2fca727c72f18923d4c6258bd50a3a2f62625c191173a149c5cb4c4986da0dbc21b9097063130ae2f686350eba30aa621ce4f09ae394a615cc2b0a66148c2968c4b189253bc6214f0988763f1c78484d729fd3d4e7a8843b1ea53df67be843b1ef5094e3b085ed0eba094ca7e945ca9ff0b0c5e9545da9ce2b12129c75d0ec217bc2f694ff04a6021c57ed50d09ae39e47b581e91fb1094e12985ed0c6a1d843ae808715f94e662529399089a5172a86d5111cbd2bf657e8aeaaa1730b43938c22a9f353e471781d11ca953e69ae8e5f212e10ec7324afdaa1653e427780f11846147c57e816f1646165c08e94e107960f0c616872917c1542e26484e90af2541e57e8533158115262ab854909d154062cf92aca9e7153c2d654b5a9e64042859c3a3296a0fc27c6c1ef03d23d32129d4ff0bde1d8412995068ff300ec0e895011f1a1fe426b90b30821094e30787610b7a18d4a85875d0baa17bc2f6825329fd54060ce81d1057e3e32876cf5d1efa07447e54253810e094ca7c90eca9d300ec26b82bf2a1943b632b8a4684a7021c32b92932a1e094c55f947f29d252e2129d293051e11bca80868521da051c5308253158d543e14780872a1e1154a88cf5b03d23f12a85c5ed0ec2542ca7e8655156d43b672f8e2f1caa39e401d84d708120cfc876550f9cbe38bc72a843b03a239945938e3caa1b43b420850039ebe400c15f8fccaa1753fc2f787612a0d54267ea8f6703a23e22a83d507010e39d2a83cf6703d23f52a82d0972a071cbc8bf54ff8bda1d84a7f53df802e4f7a949c3a5252554061d283d121b20fc41478684a9ff28aca7ec08729f353e4a7dc14708aa3f12a7cce5f1caa10eca7bc13f1cca10dc7105087a10e1042a7ac53316d553ce26b8fe6a9e32d94291857909d213245b354ef8af24a52a76c659166153ae3fb85b0a28b15ec8a285aca9d3160494a4f5d9eba10ec7ad54e787521e2aa72c57f02c5538e2bc902ea9c34e048ad8168a9bf45948ad8d5ca9bb0a8407e540ba8160d7aa6ac285276152c61ca82850cae49bc9d845658ad652c42b28a1329aa1bcc50d54db8752045aa6cc3d70f41535e3088430a9ab15ac2988a0ca9a70f2c958541f871e507a8bbc0cd2545446e3ba81f9223645daa68c39902a53b361e5816c9c0b3814766535b869a4d6a1b2c05506c91b2e1d986caa53b0f2494e47a9875a1ea2699c0371a654f1e1c28373046d1ff603087fc81274f1c049421b872e086a945c3c525154bce1e292f2a31710e48c54da1873a368265fc569197d53261c994c8a99f1cbc2864d9b8776366aa66c2e109ce0b7a3c2c39f0f09532e1ce8154a9933dc40aa54ad8bda52b220fc5f1083d531e86f8aa0a98b41b444254c3877a3572a60c071223d40866c48d4f06fe4082a5fc885148952f600a800b017152ee30f85d2a97314cc28f8abca8ff14cca3f54b7862e14327bfc1ed03a63dfaa44d48911cd52d61bb836d05c152ce073810ea953061ca54537383c235128fed37323f9448e3729122a96315a42b58a1ca4b30eb492c44cd8a6652c2081c4cd020552c629a8ac29b3b0e746ce5373a6e607bc0f98d8aa95f2db42988b5ea95b012420e54ab87260552a54c18b04654e861ca93a0a94f21e438e54a58ace159456554a3a16a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c21d8fec8067021c015c03300560f742f685ef0baa1d843ae874b011e53ec0738e791c5e395401d84d7057e53ac91440e78ec217b401594fb1cbd023e0478e7508aa3f9a047d4fb0cae19547178e791cbe135c68e803b210d00ce01585ed0bde1d8430780e70066543422a843b29f238bc39781d126ba399403a81ca8067039c04783dd0bda17bc2ea87610eba183c0c9865702c23fac7ad8c0703c607447cf8f7b22da4874318831726aa3b8c75a8fe91e621cbc02b8033206a06747ef87f109f2126430190eb0859058604783dd0326195c32a80e7005617b42f785d50ec21d74307843b036e1cbc9aa90ed0ff23d1c21b806921f248ac8d581611d363b4478c805d1ed200d417782490c0a104482c81bc836f10ec2ea9035186e53a47fa4193805617b42f787610c1e3f9ca84843b00ce072c7f8872f2069039e29c802a811f023c1298ab30eba1d842f785ed0056023c0738afd23ea1e040b08339065e07440c9803f216e3df20c9c02b0ec24f2c5d7872f0a322f5a073c75d0ec217bc2f6802b01ce17543a581930eba1d84015808f23ea17b42f78f5d036e00fc85b90ed1efa10ec0e88fc4836f17bc2f68f5d279613bc5e983391e123f120cac03b0339064ea8684551c5e395473c803b067216c43fb819c81cf0f7414382530c6a17bc10480e7032a0a7401583dd0bda17bc2ea87610eba1d2c0c98f9d1f263e3421d81d11c923e8c7b995032069064e0c981910cb208640db931d03d2390472584110f6a16c20dbc1b71f1e3a940e8803d216e3dba0dbc43b0822211c45e85b11f4a43e47534195850e0a747a741619eb6135c7b540e787ba0a1c12985ed0c6a1d748f88fbf09ae3e7a047c02b07ba094c2f686350bde1d843ae92e11ab61bcc36593f309a615f4047828701ce05842938195067206da0cacbcb096a101432c8fe124423e720b0c28702c22f2425a86591ffe48847dd416186724fba073c28701ce2dcc19c93e281cf039c2938b9281cf039c19c852716e9039e20284b5097e3f02047c08f1702149c5c1408f8506023c5da8c03163e06449c7408f811e19645d98c05032212e425f8f5e811f023c20285271809023e7ac8527176d00ae1ee82530bde1d74015808f17fe2d2c9708d5b0de61b2c3c593f3163a2ec45fc8b7f17ea03fc0c880a50cb23bec0b08e98811f00ac1ee85ed0eba023c5ae86f30d964fcc5aa8b2b01ce2d42047c75d0ec217bc2f683dd0056023c19c87810eba1d842f785ed07ba00ac04783391eae1d743b085ef0bda0f74015808f06720a1c0ca81910056094c2f685ef0baa1d843ae874b1fb23f147ea8f97081e211442388a3117a1b7c2da866108e2400c91086cb158906de0c88f5509ae3d42047c5d50e9606dc6ad851d10ee2d7419782b9011d14767ec8fc51eae1e0401d85b10f6a103a15ccd5b0e1e1cbc39482a9184e30bc996859506860efc5c69308836f2f1437986cb27e62efc5b88bbd01cf1964a5a408f97c6356c5d5402b87ba094c2f686350bde17543b0875d0c1e2cf4073808f036e2ce4015832f175506de047860f0eba1d842f786350bda094c1ee8b3d01ce0e542ea870f05720ce40db8fc51fb23f547ab83bf07e61b4c32a864f02fe4b2c84c88351082408c3d586650f2d0ae65a183271f8a3f547ab86550cae335a0dbc08f07ba183c3ae87610bde18d42f68253167a039c2ea828706723e5c7e28fd91faa3d5c1f986d30caa193c0bf9099108243ac3d5851d1ef206dc15c84f516451476961917f26063b847e5825f22d23f5a15cc1d30c163954090d0351f95023e394872f07ba183c3ae87610bde18d42f68253167a039c387808f178e2ce45e082870a39023e394872f05d6183c3ae87610bde18d42f6825307ba2cf407383950ee61c3c2a48b5f164627544e9828706720ef42cb835f1f8a3f647ea8f57106a20dc32a8195057240a484c87b102d205ac420808f024604822a4c395077e15245ab8343266e365a2a4c51d0a9209cc13f8285050e2cd459583b1282115261df85950a3a4b5414392351625039e5d880e70e5216f42ea854918022fdc83786671ed20afc80a4549980226fc4de8fc51fb23f547ab86d30caa193c84c88410f5619943408fd681cf2d2c5d88bdb06523f647ea8f570f02195432b82c317f22fd45bf8f0b0a921604274848d01ce02dca1a4b3d8baa2cf45a38bdb16960ad419a802a968f2d2c39782a917f64cb41708b7f1892195c7f8950909f20c5c79d4b3d856a175443b802b06620d0c3878b430e5e1ca45ab851d16bd00ae7e28fd51eae195432b803b00552c9697a901896472c8c397872918512c8e5ef872717c921de1398285050e355c595451d877e165498393a087bb094c31a83dd0a3a2d641a18bfc8a3b0f743ae86350bda094c28e834310ed14765a6851d16ce1cbc1988b468a3b146428e94f116d521de5a6833517ba1cbc2918c0a87bb14e43ae87610bda18d41298bfd07ba306c3c0d34f1fb114e63b085ed18850f763ae86350bda13541ee8b5929e253d21eec5ed0a724c843ae87610bde0b94084863504a62c94615860f1f8a0e5417280f10f022c8c1ee93f9209a4e021eec3dd17c21cbc6114781887611547e591b51ca90f761ee87810e52148c5f047818a4630b21eec4f50b7e1c3c3ca83bf0b2a1d2496a82a911d24cb417087c11892) (ReplayFast.packedGroup 6 0x36ac3a990c88ebb176c8ca862d0ea63762365c5f30d9617fc6ac8d5f0d3a41ea365c84d23923742332c5db0bb236a20cbc4bd0d5602fc7618665097a02fc6fd84bd017e1b2c34691ad0f02065c03191890eba1eac75d8ea11d6617f40ed85db0f2d1eae05f875d0bae3af475185fd03b61e5e315889503b6018c8f6800d01011d7603191890f2d065e3c091ad097a02fc365875d032d1e5e22384531d5d1d768d6875c832f12f405f84a50d1a1eac0f385dd0f6a17fc3cb862b1d12225c10a90ad032d1ed62ee81e71d423a7c10a85fd241a065a3d5c4bd0d1a1eac7508e891d321e5c85a85db1d651eae34685d70f563a7c743879780b21e5a3d5c5d70d1a17f43d58e831d02076c020862b112a43ac87384e51cfd1eae2eb868d00b63a8c3cbc1db048216c23c0d1ad097a02fc365868d0e3a1d7475e8e9b0bfa02fc25281e70bba18ac44b90ad032e08547624197970a2c5c5c3819721d234742318575073200dc93d847a8ebb111c75e471d80ce47ca365c6af1d51199625e80bf0d5e3aa433284490d9607cc51546cb897a1aac05f8ec28ccb12f405f86ab0cca1b2c30b91ab08620054005859f07fe117c6558ca908aa3ac420c841b09c21bce2f894e28d97117c75c4665897a12945238ab9156e283423186650cba2b146e38aa30d7b0a0451546658aea11f443187e3221d19861a893568c17182c583865d15a1182e32c865715a9181e2ed843d2249181626b85e50dc50b3e27b86070e39039616780e4887317fc3164429887211c42f08429000210322dac2d5224d16c62ff8d288a930ef41c782a107b6091c41a45398b3a0f2485c866f0fda4e92293c6691f2114761de859321b5146606693968a130e7c32b8cbe897f183c31d442d875e15f496c441186664fe2205c3d10f450af601785e1081d0ae616b93e681b7036c15c8e64826b142494f403d805a04d401e804d008602a2129c2530892116c7f642539cd6110473240a9828e051470a408fa6ba07740e88e2e807b04d4005860f007a42940478fed089a3f7a01ec1350066183c31d802d0ec21d743588253007e00f402084ef05ca08d405495051eba10440f182bc815304d4129803d0066183c31d86b1008208d43ae8761007e0b94277800b005a102c7ae80a908220af621682bd057e3c42216cb3b16520854a5a44119f4e10ec7cf440b8c1e4292129c60f026a002c06d8253214a0ae622a8fde84a700cc307863b0d561ac40168e65245639dc7268e0b048a10dc710929f213e1cbc71e826b12dd04d6019874b0c1e1d740168087026a051ca7b802c833b04fc71041358c761a3406d83fb083a106c26a846f0882112473c8e6b1172458c3558dfb1cea393473b82170bbe190c32f88a5115222f412d925b1c5e061ca0781a9056a0eac37182370d7a4a8206dc43b0892397a047c4210882023a054c1d11ef900b601987610c1e036c016863b026a02a472a91f51f9611047e691fb216e1aac7cb8fd51ef23f5c8c491a500ca3b844288f2e826b002c0218e5508921fec7e540a988923f2c21b8252805b1d8401680871ca900b63b082530ec200b421b8fca81171cbc095402d8ec20c5c7bc80db0ec2183c01687c30d1243ac0db84f50c161d840458f9703b2451c8a8909321623b82045cfb5036e13d406d87610c1e458c7e691b709223b847eb86ad04c603643948134805b0154016885701163f3445c8ead0152458c7cb40a980520ae2045c1b709ea46dc770806b0286447c785402d8c16015440387cf01163b844478f9722c63f340548ead005a07247ab402d805a2e520c9c22d1b9902a60149243011a074c7ab8dcd04123f5423a80a8811701ac3e78807032607640e98f971eae458c6e68fcd041208b47ea8ead08ea00a4054808b01a5064e0a191511e16039e17590a081b71d840ce8f971f8a1d747ec80db1caa3b4c42587c9005e039c0c983dd80a60ae60ec807c833b1d8406d8e55033a094e09e8f2e839308b4964419d8ec206747e68fc50eba3f6406d8e551da6210487580e70066183c21b8fcb0c760c5c3568f791a623f5a0cec0330c1e47ea0c9cf79027a0c5c79741219caa050c78540db81ce1d743b087811f8a3f64019860f01b63e5c09091fb1f9904862f2819309ea40d47e584f91e5e0c5c7bc819d109e42340908408833b40d47e591b721823b820c9c5e523ea3f2c0908409108243ac0db8f79062e019c797917b02723c2a090c4711fa9036e07387610eba3f647e285e50f02183c06d8fcd03263ab42398409108221148758871024206745f6803508e61fd47eb81b71ef20c5c03381c9206e3cbc11e8ee100be124c20541b78c1644220cec4f5206a3f2c27c8f2f062e01947bc81cf23e63d5a090c7610eba3f647e285e503263ab43c080e701b63f3423984091096096c90d8f57008204820c9c761007a04867ea876101b63f34073875d1fb23f142f287810e961a7c2388409108a211c45188bd0326197c2da86e3056a0484a078f5682431d743b087811fb23f142f280e701b63f342388409108a228c34f81930cbe16cc42090eb0c1e452c0e78f79062e4d54797872f22ba04820c9c209042a49747ab40db81ce1d843ae8fd91f8a1794019860f0c761aac7ea8fd702c2036c756416188ee00d4453889081b700f487c91a51f963b848b480db1c05039e3b08c42811f)) (q (ReplayFast.packedGroup 6 0x17f4003848b09ae3644641875b240e438c68d8cc91129122e2ac854b09d200a4167c00716a900a62458dcb059e10843bd85530ef21564014874b0eae1d4421e8c831bbe078446f8d5e887b17cc41640298bfa0b3c003802918da07840f98d4d1ad625bc6d38da31a762254875911309ca36ac18b8d10805310f42fe848b059e1dec3bb863100521c762f9924b05ae4e4c3854029859e00a464481f31afd10fe63d81f31ae900a62ac854b09d217f416780070ef200a46e88c7b09ae07846a38ed318423564420896f21d6373c333843e805315642a584e9059e17f4014871d113e320a38ec0070aba152c3bb84d7183e1c7432b8655171225ac608471d9a8e3222014c96f1912001c38e8dd71a76225c44a908d21d600a48b48cb5221a336a38ec5fd1a8e1a34347895b1bb918c68fe8c6903c2229c6a486311b22351c346868f12b6363a318c0070aba152c2f9924b23ee4e4c679848d0c62327a21ec48b059e001c2ae854b064a07d40ef875b23fa31b46308c7b087a17cc92591f72726315c2468c4f0c63136423b8c10887b31b4192854b0ab213a464184d7027e307462c83170ed50b3e245800700820b3c2f9924b105a02240d4874b087a21342ed871d19e6077c0f88ceb19de18c41168cff1a02324c69d8035210121362458041059e022421e8d8303be42dc6a6471d859e02240a28d94887b362c873813f1a290b3e245854b0ab213a4167843d0e3a481c68a471d827e362a21ec40919fa481c09c8d14859f15642a584e90082001c2fe8665059e36a421e84e521ce346a21ec007109e2154846889b0072340c2048d9103be07c43ad8d5f1af618c46e88d3b1bad0b3e38e82cf109a214c00385fd09ca213c84685590a9613a4204843c90a7001c2fe84e510aa226c2ac84210aa6046428787570ef60df43bc838306321d2430a885303be363c69d8d8c90a704fc6a4484d859e1c743ab86650ab2152c2748041109a439c68581df1a1d21362fe8041000e1df43bc89bd240e345c2048ce5107e423444b86271a761a3483a8d18859f1c7433285590a9613a400382cf10a6135c26d8dab1a2233d442688c490a71c7416785590a9613a42458852937b439c68848538eae47cc2a984210ab214340328d1f09ee26f2167c5530842156428687570bfa152c274848b000e13e4272885310f20b3c26b89bd8eca30fa167cdab1a9a1afc17c82ce92df1abc4ad48cd8ef61de430e830f0e8122ee427908d08792116466862a8dbf2d745aa86dd1671102602082d527d6044a002c5db0d7e1d343138897211a22ec422840f08121b7c0028c7a918b35346c18061118925ae116848c92bf33546d1805b0bb644fa4adc77d0ef2097c9c248cd991207846b2443d9bc236bc21e8d069153012c91848a79b1a07d463d48a58916372a451c74d1bc1227e0f08d5e905b1dec3bb924b27261c123d5cdaf22aa3782245c6290f5620b4358848b098120b62f7895f000e1df41c3877b06fa061c416895b0ba635fc30982690ea63592416c82d0c2622466b281d91afd20b62f780070efa1dec0c3890d0ba51eae2f7895f1bb91e063c0866b0cde30b23c0cc170cd230523a9c243166918a60438c88800f021c00390b50f55122e2ae854b03921232003c087000e122c91e87808b6f15742a584848917021c00387810c5216dc919924b010e001c3a9860f105a120c24587690c7d20b64488c7108b636c2314c5b70bde18a431f863d0c1a122c964822d105a22e435c48918892110463a482d810e1eae0038780891715742a5848b1b9a1232314c087000e18a490087808c53152c2ac8d6e89170e1c2ae83750a96122c35882368b6f16dc043800718f211246da45b7800e021c22f844718e1001e2db82d1000d16de22f888e800f21dc63c80070bae31ea003c82d0b6e224463687530c2e31fc2a983fd030e152c3be855d071217d48788c850ca2318491e84d50bee480415a887718f21de4453889f114a22843d58689117a225c003862503be1b8c63482d71905001e003919f0c521c4c4b5482d830e224463685f50ca231840c087530c2e31fc2a983fd0a961df42ae838921e232142fb804f114e31ec4518643105a1afc641924b191e1f0c63448a78ea6185c63f90b508de3734104887718f231ec3d591709123114c447cdcb10ef061c2f787c890e31abc34048439ace35ec3ac85af1086225a431c77d0ef21a3434786811af1212601790e48ca31df43bd83fd297500163288005109121463bd87790c3a1cfa426c04b2481212e1fe84570efa15741c485530a96061c4258d6121e217cc6ac8d5f0d3a3b4c3ab91de9097115c2ed802f0ef61ddc2fd875101e608ec44b8ceb211a0b54422913b09aa4dc46af443d887a46ba3fbc77b0eee1fda423c7571b5121162ed845722bd20166dc874d1b751fe631588cd07b91fde16b94048feb1dec3bc873f0e8213d417587ce8fe31c446f147cf900a06da3e4c77d0ef60ff46d24747808e08b43a347c3828a315a132cba70cce2e92014c0290bae09923dac47708191eae3478c7a8f2f175c34786288f031e0463684491b311e0621d845518e11d763be87790c2e1a2a3a9c77d0ef6061c1fd85f50ba51b2e3be87790d9635246c185ff232a43ec6c7868d1a6d1b2e1fe877d0aba1dec1c485530a96061c36590f10ba617dc30b875d1b4e) (ReplayFast.packedGroup 6 0x17fc35087f8800b061c3bd877d01120ff40678dcf0c2e174c2f98dd10006368c017800700ea411481b800519aa014403e87c5211a3b4a067cda3011221dc6e280030002061c34a85f9019e356432885f31a8e3742067c00100aa368c2398caf011221dc6e285db000600bc25285b7000e07840299103119233543a38d7480ab022443b8003000212942db800716a237140f0909f1ab100166ba808910ee000c0f98dc4800302244478daf0002000e0018dbf05a23222000c0890002370c6ea85d700aa00146ee40bd83c202f2002c77d0ef2185c345868100ee08f43468005019e07cc9b940cf800e02f44258d44817b014c2d840558002370c02a8077028e363a03bc77d0ef2185c438405587fa3754003877d0ef6061c05e85f70ba617cc067869d00ee423402a40778c4201dc8fe8007112e16bc3ab875b1b21033e310807723fa00bc4318842817b188403b91fd1baa175c0038055211a225c31591430d3a218c30d875480ab3b4c14640018002033c05e80551baa32240f8908d02c20a360a38d831b2220fc9258cf282c3375400080bd019e015464481f1000e05820f8c5f90d1e175c0038187112e18ac3138b7903ea352432885f30eae3642067c0bd00aa17e46ea868f0bae001c0678897112a42343448d7f051a00140f88c6d19060b3c8d78c4f057a315a0f8c28d211a37542eb800703e2455c6a68d5f059e46bc64c8ceb057b08b42da41f19baa4234146800702c2175c6af81f1047a123a146c77b0eee1c720f8cda919b60b3c0378fad1969058684686d10f55033e6ea85d7000e189c3a587f71baa001c06787571906377c5bc88cd1abd033e3a587f7114502f602a85f91baa1a3c2eb8003000e36646b68c71017a033c846889716f2189c6a8874b119a1fdc40240cf800e0b3c652822d0572449c6dc82d5235e33e205ec02f0bf21a3c2eb800706ea0e0c6c381f521f6225c84682cf19863294237822d017e493c893405580060b446df400181120b4404485f91baa1a3c2eb8007000231b40f9862b112a1a2402a8d4d000a051c6c140558486123a002c5530ab2187c8bf807523320c3c47b4001811217e46ea868f0bae001c0b080cf017a313c15c8c830002423444b91950c4e01543a5874d119a3212000c3f30bf2001c26b913b000a000464288c90c6e318205ec0070d1e1ddc3bc802f03e6465444b8899211a207405e40cf819e001c139862123fa465444b908d0bf2375434786630a96156415e913718ae492c27482730d6a2d92067c00704e618848fe9195112e4234067883f09ae315c9258c82819f001c8ca8899103a225c8468dd50d1e1ddc3bc802f017b330c51d8a3d0cba28bc337828c8113000c6df405ba1fa0f7202ac1db03e60b44630400380060c02014c77d0c1a1de434040039b5e0154003877d0ef61de40c38409005217bc3068d050ba6004c9078681070e0dd434686ad046e37542388d7f0006338481b889122e63222014cdaf017a11c46e28409005236bc05e8473080e17f4238805b0d1a01540038d75087e10f40f881db092636346ac895f11560224809874d1ba100a62048daf017a11c42398055005216dc003877d0ef218c46e28caf1ab208b48fb874703be449c2f98cd51b1a0b5445d836480b71de46e28caf00b641bc8fb40bd881236bc01485b7000e02f40678dc5085235c434f8c12885337143bc842904c60362214c95b1aaa1784003877919a241bc8db91f7109e32ac84682ce819f02f401485b7000e304c34d8dd480b7101c3be838706fa1de434080d90c32099a001c5e100b6124c25d918b10de21b400188a1211a43ac3e88429019e16cc13a865e887b17f40038cd5087a331430c81f303e2314c66388ab0112431c66e8cdb19761d348e787c6880f015481b848b1a8a07cc2038c60891701540f081db080e319205ec48b0812015401485b7000e1df43bc86bb0c62372c30380bd0e8e32640f08407189d02f66608c8d03c202f462946078926303a245c68d00521aec6e587790efa10243188daf0916437484688970c0d18c612f86190d15181e6d785db0bfa001c67084071089122e02d8493236510f66688cc503b63302204cddd005216dc6d784090922122c003843d1b8a1a5460a448b805216dc6d786b3081312443be877b030e17bc20485d313ae11c46ea44098922102221ec4710d2230c2204c6130bde001c1c3837d181e11c42398d59195e47dc6ba826904862e82203c04123490d9602d8493222d01566d7805501e2001c9c984d916a901562a585591a0e492c2748054817b08b405e405580aa0c060148dc2859f00d43da40559a0e492c167847108e601542f780070efa1dec0c38dd1195e47dc6ba87a50ba6184c3068d5923de373a02ac47308e2492c003830116aa101c0438365193e32d46558c4f0eb201544c6860686cb363463d813b2292345a180d24b000e1ddc16a86df1ba10b3e01485b7145900a60038029114a17f4167924b087a1d2c180836521c608ec44a8c5721d601042fe863086030b3c9258cf5060204e46884301859e492c67a9207028631b2167c8a50bfa00a400386650812211c316889521d6139468882cf240e0c0463642cf8ab2152c27482ce881315642a584e9114a00a40038365091610245aa463189ca439c672440989ae136464184091a05122e452802906ca))) (q (q (ReplayFast.packedGroup 6 0x14079403d80c200046a081d5088e17f42ee86150fea1d2c21c81bb112a0bac875803c83e300046a08855113607c43478dd484b71e5c6d741959aca0c8c17c8b4481cf00046a081ed0c5101660008d4100b2039c6e581d51191039e02c81e91a0e23dc6f1802f000235041ba854b0eee0e0c2ac86112262378417382c301ce36bc27884dd17a6268c3e48dd50d7e179c3a7860517a2230431a825b179e195c0ca40e78026341c0008d411bc20b0c1c1837505ce1df43bd854b0ab217b42e984ed09b6268a02cc8f71bc6154c1be83830ab201646d780e71a46144427d90971aca0c8c17c8bdf08a611546e590351911039e02c88f71bc6039c9178dca81cf00046a08daf0bf61d44229823b21c6341c44b80e31a860114462405991ee016430f86111b961a24073845f19121e5e02190e681cf23dc02c861f0c221a240398d6501ce1e5c64446899bc6372c3a88d650aa60df41c185591a46144419184fb05f22fc409c88b90ec9016647b8de3000235042a98559121a372c2ee805901e62254344895b1a46144489590971ac9256e47b890d00b200bc03987971912039c8638d6481cf00046a08de31b96177407988950d1217ec0298143233e039c683479780e6462202cc8f71bc624346e587510bf600bc2a9855908be322403491ab086a426c6ee8dd519c214443cb9199112a3594344824900b206e2486c77d0ef617b468290a491ef186c47b91b1191123de21b813d1a45232684f8d649173139c68344d78ef61de49b74451802606243be877b088e10ec6e58daf0c2617b42e941998002350422084470876370c6e58daf117232e40cc8dd4807b18543bd877920d21d2427a842b088e00f46e541e9800235042288d9503d207444644451802600046a0877d0ef6154c2a5855911ee35fc0438c8903da074c6e58d650312453c3098d230ba644c42f68de11b5e114435884e91142135c22a8de30a2213ec60c44519b5e37542ae854b1b8612142288471156d23de0008d4103ca073c464cc8911063592462cdaf1baa00046a083870aba0dd42a58cb90472123410c936491774c149528bc4914f0cec3e248a58eee51d41c546e580260f4c0ff82a9208641040a793c70dca00949bd941291470f449e24157874202940ab48a18c7e183c015863a857b0af41a0833b169d0af659b8347167d0a3615e828c913f004c66680269133003c8964893a53a409485c46cb871e1b2a27fc4ff1bc522462d0879e87bb0e4c1ee488f87aa1e32437c3cd10dd21de1a590ba8a4f0f2429348719dba51847de486f8696488a436c58b25fd218e1e58d5c90a74d1c0e981ed1f0d21361e4911a8f430f443d04805870e2012425c3ef03d521260f281cf03ce38da423cf411e9207647134845a52e530a421c07f011d18c61d18630907f3d940ed8f46905b517c97c4819877a535240ad28707e120160008232889f113c98d47f9873a085c0aa47f780020e1c1ba828f046516c614785b08fa30e548fc47c7871e0cec9fc47c5a98640ac4bb47c387461d1a28ec56b072614723dac569072a14723d5d44d106d1e961ec91cc8ed74d9c440475d8952169a3adc66309351d662c084f08eab0f1ca6f474786a20fc238ec34b07f51b7e255846324cd1b2e19d83de8ccb07e406688148cc312ac96d465f8b064bfa328d03b12ed18de1da81628c630d2c8f4462b872a45e22ffc3a30bfd0cb6150832d0e2a4af2313c3952095181e82681528bff0aa41a582e28bf30e549a245f3879a0c622f0c3d526b5176e821835c8baf371c0b845b78afa16d62d085ac8b670a3c842401380262432109c59f0a1d036e10980db24bd16c61e790f68513206414445af8afa12ee2cf85ac81b725d414440138026036a249c44908be11547ee44918b4615821fec43b088e396a1fdc3a326e9036e1fd83fd01b5123e2298e628917113421d8e6086430c849c0401ba98a443a009c01b00260202237c183030a1ec221fc3a30cc110f613f86fc885315dc23c8b76881f22dc351440da6be2dda204c6d12645101e078938087bb0efc1ef4365868a5322190d06d16ed0c2636880f126450c06358863e859f0c248d342bd81f603dc58a428d967603e458841f18bba18aa0bac39f0cae15a43c34161808620f2067c4eb257213b2044c5ed112501f684792e10afa05d202dc03b081d01462be94188003021c00080512496051c3e1405589f2348a000c0012402014416b924b19e6021c0a18c6880a3000401785f51152152c2ac84ed247900be6ca8087028e3222003c3a1209e2dda002c89521d608ba001cddd092236fa000c089213e00140448877000600040038051005e1a6c2eb80551ad6353402980bd119208f43ae8da680ab000400280070006022443b8051005e1a6c424908d112e2de46a281f310961b2a017cd9f1ae2355401785e108e2016c2064051811221dc6e580050006000425285b7000e1df43bc869b0bae01446a681e116f202f444a823d0d12015423a8ca323ee1d1c2dd8ccb22ae1a2c6d34055800212942db800716a101460038003000a000434d8849211a225c5bc8d64800b022443b83fd00060004003877d0ef6061c02a8da31b8a00bc23985db195e011c0678dcf0c2e174c2f98dd1000a35642ff81e100a601446ba822d034a01f43e28321211a226c8d791c919fe0b546c6405183c2) (ReplayFast.packedGroup 6 0x240244bc57729bd17ce0c4818d0be5215e42b891b112e022e44d859f0032008c956808b09b5226e2e580192149102607b8408912f23f448285d712660e6c4538920912b0a8483c488385424b7242bc5d711fa241449987f5877a1fd483248558af216b2428c0f901f625022ebd2e10bad213e19f93f0908315f46bb84bd258920ce143901c900f04649eb479d8f3a008c00c812b26d51ff66ca905e8feb236c3e086ca8fe3168ca1e479d80460064095879c8f9f0cac198899c8f3b008c0088781021a1bac0c4818b031a05143e7838b076e0cac198899d079e0f444c389ad023616749a48eef0fda0bc41f488e71de2090c3ce47cf99d60bbc67246eb80220064011814b0f020434375812b0f9e046c686814519c51f3e01180190dd604ac008814b0f0204344a1899b01ee33c409f8ce28dd70dec0c480190046063437547818022008c0c6818705c20b7c37d810e8ea7052c3bb83b520bd1d464e6899f0dae274239cc8350a7644d2394c98112e21b5c4c1472592e203dc49e46eda83a20d2375c31928c60c6a344c3d304e11a0e15094388ceb12ac95444b989722b042588ab8897312e42568ade8c5b2bfc58187131531182e3058a4914a6195452b462981764eda245c493091618661fe8e568177005400580ba8c0f2cbc0b4460585524b5a301c207244d17f632e85d28bd340ac85c45dd8e6e1cc403045d3872a49bc1f0440b8b42102a2e0c3930c0e0f722a5c4ed0b8213a2242c5a30f3d0e361c78577285109868bb90b884530e4c1a380899ee23d2a014c0890c1a198c00f818d0022170c2e791fb04c200a4242822907da12241c68273053a0ecc48b8929122224cc28ac4ab116908a61b98229053a0e9c05c44858316063400f838b0a9a052c2af8dd3090a31ac653891084c3098414d83d10d0507362e2834d0552171c2dd81cc89ff1ca46be44f180de10ca272c395050e525226ed03b0bf1136e2cf91a28027004c81844d98026525a26bc013254d114600986ec8873004c96f442b80264fa2188c01327750afe009923e84cb004c969425b80264782117c013265107c600987388127004c04941e980261c920e6c01323b506ee00986748373004c41941b7802642720ccc0130a290656009911081e7004c88240e780261baa030c0130ba50096009802480bf42942e2846c80b7168c393879e80b30d3485d40558086106201ec33127a100e600080391a5e34f41608ce6807343cc15f82c319e500be0e781e518c100ae0008d451a56074c63240058f0209945d040038002350401780591b7e00146e5800303d2341c0158daf0bd210ec01c884121d6016c6b28061036e08bc27a803d00aa378a02dc02f00b236fc0028dcb000607a468380011a8200ac6d785e9087600e442090eb00be322426c85590a9613ac8a7805b1156348c27f8c1880bf0c940008d4103a6444c6b28de3005a2332015c01300b236fc0028dcb000600bc2f691bb1bc607a468380011a821df43bd85530ab2143427b802b1396174c3098d6503a6322402190e70272348a015c0051b9617b400181e900b236fc01780011a82152c2ac8449088211446448dc31aca010c0e7841d1afe13b43b18300800700146e580591b7e00bc2a98559000600ac3b0803d0a1a039c224843b04b63222015c003000a372c02c8dbf0aa61de42ac802b00be11242208c891b8646fc658863f16da52bc25e850d0a42311a02fc43b1b5d00ae0028dcb00b200bc2a985590056135c02a83110a1d00ae02c85530ab2143402c8dbf000600ac6f1805f01cf348c6f1837d070611440ca405f8056000c0028dcb00b236fc017914f1aca2da438991510ffe42b40cc402b800a372c27a80550056378a02ac77b0ef2183c39f402b80b236fc00184230e222d8a001c0051b9601646df802f0ef200ac27a803d000635944288b5f0fe22d6a01ec76109ee378a001c013000a372c0018ddd0c1a00ac27a80591b7e00bc0008d410efa1dec3bb877912b22d745af91310ba637842ea85ed1b5e00f43ff915105d61c6c3a48de2800700146e580591b7e1de43318b5f00aa017c66980030cce370c3588b5880ab198c0d7838706fa35fc1348752805700146e580591b7e00bc5ab802b1bba180c02a8857100e016c6b280610372017e3bc8b5f0cde2d4a02dc5530ab2453c2874055836e10ac6b2805f229e348a015c01316ae00146e580591b7e00bc0008d410efa1dec2a987770ab218344ac8b5d2262174c6f085d50bda36bc6928d07007a213c0db8d65229e220c28b802b119900f601d908d215a016c36e819a800b01646df85530ab2111c0028de30a1a13dc0738b56800b00bc0008d41000a07540f68d6511563222002c0051bba01646df8447005e1de401e88cd1aca03cc3a182eb062201543e740f380b236fc0028ddd088e17f427a81f1036d00f622385fd000235042ee874b0ebe18b46f08897112a42b48758d3309ca45a46838d2319c2038c188806b0ffa04c46b284f511560734644400580b236fc22385fd005e00046a0877b0aa61de42ac80051aca186401e88df061e22ac3af87491912378427a81ed039a44f4457403d80261dec3be80591b7e00146b291050c32062422386210aa615646f1850d09ee1d44612876527d217c460c8daf09b2341c0f48b56800b111c0008d410bba0754030803d1bc6)) (q (ReplayFast.packedGroup 6 0x21362ba94c89097073c0f38f86908f0ef4a2092088d0f09fc34392fa90630e4c5924807a052201a1abc2d906ad1f8621680388d1306240c586888f9f15a42e947bf896214723ced18f13391dc60c483a507d235946b1905e8ea306240c3884a8b731b6c36985b88e8f06340c383ab05bd1d0636885308e5306340c39184861306340c382e106120b7a392c5a11aed1b662d093108cdb164c86f4637a7360f7a044c3930111068e5c881a325f117ce49b88f91126245a298c0f129c514a61d694e4849b15a49ce42219dee3a3410c8f02842b162c31b41d784420f720bec7cf13360cec4d740c1842a03041a8817d03ae0db41e6879d031a061c17086fb02de246c2958924842b075c1e889370ba2075c1e883cd0b961d040be83cf076e062400c8023025608542ce824d12a22594389811b1e3e090412192ea849b06240c3824d0e26046c78b81cf1e3d09364c08275132508560c4824d042a1c4c4c981b102363c6a126c9650e26085608d8f24822b06447a740c18182075c1e88936818303040eb83cf022a05f447988f10312061c13a81b11e7e064447e417d83ae0f34480411592da0f341e78989130e1dd400c80230256046c08a87e727ad04561e683cf13120cac1508397076e208c3d8919b07ce3c8a060c1d7079e0f341e883b7018204544c189ff135626e42948994822b04540eb83cf079a0f441db87730b2605f44d68985137626641cd81f905421ec43f390de82fb075c1e7817d130e0f341e789890032008c095811b06560f9c797417d822a164c10a874b03ae0f341db817d0032008c126879925f21afc300866d11fa1b6c095853111d620bc28f94a68a6306242988f7505f23c9a298c1890486046c79044d98cc621c412282431dad09360eb83cd27b2240208ac2150072075c1e783cd07a20edc4bf89f5136a264429489a481831b4410a8dbd0022007c0eb836d0f26161c06085630046435408a83cf079a0f441db84d9049a26b44dd899913ba25344f48397054207e493e80a501fe1f64648882a849b008c00881150a62266c4d08941014a0934a654531872e1dd42988947131e26cc4ec81f90fc114c61cb8775030e14c44c489b1128607e493e80a501fe1f6493f8e8a8a630e5c3ba8187054214a449f898b27f603fc05287d91d163604746452985421dd4a2987e7269113660eb83cd07a226144b8897312fa24f49fd824da6f21f6210ac6d103ae0f341e883b7049a014410a898512e226044b9897f0e264a04a2a88e2842b09340eb892f0da201441e783cd07a20db426c87930b0614c42c882150a52268a10ac3970db2263c10a89b28a6326b436c89e889b327d44da89910be62692126c1d70e5217441e883cd0b961d041e784d9110609341cf87bf0cae404c3a389a913fa264c150859d109909364ff89ab137209344ca44d987a20f341e7875109b21c943b888570f7e14c44d686d713f91efe4db86d713351dc62e785cb097a1a2c35c4531873e0f3c29886d7132607e43b845318a6226a23b8c773076e1b5c150883111d24a744ef44d98ee222e436885cf0b96170c2e884d9252a1efc4ff89ab137226544f783970b3a07e4945866f13c11efe2e885cb0e8207bc32e90130e8e27f44db871b13d51dc645c85810af2161442b877113fe27ec4d589b9132a16441cb82148ee317442e5874103de1974442901311b21d1c3df910f12951d1e36b89ad0e26266a0f7c1ef13411c964ff89fb135626e44ca85f3872e167410ac1f925e5082e08c85f283af1c942e185d103ae1ddc105870710a23782105c1d70416211c4a7420b83ae1c9401c8747069e211c3b887770ef2061c4a9896712d225844aa839b0ad20a841e28d411afe082c10a882b27591d1e0eb837507e11c960eb83750e8e075c1ba83f103ae1c940eb88478312061c4238d65039e3502423c189115600aa392c34b12ca25542e887790b961d044b487131bc5075e0c5818d03ae0ea444d41d79156075a1f5c79b0d22169a0f7c6d713b5075e45788c107d60e8c0eb894f03de25c20ebc3a70022007c47887250172075a392c189030e086410b872483af06240c388c5042a211c0eb8e92918b06240c38e9d1bde074c74a48c18316063444dc89b071522e645c89fb13561b644f348b99172268c36a89a8915f374c457905e8e4b389442381dd1e7d07be1f583a7074606240c381ef067e211c71f81d31ed907be0c481870e4a211c0eb81ef1c451c960118011021a06240c881cf03ca1c9470748b98dae1b744f248af874e0e8c45748b5a7da1e22457c8ed126623f42bb93ed16ed22ae008801900fd226e0088019003e052c05c80269107269c4fb86d713f1215e4f889a50dae27ca428c92f12661b5c47e475f8676416a375c579099240bc3af851081170c9c1af40398bae170c008818b004617440c6885702de0434045870b11060fbc1f683e90dd60e2c3bc8039135a268c4d589410796167442894e10232046c2f9899a910723f404580230022215c0b7810d0bae006444d832507ce0fac1a7807f11da03dc455896712ba220c4aa48ab8312062c0c6818719660e2c015802f19cd226e0118011021a006403f88ab128e24ec428889a9157004400c807f01ee23c444dc189030e0cfc4238f01039e3bfa045c8570bae23f4045816f12662484476857729be0f2c1e1893709fe) (ReplayFast.packedGroup 6 0x13ec27b8f2a86fb0514708431b8096503a188c1ff04e10c2641d8861106a408c1df85910ad20fac3e74301881e235a011c65500450bc679584f71e5903ee17880f701f62c82178cb1b01f22efa177c60f23f600cc18042c38586066a176c6bf0e9e47720cdd3430335004600885dc839b00440e642bf80221b92009c01100250ade00887c8852f004422840d180220342132c011085508be00883108437004415f420b802208ba0f8c01103e107a600881e8837700440dd41b9802206e20dbc011036d066600881988313004444640e78022039a030c01100c10096008802480bb01748a94187809e323a060c191043502163378664803f079471e401983b238ba008c01f002213640604011802223c444d828112090046478801f0312004400c8187010a4e2a0f7c3c9206507467a281d11f06074c73641d183da075471c418d8bd21bf20c5d0df2056405a0bec38f108d02e698d844f1ff6115c735408f877252c201cc0dd00620022014c08f1ef23d5c0e98e54804715cc2e9402190a64d1c7a381e11ec9007e01c8029004209cc00c801f00460e5449b891727420efc2cc883520461e6c33180d30d1200f4480407f8b3e35da011c02100460a4c48240398042008c0c581890cf60f5c1388019003e034a014c2971265008e14b8933004600840c4818b005200e403f8905126e0fa4147941d11e6233c0ba407f805206240088019030e270c1f781ef1086258a01cc029004224a448283ef07da22ac147895b017100a63d2802380420a5c0c480110032061c492802300520fbc1f688ab051e01fc62d8dd312ce253c32b8962805300841eb8779052e2414008818b0032007c8c782ed087200e447989291266195c4284023926e0a5c49280290042082c15b88f102fa008c0c38d3f0b9e172c2e185d105da09948c780390e0e1e744e389c50dae3daa011c02107a6061c0088019004601fc0958e2f027a3c620bec925005200841058189002200640c6818703a20bbc7bc808f21ce45ec890874702f90bbe49285cb0b8606240088019030e01fc4298e3d0c721d8c01c834d0e52428409e8f2083a3008410585cb0b8606240088019030e07440e981d505de0f4c178807f10a618e43b18c9d00721ca473d90a11c420be448042f18b96170c00c8fd11caa18e48bd874700710bbe0e980290042082c15b8011003201fc2e785cb0b8606240c38853190e18e41328038856f008414b82730312004400c837d11d6359415b81d312b90ade0c4818b12ce1bb44ab420b853a00a62e585c3002200641f783ed005100862e585c30022006415b875307de0fb40108925005305bc03f820b0c721d44478402180421d4c01483090ee207bc177899912d206c44dd42ef92020bc4177912883df0fbc6c987fc805300a415b8021052e09cc0f7831b061206240088019030e26bc1f783ed115625644aa431b84e60a5c01082b7061200a40f789050032008c1f783ed11561dc40958d9305de34820f7c933231e0ef40f78573122202dc45241ef872a0f8441b88d1231e4e7436888a502b202dc3948039110647e40f7402982f20adc0c4818707de0fa41f688ab0aaa1e344788c5b194200a46564309856e459c0c48019004606342f983d506350ade0108295056e2412176c14b0762417a15bc2b70ef2008414b8273231e052c1d8905f076e24cc1ca83e1106a40a43f042b7926e008414a8905052e09cc49988f90dfa20d4811929d122d082e3c0803880430a5c2e785cb0b8606242e880210ea60fbc1f483ed12be24cc47988f90ee60e7c1e380b911561ff482f89371aca0bb412489010416422a05cc77311e600440c3801f029634fc6c980b911da32dc18482b711f9257e66f8ce120bd1d4e14b82731266241447c86fd106a40a43a9495d80fe322218dc31b06321cec09647fd87d20fb43fe46ed8dda4e824adc297126622ac6e98657078e23cc14788f892b301fc62d48518b8617443838851202122960c5818710830ec411c47e191f21d4e85c891686b7167c9fb4297852e4aec14b818b031a05e41f488a4852f0a5c4788011030e007c1f683b3075e0ed4482829d11e602e447e88ed0672064474b80a5122221040bd429787de44cc3a987e123d64b3c1ad83d3052d1f863f091ea92a7132489c95030a1d25466e6804b09dd25361ca803c929745fca5b45878b0e1e4a3cfd2b726061e7a004c057011a00224a3c2af2601250e2fa88a892831834926493f80664ff2181c29120b904c6007800b026103be186830301dd24f630685ef231924ee1cf8285290e1e1a39cc3bd29aa1ce4a584153872620d441b90290fb630e409c815286230d3418848df84ee237a453c38f114d055e2ba815687fb11241fe451984f2146225dc579097524be1d2938690ef0f3443b49218b3a3b32402c3751009246e0008d26921b000462e48f7800234aa475c0011a810b4e169815b0221238e1cb944a856f086415b42ed84920bb21b4c3c106d10d861e99456812b052c04a424b86c2092a188c3d30621237e1dd8f60919b0f0ca2c48c9866e4a12117c34d045d0b3600082cc918b0f0c9a548c18ad228ea45cc3d1262922be0ff921e913723cc139889b09b30e94a54424184e6136477582411f1522ae0c5818d0ef20f441c5489b920a23cc139918f076252a242bc3d7071509165c8824525f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc9f04103852615a41e7859d03fe22bc8558acd10fe1d7456d40f580722a0457d859d0796247c50a839923a62bcc0818aab07c220d441b902920461f6c9eb8b910f321e6c9fd80570c022b9c07a8af90316196c57a418b8b3a0f2c811879b0cc64b3c527946d159a045c30184bd0d660db41b880e70c26507207ac3f307320f8441b87db0aee4e742e98d4f2702190c04680f50b71040e8e98af3142a00e45408afb0206371c57c4103a80e293c2e18577079e16741e5829301ee1edc8b294e115ee1f6408d90ab152e0dc4a1140df8fae2b6a01ccafb0b3a0f2c01c814b075a037c579857f02062be43bb842d15ee25e454b83d30552410c8ac8a4f02de2aac6b48347072220d4a0593c90c0e408c062866302321e64387906103820a5a081c59d079605bc55593a1072a00f441a8837152e40a481188d107a60aa49eb87990f360c7408c870f0cc60c940c5832315ee06fca428ae724b2040c2e88acd110a47e45278af503fe0a44083809281bf00e457d80df15f24cf48f140df81be2bd40ba8aab06124e820bac851149e05d446788d120521dc49a48a9681bf0fcc2b4823d0b3a0f2c48f868d01be2aac3da85d3273a4e842ef88352052408c5c887990f361afc300851d892a222a06fc43f23c500e657d8a150072293c1ce91d315e6037c57c851d15ea194c555865ba03a2b6a329c42d15ee1e3c57389791e962a5c3ed87708a3b037c57c83af0072293c1e582a7022e147206fc039149e0ad448f80df15560a9c2e1caf510fa233c81192cd15b50a9e1d1843f108e4d5a06fc3f30aee0e742ce83cb0eea4ec42e9939d106a196c329820d2052408c41593d70f321e6c06f82f70d86180415345718ed636b228ecacd28da2aaa0c5c34d06a22a5c0c58aaa807308f42ce83cb123e0eac519885115560e4c1f08835106e40a481187db27ae2e443cd857100722bcc28e8af510662b6a28ed2cf052241ac57c403987e6147480c8495007115c66a794ab15f215d42b88acd0b862b9a428c28f277221361a8884786962bdc4bc8a9685e715d41e5884d05e652aa421c28714651efe3df883ba5c22be23dfc3bd072a1efc57b84ff152e046c19887e10c0d1efe3df8a81072a0ef41a3948512ee2b9c41b920311a22b348fc8af50db229a4519827b0ffb063456d47bf872a1ff457b833d12ee20d441b9029104623443df47fd872a13fc54b832712ee20d481490df0fc3166c56d47c9a04640a41d880b715b642e49f28a6906062bd23dfc3b107361b5c43d8573159a02dc91d80f115b60b2c85c818f14d207fc11c47a586da0c723ceca810f6e285441b94210a6a2aac3c0c16f15e51dc63f388e11b2e4f5c387811910dd1d6e14a94228ea317c420b44d38e5e21ba073c58301ce134a383c6fb0bfd1bb6395872100c111e61c981250b2e181a1f9c47907e50806101820124d518e689785128ba302b40598024896b195c49d447b8676136223cc533121507be0fc81ee88a3162c2648701021213b2214c67700b5092e12582fc87e70fcc49343f983620bfa1f9c70707e50fd60fc825087e70fcc23c8451085205bc49c8791126a0fcc1fa892287ef0a3c31843f588161c3c2cb877307f20fd41fb811d0a0221cc40f857711dd10a61f98479085211464df8523138110a621483f302de11ea214c42908a20fcc31c84b50ba2272231cc3f30ea2273a25ad0d5096a15dc49a44b58eea0fcc1fc83f70b3a0f2c40f87e71aba248a228c52507e6248a0abc6d502ad10a623c890687e711e4483816f08a21bb431c875b11de0fcc1fb87710852197447a8939280e0f2c25a475ba1c21d6a31cc6ed08a223bc31c87719b8e24d2376c6ed08a11d6e3ad86ed8dda242a3adc92b0db2240c1e184b48e5311a403044518b3e244c8ea8729094a167c6bb890b0a6e05bc4778931123243542cd8451126a1d04433447988f2242a3a0c8d10fb64e043a0888888f314dc23c45e98b3e44e22e1c70120a911ee4a48523128911e623d84791216244c6bb859f0a46248a23dc92b121624c448c84af0b8624e427f89030772242c48c84af07ea0fdc25a859b08f6437c49c87eb0b4217a23a9c59d0315170e2cc847b87ea0fdc2e1447988f211ec4954433886210cc2dd800b0835172e20d94ee88f711ec2d093110b951746296852313c5172e48583bd123223ec25385d0896b24642e888fa88f724e43ba847b0e524b3c2ce890b11ea172c98c84b48b970fe41fb85cb11dd11ee3948939121611ec376c4a7123111ee376885b106a1d4c1ec83f307ee11ec04e8171077e496436588fe8ddb1dd43a983f907ee1bb23a9c57312691d46291853713d91d1e20c84170016484a394c91d0e0f14b448546ed8b3a150a25ac537126111e625a8479126a17748c746e5a5c2463a23cc3f307ee11e225ac4b512151a26255849a8c730fcc1fb84388be71c3c95e45d1819a17422f4c7bd0eb64c2a23cc3950ae6195423c91f88bbb0ed495d45d187ea0fdc2cd90a902d5173e0a881708b9715d48e5910e8b874f94333886889ef0424a7144d9872a25da22bc347290911461fa83f70936198c86c892b0cce24e2227c65516ed10e632a842888571b44028440f8746441a1f6cad509522b8a108cfd11ce207747c3410fa2ca4d843414045808a50bc087420d86ce084410692f502a90fae14287be876f) (ReplayFast.packedGroup 6 0x177c1f5c6e3117a0faa1f9c77b217d03961eb877903fe48ec05b83b10296039411c85bf2556012c0d540e582960ec405b923b0716039411c400f801e1072004c3f30011121e1f9885887d70fcc41743e387e61eca1d9c3f30f590dc61d2875a86cb0a549ba43098786046c17bc0f929c10bce14888ae857702dc11a40cb851e032a153c331253509b61548d8881bf0d2c06f424d8c461aa211fc86f298221da0d6c0cd1d91062e811933a82eb1f9c3f487b1105208fa0aac59b0cd6033485c90a70ce9054e23190b9019a19bc9514115a87e437a007c00f0801032e1a893b8807300e4970815300720ecc95d811480731f8457c8153007252e457980cb0f7e05bc55540cb82a628540aa8aab077a05d457a818b14d206b40658ada835b0e843f390290fb6234441a93811a9e22241f083df0582027413992111501032e0a983bd0412247c0b581690192032c081883709ca28ca0c5c27f0ff9055650a815300720e940c58a69051e41ac3f3815521be2bdc54b87b70c622a020c5c23d14662b6c06b8abd010e033403d8e0a82ab13fc0aa4175942a0e8401c86d914d20f1c0d68aab031640a441a817507c1062e01c86d9031629a20d6c0390db229a42bb8153074a0f4486c840b052a19dc1f88adb01ae42e406687e70fb651bc8b28a8106a20684519863d2342021c69c40c780ae031c081418ba1722b6a081c7db11a2040a0bbc1ff07ae19ec1488d09060505d613d8a3282a7054c0ba8af9076a05dc95d8af282eb1dcc527817515560e441de8153007205dc579857f03162bd414294d50cae52c441b88390ade234445b8ae70f0606b453485a1261a198c35284a50b5906b60fc88df11c6027492c8a80831705dc57981751556293c01c86d9031629a20bbd1cd02eb054c0b794b915e5054e3f0817515560ef40a98a15149e00e448f817715ea535441a883720521f6c0b58169035a29a41268af325764c341d7867d0cfe2a049fd80e715cd09361f983bd29aa20dc3ed82850aca0fac41894cb01ba028400441ad949e05dc57a851915b505de0ba8aab149e00e456d81ad14d21b640bb41ad877a09dca4d90b882eb054c50a8a4f00721e4457985930aca1e4457994db159a2b6c88790890eb9054e50a8a4f15f205d45558577077a52c457a8039031629a436c8af3035a054c9d8418b84ee1ff20baca15149e2be42bb87e102ea2a040c5880f15e9062e57c8a1502ea2a04a158ae700362b3401c8adb049a29a4988854f031615dc3ec88cf27021e1407886d1232509363b983c721721f9c81482bb28a5062e56d9029217209320baca15007205d40c58af504da2bcc86c866315b6234c2578abc84db21f446c88610aee0f8c56d418b942a00e456d818b049b29a436c817283170e8c3b9839d047a0f1c0fc90b9019a035c3f38edd0f620fbc14f8d8882eb00e413980f520521c740aad0df152d00e657d803914d2224c56d410387e60e842bb938102aa47e406e80310f9503fe1e587752052408c17b882a81bf0e8c1548d890ee100e657d803901fe4b8406f40ff95f600e457c80ff149e040c57a82831465040e527810301be09cc1268a8102de2bcc2b48371074e2a04527942326ae28cc0978a97064a0644150811b20f23c6457381a524da2542081c0df02062bd41428aab02ea1e02081c2a7049903fe57c8afb0072037c139818b15020e6c07f8af50206210c555410383fe0f3c85588cf23f2170c56640ff95f22bec01c818b15020e6c06f827302062aac07f81ff07960f4c8558a33106a0ce41ef410382061e020c5c0df029609cc2ce88511556062c57b828104da2a5a140c3952506406c208426d900a410a0c5c85115560e5406f814b041603fe01e8a9681bf037c55580ff035a293a07fc18b15f209b454080df155628541399443159a15d407f8ae70b064b4207fc0ff27f617043ec8325064e0a02136c18b15f2285406f8aab04e60ebc1368a4f05e6045c56642f38796367488780a505e60c943ec8281a8122a5a136c18b15f20ebc06f8aab142a0f2c519828715ea4b3c1818d5b15e6027457b856b06c9062e50a80df15560e4c139859d07960a0452781ff03162a0491a879b0cc609b4835911906da0f74855883484db0f2c3f3883717220f7c062832704da0f4c54b428181be093655581ad850228ca0c5c3930b3a0f2c1d5906b146623843f388370f324f5c1ef870f02320c941979217152d037e50a80df15f2371c0b94115a3a62bca06fc3cf04e60e84a038a4f01be2a0407a9383152e1edc57b834f281103d62bb87d9119e1fe45bb40df879e09cc1d1884d07e100e657d803901ea037c41d891f047a2a04555811515e616741e5838f07c220d4811879b0cc640a45c8883711a2062c1d887c9159a47e457a829128221ad20c5ca8120ca2b9c2c28aab071e293c4428acd15b618bc24a8af5097a28cc0c88f5f035a49948938486822b0fcc2ce83cb071e0f8441a90230f361e643009029172209343e783090f6a1b4c36d851c81bf03d401c8afb01be1ddc1d38a810316293c08a8a3328ce06441f79416822b1ddc0c58a4f074e2a0451994670229062e1e783a7029607fc1479351125e0b3c0c540df81ea1e0401c8af901ea2bec2b485b901be2bd22e1c1ff051e487a2dcc56905260e9c540935703160d3c1b8caf710f623443ce418b952e)) (q (ReplayFast.packedGroup 6 0x152231bc3930c6d181e1de860686d30cd41b442bf87560afa32fc0f729c1190614391e68b6343845f3458181ba0022125c3ab0495154e13d91e6890f0eec13b93b0860b2b7c532866915c9090e12182fe8513443c51f40f3959219745254041a6fe1be403040298b4a47340148041051e0e940ff85808083473401485a50fe60a3c1d283cf07e2010441d80f306e21cd432040f3805201048e685a50fe60a3c1d283cf07e207fc07991c3059a4aac34540f381e600a424391cc81e700a402091cd0b4a1fcc21f80f30f5e4a441e7828f03fe0e943fb8233248a0e2a079c0290082473421f83a50b4a1fcc14783cf07e207fc86b85b1276e19e4005879d0aa60e2c32f82328083473401485a50fe60a3c1d283cf07e207fc11e83d9041203cc02084c30962370c7d7838b059e0c1c1828f8110ae401479a828900b903ce8e680290b4a1fcc14783cf03fe20540798487851e0e941e7835907e103ce14783a5079e0fc445c835101e61ebc243479d879e0d4442990c722fe143a39ac3cf051e1eb49a881bf1f2a16ca32fd049276d121e1e7828f03fe0e942d987f7090e3422225cc7d278d084650288931421025652d889314f900a68e6802908960a542d282110c620aec44a84c90ef2168c8698173012a496215dd3af02e508468e680290896197c14a85a504221e743d6884302e60aec41888830e691e7614a83a526ea43841ac425394e603345724211a39a22e401482950422021c06b82530f3a222a44dc84f1475225644a87ad11262a4c4bc8ae0910714d426248438ad21e023d6c53516191b0e5878a9f12f22c2a32dca230cde28ba225c44b0db614ac3d64527913629ca262ca6f019a2b82225d1cd11721bc21f4ca6f21722b82129ca23145e224c51e4029a39a00a484a8b27042243842d2863f010e12e426286c304833fb4735844b1ff50846593909522fa1cbc1a78071284900a60148211239a0e9412983f107a20f3406c80d704822252129c211005216943f991cd07ce094c2d190e111061e32014c211239a0fa4a4783ef010e473432d8028842308448e688b904a7149c2d280870972131442b4211a39a22e41f780870053149c01482110bde169425c84c50c76184412945278a4e510c421489ba1722b92421ca37144628b451e85671085149e51b8a23147a230487a8526912b2974537897914e52236a5290d529251cd61e587c885631cd41584871a16a08ca0f9c1f303b23e1a345c1bb1a1208c2320c3cf051e07fc32083590fee4a1a2c0d20b02e50dfe2c0841309d50aee40283a5243e48ec15d837f06f20fc492b923311520d6435a85bb21c21a2a0e3c1c7256e184c35a465ba1c2196c1088edf005118063008f2e84830904438488b9dba382c0ec8ed690af215c7d74815900a0e9440a4883874a03643bc83d107e2220c1ac8203250d220e06c8c9704dd190614783a50b6241740df8882808707040214047851e07fc1d2804689231de424840818b464cfa032c5bf0c81010e39e831e807f132401f8065010100fe021803f09d508de11b868480cb019403492ac910705cc43dc5c302b221d609389468e5744bc05d872a808f16cc023823290e71544288472ba85e04aa2e3cf751f6e07547a7441f8e5600cc31d422b8086107a108c211045639540f08f78824302a40904551a45e1432129c2530d850df6a40814706f915162a285510919020e2df85c70c7501060ff938d010601049ac4869a44a144a430cfab10b23fdc34b8ffc90b31a4c34e8ff88f7305343dc4565817645ca079c3cf074a435c2d8856520e241bc8ac80f28acb0f3c0ff93b721ae005c2b248579f02076473544f38d8e5002094c1bf025213ca429c55928660e2a428c2a101ee5142426c463019a352a423c4c923b1210e25b85269077168c988419f8756067a04dc129024e026a41cc3b907762972419d12f0185183e307941a90631ecc254882f8a6a2b82407cad709522b923fec4c90a1a01cc89c46d58daa4e723f8c73b063d1c7e53c84ad14f9121626485a30e4e1fc424290470a19011e0239114847743fc38f8aec815f075411d409b813602bc01247e5999e284c07b8a7e89631f9425884a915a11f9656f84b715911f8652f90b9154d08de10182368c7b1de40ff885686730ef4a0f432f865e18f4512432f86720cbc53a47cf868e51ea3e5cad50bf22a423e4c5930fc91efe64b878c8f6b04a409380248f6714d456947ad95b2224c533479d8a6624523c0ca7111262b8a3b5c6cb14e91a2e1d8814b07164cbc0ff868a8eb7151c90a471f96161b7454346f18a5614d457646e38a562b6236dc52b15e11b4e15483228137026c012422b84560842361c0d9000a400216cc76505b21db2359c00126c51aa6797813d1ca91a96267851089d3480490c84e8832b017c2b0409b832a026a33fd09f24a241ca2e1c0ab0b8508c60ff8291046119ee0d882fa8cb74adc98188a28ca70cac44a463d864e289a301c06f0049007e00f8f468c0304dc78545df83761ae22e9c1bf20c1170e05880248b731c7c10d45838d9203ac200456b8cd619d22b2d07105650bbe3b482ef0edd153e05d8f94890f41c437843e387c6121a28ec5690b4e21d4442424b8fb64082115c1f5279d089e113822b071505961de8331023605943f587e92052204c4148835049514662cc93c8892b) (ReplayFast.packedGroup 6 0xaee15d8038841b443c10646c1a172456c6c242bb8b4a51fc15d84cc8423084450f46b58e0613b213ac1f904ea4b9a31ac34d284d094694e88e111ca239c40987ed04a110a60668ae280834dfc393842900b619cc02080610c6a1d9233ad0b90fce1f6c3fc86648c03033456f4035819a00d22f2c145027e53822e0c8b929710ace36682b2815302a4300454b8e46442a29fc3bd108912d61e392ae8923498c35a446fa1720f8e3f387db27fd0f760f08eca83630a840d89209024a4f0a063c3bd0dfa20d441b902902d6031c0b440c9877a15dca5840578192015c08141f5891242f4209872883bf0dbc8e041dd87ba07740ef81f51c7107767c181dd1cd90f767e78e5103c23dda1b1c04d08350bd62b984b4825b01cc096413182621c3212ad43b269109461e5877503f219bc06687b105ea0952122c8e10fce09120fec8312149057e1ce815e82a716740a941fb899212420dac4c90a95068e86f81150fce1d3c0d141b3802e002c9e041a390461a2a0c5c20720e905b60b49029106a5352070c8350a7e522a004c59d07260efc3ba83dd279220dc333846f0011028e0c581a2801316741c98575077e0f74a6486070b8220d405180dd205200240b5403584fa19ac25584630caa15cc3b9859b078e19d4128886710d60d8c0fd81fd10ba234440f87ef102e198496093a702da093c01a85e50d8203840d981b507c520ae25592c08ad703342b5418587421b749fd906d274d060e0c1818510552206333882c85eb0bd449042798956166c13c436b86d642e242bc59d0eea1a0c6db47158e2a4822374c1b11c010ab639182a90dd20ab496393db296507c60f88d7c90a734242d94177874a05da2fec5730bf921462ba8659014a443c9388660908707c43d3408584ee021241dd2470471186624986189063185c84f826a905f17bc1734819864a13622fec277077617f2408c1190e7617a2407c6d109ed1f7e0a583b10c791ee639388908f671cbc9eb87af823217a2213c811105212ca161c5e705851096212842707c509b61a6826c87b70cec1c783da87f31fa441483f886cb0e941b242db85420b6a38ac7ed11ce4ef2375c64116611b8e8b28a888db70d2c8f2467b9426443c52642db87820b6a1c4c7b902250b6e19a867a805300a4a5c420d910a28720e6c7151e7904a61df80f5072a4cac07f820d16ed03d641a80f52761049e105838910a5041639783d302960eb41a681cd05524dfc42b812922b20184093822f2756041401282e1040a0b6a254c66721150a9e1de82a680531694014817887db3d2c565402987da1b6c45c802915ad0fb601483ed0db62b44564888d0fad0fb61f68029159212b455b43ed895220ec0148ad70b4a1b6c254829307da00a444685910b4e21fc81490df15211b6e01487b286cf196414283668d07131c2a1457187220e3c52045678cc602021b3c39128da0d9c0af451d872e1a0c15081910e1e516c16343eda186508a014c3ed0952169401481790b4622e49888535186512de45c817880530fb42d281790b26159c2d3887f2052437c2d184a9262212dc01485710a3a130c43686c3a1c22822261d0e1153d00a601490e1148512de870880e89630efca6a43ed87da12c425b83ed098600a42c985670b4e221c3e0888111a22c244218a5910322ad486a86da898716940bc83ed096e00a42c985670b4e169443f84c30d86408c966885121aa1b8a361c88111a21f6c418880f0f5e4cf41a78a851f9a0cfc51b44b787da1f7c1f691d325c2164c44088d110fe408c014884310624b3425b885087db1b0c8e980290ace16942c9882f0dd6169c52581790b2612a41e78293074e508c97083ed110a233c81494c7110a233c1cf9383152520be36191d309521694417817890b352fc559482f8b2621fc81490df20460a4c1d39423105d068e811902927ae068c08c9334905f2a849eb8d970346046438793348d8720bc2d286c302f11bfe1e991068de345ec9ea46c3a3a621fc814859321be21b42548293079e2204468887f204640a401486c31086068c85581bf040a1bc41d38585036e21d40b1802500921bfa417c5930dd620ba42bc34d242d214e1a682be857b0af419f8bba901f21fc81490df15350936141824c8fbf164c6d686eb0a6a30ea2d8c11b0786197a2b1c29f20ed09e613c81f9078e118c335927282bf443c052815e84470e7c32e8773221e02943ec87df1c6620ac405822289670cd41fc43c987921dd4a3544a98952298c8e685630965163e1f78ee08ac7158c97f9492896712a48e6858f0966203c45c87b28b1f224c56444b38b260f1c3e485a7019a21fc61a902921be16c2254c58f095212cc55c4831960e2214529458f80521cd44188a71147e14742c78a6490631cd441891cd117200a44298b0f14b2164c28e48538052159c2c883c91f2219bc428ca4b0a3a2b8a361c6c3110a290a421cb0f110a2962418c567078e220c3e446018c023952325c64b08d91fde32a865916f91ebe50c910f14a50a261448a048f5b28448878a4a8bc7178c502479d943e029452c475d8cce29b2325c64b07151cd68e6858ba5fe162c8e94479878611e2375c5670eb91ace2cf86ea883f107c31f469f8d3e2162345c39910a10b6e16d86b2881f0f34207462f872218ba33cc029007119a614793b8839b0f4c0e64549864e))) (q (q (ReplayFast.packedGroup 6 0x5241b983cf07e205246e98385029a0dcc1e7823d07b2018c104844b278e08cc05a93bf0572227c049806b00da01bc05e80cb03420b540698ce919da33dc62a81d92126200440e828b0d1a1a748778cfa81a7321c09b8d20817b4f1c05a838506e608cc0a6814b0ab608f4a089201035604340be87590baa0a346e98ce919da33ec62a869d0b9202f2031c149029a052c069907f001601b403194bd034a04346598a011442289407b8c9b0441034e0a7834b06a2034c0a48385029615541e7800b00da018ca5e8269190e1fcc6e381b3262206ec5c78cb28377289c4bd8a388367374c2af854d0c1631342468941132e28dc5108657147505261478293230e41fc12e828f052606ec1e7826303b60a0c0a4837302960e0403581b30c0a162c86c87230e861bec972414986e60e040a4800b27b61bc48eb8c6685070b142af83730aaa15341c090bb0f4e0a0c6e9814900161bc462d8dcd28ea12343054149a34a0522141c14d273e0a0a162c37302960e048914283947a289c5b7803883b732542aa855b1a26143a0ddc293051e09741c0814f079e06ec8c39053063105060a08d9283770a4c1479187029a052c83f92911186018c08680a882fb32cc0be800b113d05f6659940f02ef265c63b8c5f03b6318a0a4cc5b241e319a060c0c110da06da07ec51b007103062ca85d101820f442c4859b0506052406083a70ba2165432985a50b0a0cac08d88b9025e162c07e85930852064478c40fd8b1622e401c817702fa1702060c149074e17442ca86530b4a1614195811b07360a841e185350b3a4f5c08a80fd0fce1fa40148039104620a417d82c501e2058c817809d0da21b9c37b82c7035e1654195858b05b6073c2e080c1079e06ec19342c58542046c1e1832b27ae1fa441482fb0fce208ca3282c503a6162a0a4c5d10236541c0a4853509521622196c53b256505261e885d10b2a16242cd8149050715a408a832d04df1c3c13780388293541c2e8832b02360e6c15088b9025e1a7c3ea8821119e50b42c585a7050603c416281490d990a0e91d86cd0506164a34fc59b291519e6a8381b70caa169a2c0c5ed0d750c860db83210b2105ae32a832080630e8422783212666233c0189029030605a42c0816a8ce31a7c43086990d42401a336cf4303b238a2316c59b02d118661e9873d0c310bde2cb811d05ed00a6014862c8ba700a436745d180522a622e0c02914d516e60148aac8b4f00a456745a580522ba22cac0291505164e0148a508b2300a450b458b805228d22c4c02915b915a60148afe8a6b00a4581453380522afa295c3cb0b3a1d0447087e71b2e05a438787ae8a3f0e841cd8a0689fb1cec41d44cd8e6e433a25cc77b0efa018213dc39504f60d0ca0a446788ce12b61eb925288cf16e4986409186da47fa02bc05702d1006e2ca83bf0eea15dc07a801b2052408c9eb8b911b2e4be438b84fd0a86024424b8466872f120c92440c18052208c4048a8314a2030451a42bb8842143a0f2c56f296106de0148b00814700a45748aa915de1e445784029a3a612e42d2859302f20aec2e080a3151612b401482f314820f3c1d3858b05262a2428f8569073e00e42958a7f036e21fc38f85a6836f06dc9c18a74814714d42568029097247341cb85690e6a147c01c839b05260bcc1d3859128fe1324266935701460c94410887f0b4e14cc25287a50e52291c0f282a1032250c229ac4ad0972473414983a7284613321cbd1cd0972162c256802905e6295c1cb8293079e1cd43ba83cb0a6a2a7c19582a10cda046c3f387e921161ec4414866303ee49d417d4535a39a0e9c25c858b095a0a4ca1185348a1340a443141b7a04640a42c48b9127ae4be46cb80c50232198c38793cd0ba606dc43a85d0897314cc560851f0cf221142b487350ce2164425c8508908b47342998845099a43545624845a39a00a4295858925fe2bba41fc66715b119c62e086708e6b17042998ac6895b12b42998a60895b1cd425688930a662ae2256c5c1161e2b942568ac690771ed42884831953e1f44548481784fe0632063c0c9018d17062e091cc8a6b14d458547f983fe0a3c42947c994321edc58245c18b820aec3e48535150d1f261e894b921c2168c3d1870f0b2614d408a8a9c8dab033453e45df94220334502454189f6385c78a81e11e2510a6893926502c50dfe2148a70864f0a4483941e586fe464c37385de829307940a441b1872e064419f82ca82fb0f1c0d84175a41204941c7817d064e0a840ba43f588c60fd224dc5410935031e13f80c68bcf492441d42618b36098213ac3c104e9089e000822685670ef43fc40ed81da0aca0bac3c102e90b0e2b786d48337179c0cd4037806e0b0a338ca590f92294a322c0f129c1119e322867108ce22c23fcc3cb078e2e7a3ebc0a514851f263eb8a4a895b15a41e380cd095a1f223d2ca93095a2a3a3cec79d15ad1d7630d9196844707e411145e1860a19bc3ae426d8f4a09b2243d02b090d17462e8816289c7138c2f0467b8cf62b2a369c285050628a230cc1c10da5171e1eb821b04b24aaa247c5c7091e20fa249c6550cc1123e42585c687fb186424983fd091d08be8ac822e83e74df40f994691f6d1ca62d287288fdf353ca658a568e5334d451547238b7e16ec3a4422d845a0b9215dc51f05751b3679383ef1e5d) (ReplayFast.packedGroup 6 0x172a137c8bb1e2109b6a77804d29c509a638481110fca08ec788421d8f9e087455840e989b603a4956425f8762513a12ec42704e9007e00f8f74843f0c045bb40318742087c01840098d0e0022018c59d0eea15d432a83a1110200c2036c12f238a01b20f6c1ed1c0e3b540e98ece83db07b470081d51bfd07b60f683dc84b33d7c7bf8e671c690906120845b08b21104731424f8caa1032101c3950405091e5f79276845f0edc7e4422987aa210a110c36d2671087e2ce9062843b0d0c1988b48841f195436f844e84071eac2724201819a4a8c25a41f7870a08020ddc597054d06ae2d0837903fe080c3df925282af10c494f86171121053e1df8bf2829305240d58039029e229c557414f835600e42cb81492a0e053c584840b0e1e045454d84ff02ad053e0d58039029e2c1c0a483cb0376225c50c41bb82de541a0d5d50703562abc10f81bb1536046c1e181ab155e053c58381492a0e15dc07b810f29c21c3c2ce840b1611075e26484d1022506ee0d58aaf2a0e053c583814903761cbc1a7816f0ed2102450c41bb83562abc0a4814f160e541c0b787c88357541c2cf814f160e05241de833b03562a6c36587f5106a2bac2648db7161213fc39d8b050bd204640be41ab8292053c583833b023605f458282a107361dcc01e9345161220d498b824714d905f636b81b2829f053c03ec171076a01f20abc5251609053e6e395068293053c54d8157161205244bc8b04829f053c5578a8502ae2c24a838dc7160e037c10f414f82ae2c241e5859d02922c14a83814f14320e4c51b834503ae181c3878711023200e42f4822915d5053e542817d160e053c0a481bb160905f6a8381571612052458293a30072167c1a383cb290a13645758835099236da0a7d507150a0eb42bf814f0f262c1a0abc1570da205245828a852a0e05f450c816f075a2abc1a381ab03662c1c0ddc7010a5e2baa0d9c39509b2181c196883683570d1c1de95070232046c08e8a9b00721cec95d85e9160e5214575417d82ae541c2d08149160a2a140d58a9b23222abc869840b02fa1b14536821b0a5e1c0c5754157950a06ec5578157036606ac09741b3950a06ec557950702de28640ab811903662c1c0a48b0521c22a6c56f83c30b3614bca70853115d506eea838a8503662c1c0a7c3bd02922c145429507072a464450c834722f252140a78038836715f49ee4149950a541c0a484ff069a06cc5848119023a00e4397921714da224c56f4149953607dc0dd8b09029228da0ddd507085a2c1c0dd894d155d05260dd8aaf2a0e10b45839317029229b4814883504f507dea83842d160e06ec55783950072165c08e81b3054e2a6a0d9c1bb155e0d340d941bb83ee06ec58483cb0b3a0d44a83820f043a087e0b78a18843b541c2168b0729c203c407c8aeb0df60b9427787690ede17d425f420f8236047454d84d3007107de08c81bb16120f2c2ce9507085a2c1c0fb8039025e146c575816f0e0e191450c41f783762c249eb87e70fb60f2c2ce9507085a2c1c0b78a1929c236140788aeb03b71beca7141bbaa0e102c1748156836706ac58493d7205220d4a8381bb03662c120ddc1ab16124f5c81488350b3a35a41a382730c0e13641c88b0714a61ddc15f8a6d0aa628da0d9c42d160e13641a18a368357541c27f8b05034b43840d0c5250071055ea8385a121a6198c1e8815714da0f1c0be8a9b21c20aa41a58631063200e413981af1aba1fac4098601049d05f6a83840b0e1e046c0a487e9105212cc51b415787a2055c3e18b050a6e2b020abd507146e102c38783d10b42434c1d1877907de097c12c82ab15360f0c08d8149066a34343f485630715053e27b8aea8293437c2cd8ade822f03e40ab40318caa00c207fc3bd2059034e52980d30b2610b45cd8863205220d437540d394a600e406993a10a1220d2070c34d055220d4136883681a70a1c510408b8236022c0708548817b1c2497640298b820fbc05e858b01a6374c014834901260cd42b485d1079e0e8c154822f05c100a62c580290b2a0a3c2c983ef017a4fba014c0ff005214d41f780bd07460b7c14f91e50ba20b940698dd3079e162408b85690786046c2cd90df0fd220a4464826f05f9045e37c93150b8e00e42f994d8805302f41f782e50da20e8c8f285d101a60a3c2c9858b0526541c01486f5036e0e7c3c19379119d00a63ca85690052188c7ed860f1fa103fe08b85691ab60fbc07880d3017a06dc190810902b216942b7828f0b260e7c1e78f571d5a1e1c10788cf11a240a40a4853501fe1dc42e84149a62a138c01c92090ba1045e07880d3022e14bc2d281090641045e3c7852f0b49034e14785930526541c035865729b606da05ec3ef051e02f4936829301a604362c9950700d6195c0db83a90b0d034e05e8595051e49b49328fd51e1e0b0480840bd85260a3c05e95070b16164c0db865701a616447ea8335069217442b487a9020a03f42d240d3817a06dc1499507051e164c6e68001031e09cc32b8dd3073e2ddc46788d72046202c10f821d28e202740fb85a7081e12242a285d1094a234c3318589256a4c2c29a40bd84e6063c1d182932a0e0a3c2c9811725c2169c9c78590816b02fc0528ec08127165419f858a80db01b40a381451c1901b670d81431de501ae3058dc70b4e164c32c950680c7)) (q (ReplayFast.packedGroup 6 0x1f64413902909764384a778a8f007e250419b90df0236166c17f8757035e3f441f781f316a5015e56380e501ce022456180510fb240a43ed8533010a2834431852b00ae2f02072c0e5185d039e55d8085141a2b14044928f158503960448ac300a21f6c02b8bc4811314cc3ec902901ca1f6481480391172039c0448a8e81cf0d3c397876d0ed217ac073863110ee21bc309931f052618ea073c72f117214cc02887d920522f1c9eb81190bd2048a028c7d9205214cc028814f007203969048863151e13fc5634051810a28343ee882501ce2a3c0728ac30d1614cc36886d700a22b12072c8b901ce039454740e78a66167c07382b502060d3c39787690eda17ac07d857b0586155c2ad84c9288a371c29940fb869e1cbc3b687690bd60f3415a8cd90e5e1db43b485eb056203ec26084ba81f7021407d870a82070ad40818085022214cc25f8ac31b8e1c24137410389924384299859f0fb236dc56340e7810a28343f188db0a66039c0818281057e167c264812905870d3c39788730ed90afe01c80e70a661f6481482bf158613fc4318ac6857f0214506940302050a0614082bf03422b0a15fc28101ce14cc27f8ac7007214243ec4281856a02140888533097e039c0a78371069e01fc44e80bf1d1e021c0a38de6829f021450681030fc6236c094d0511585048e2cf834f0e5e1444112875b0ab613ba081c5331b8e2b12073ca8f0a661f6441380e508161c3c46240e58fb240a4044d34905fa437a00ec01d2869015e4bc8056810b006c0b785328037006c55140578ee22a3a00dc01b158e463c042868d26a60394042805720fa2b0c1a3835f106a40a404490b91571022e25d80388113015c530408580ae4d4c045808501121c945d2408981ce2b0c1a38089072a0eec091408b81ce2b0c1a3805700362b1c5308129020629e41c7808b0a7e2a3c87080388207040c506814f25c22b120a7d35301ce040c506812900ae29841dd8ab715860d1c2b994850c56189c55d880f007104a602b8a6107764d4c0738ac3068e09dc52392cf158a0e54091cb331571040e02b83d92922040c562805714c2039c56183bb26a60b0c37e8abb106e1d0431580388207015c53083bb26a62adc0738ac30afa4b3c52382771b420cf484783af14f1039e8c7808502920e049a9405781124d4c04286d900ae08241de81490e7252c40818119024614ec2b78835157640a42f490df0e762a3a044d35307b22b142ee8170810b006c563405780362b1c9a980570bba1de41de8a47158a0e5404289770d960f849a2832514f209cc15f8a8e810b1f7c14f93530bba2b1436c8149077a20d441b9029104623446ae87d100722adc98b923b016e2b0c07883471aa62aec92c8a790dae0b2202bc3d726a616845068057259e42443c687a316e2185433e8085106e1f6c9fd80e7171102169a987c70672021202bd3530db2015c41b8ac50112052202bca0d158a4d4c36c890902922ae402b9029106a02262728a2a80af166c1de80572459021656184ff151d006e1408a47077e006c55c85990f3223a43e086bd2761006e387814f050202241df877526a6291c55c8599010a29841ad8a0d0aee03d400d81292052408c01c8a8f17224f5c3cd859f018a125c08c866320c2150c84f947686b74d4c0a7828107522e343ca835b14f200f454784b5020a13cc561435b8502053c1d48b8d06b64d4a140c3a926a62b141ca828106b71fd455d82c5877e1b2c41a9023067616744538d9706b6181a140c3a9158a0e5410483d90b3a0a9c547840914c2224c55c40898502134c523808914560a1c1ca901d15710a065158ab70406053e1d48ac48113510c562400786620efc1ca838d0112001c31b8281029e0b149e444f38a660efc1ca834707be20d4a4284e3157513be3b484f30ed910261758a4714f2102455144e38b3a0f2c814902327ae1e64a69835b82320d6c01c4409951e000c821814b2322283207dc42d01f60444967840889a718bc55c44bf82de03ea25acac7007212d41a18a2a896b0f2c6ae87ed11ce4ac4814883509b22b1453c842d158512561ca81ba884f151ca79440d9c7613ec70c4409817e22747484407867e0cd45d443dda11e0ede2be93888753175c9c4417ba5c2539c8e8817a870313fc1ec857f25c216d402d83811589016e393805b00821aac1a9876c87031684988803909fe0e54547833107b2524429f40e58afe16d426092e1070213fc547833114c24c5c01c80e5171a40f429f438182922b1440b8ab886e7008c0a44349a47a5332196c4db03071ff48d5412380720cb40928a8e82070ef41ca868d207a0f8207fc597077a0e543b980ff07c220d441b902903061f6c0b48d4f02460234081432d80720ef400183950d1a530c3e288a720520c9441a83e104e640f483e82bf14f10c9e231826086432ac42978aa88603106c379841885fb166c60b42fb95b214bc5704189907a17c40c484df08d2106a172cbef21dd0b6e449858885ab166c2c442c787461b6a162c6bf0c861c6424a42c1880e1c1a107c577041d026604c838a8573420c34542ab8a5e15a2060c0c102e50a8608d811d17d1062e133818b04d5096e25c825a851b246c47b81d91219007e7d886911f65006600f938b039e0062145c149051653b45b0428b8cae19545964283973206445e8426d84da) (ReplayFast.packedGroup 6 0x6c2cf82c1850200e215fc0870109033e2bc80ce80b7167c02d92ac800b115400242b188a6001203cc07900090ab625780048557129c00242978a6e0012145c45b00090a06291800484fb1484002426f8892001212ec447000909462228004848f110c002424188820012119c43b000908ae22f800484371174002421788b20012104c625000908061a682ac82fb0cf40be41f7870e07da0f9c6ad048d07362cd8200836f168c27e41b5877a5382074c59f01d1055e0208156835f184464541ad876e0a5a0d1c5070b0506662d184cc8323424400d4189865214720bcc4b909ad034625c80d082e717b41b1416791321c3202dc5790b3e17a426494e30c3613ac852800b0311010639388b9008212dc27f87b9262e059c02d8725090a46045f792e10e160d4c3b4405b82e612dc2d181670afe16b427f88b900b505ce25b85a302ce15fc26085ac82cf22e40b84163889a00120aec4a30a7a127a0a7c59b0b610106020801a829b44e42648550815f52843b340418e4e02bc16c87b90c1a010498b88ac815f02bc2d1857b0b5a001439388b9262e010498a837706da0a6c0ed837b0f721de40a7876502e2021c294923b1ae612043e683fd0ac2141478240af8e4e22e498b8041262a0ddc1b6829b06f21ee4057814f0eda053480f87cc829f183431d86f9105d02be0ed931506f20db41bb8041262e10b427f85a30e4e1d2c0a782e705be1d8c3cf901f02ba08ac057848f051502be78190131ee63ec47a68f9d0c1202ba0aece3105163c0c0a18e48829f4c541b6837700821ee4393814d275649dc3b6414d85ae1d9430690ca826314b4002412b8786046c095853b034504ae15c874f021d04a639086a4824707fc1d283cf071503060608148821b192c2b04109822204c42bc81b4820728bc3338a3c81f720fc578401f8d6e05243388861003e218434a869b1f71039e6408a0681cb2b4c1a38aa481831784182866b14e502f62ad85570a06141419140b9823a12a2059c0b9000902b600090b5247a11fc45f409788460012044c80527ea08ca03dc07b00090216120800480db122c002405187fa0012014c4050009006e0bc8173003601441a583cd075a01b401483f080db01b401c808505b614d2042d0e100a101b603685250ad101b60b9801b00a21ea4044405180a201b401c40518ba2014404288b90b724e240db839505aa0a9a036c5d1271206dc27a811f00da1c3c04b808500a205cc00d83ad07a20d443d0812f07e200a42c48c510359025e24a85b8812713743e8406d80da022628d85a480db174408f84f5010a4e2400d817906a204bc03680891e7502160bc80850ad102260a481b7003605cc32b86792406164a042c58b0ba2046c028808503421cc497b870f01121fa416a90de81131744028801b02e620a4259852f0b82169410d81090b0a132435a408580a20f442e887a30b4600e42e9812f039901b60bc805102e6006c1d6935706ca164c2c485d30ba21704066825d0b15014629a8179271206dc0b9801b0ba201b42b480850b4a15bc9a487e711a201442c9839f0f0a1e1c368810d087e1704128858880a3006c036856901960142042d3af26d200e2036c9790ba1015e04b8602803705e402b85350036014616d85c0803703040b9805102920a4c00d8569079a0e9c2ca805726ae14d49d18039271206dc36b80850b2601b42c2815d017a1692042d05d26a24bc443d406d803615a42ca9389036e05cc06080510292015c29a93a300720e9c2c58293041206442148f4f1ece197410b85a71d3602b405988cb0f6a3bf478c8137010e38ba02bc0c1003606942b4405180a2169400d82aa80a301442d381730b12166c2ca801b0ad20d042c283a7271206dc1cd86d7285a15cc46788d511ae2194412885f0ad6124c2e0809d02c603c416585b30b1606442c940518b12165400d856906820144014823d019a035c2c740518b12006c02885c101ae03342c485c10cd61a342b4858b04fa188c76d82e51db101460b98585074e16542c588af0b2610a4a39401b818205cc1d39423005208f4060834f0b12035c06680931dc10016002801a802312f48a240058a66371c008800514f100460288085141a4ffc5624005800a0044299857d276a2b0c2978aba802300140428a0d00a22b146c28aba800b1e3c56280050c620d2c15483a300a202145069381058203c456185ff058e4eac37780df0a662b1c86c821b127a314448a8ee6800b02145068051000a03c49c0878f1589001654783c30a660044002803924121fb44738057158e4ac45614005802214cca7186ef0df615e426484eb29c6167c25d806d0112506c9ca861b255a44bc1808d7708fe230c00188bf06f60e146ed82710009022625d8579099213ac2cf85e90ffa44bc0958301029a11fc00188be80db167c834832c802314cc2bc85a10816436402b806d29c6132439887030022066406b9325122a337a036c40b0af21d1437786c909d9015e2bc86fb06a21c1c817808700d901460288a790a66015c2be87910fb2408c3ed93b515862b1c6cb87710e262a3a02bcac50fc6236c0428a0d1112022455c87d9205200e49048a8f00ae01443f188db0a66021450680e50db2052453c887d07ee291a072c7d9205242e45d1891502cd0226368853300ae102c38790d90b42039c2bc80891586)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc40d40a595aa28740528a568113022404fc6d90035022600d8089013e05bc06882c1008243849708aa715c22a4c10e8ae3077a521408d81b3101e2b620aec331068e2a4c27f8ae081a3006c044809f02de2a9c5328a7d02ba00e402080d082bb0cec1c785a10a7e09dc52592cf15c61dcc315817515c24ba4549409f83ee0ef404f9313217235740ae409f83ee02248148835013e0a0401c90e125c229742fc8a70813f40a441a81f70112006c25e809f0582438497087ca813f03343f488290fd61ef40fb801b011205bc2d084a5064e213404f86630e1e00e4447804125c208740af8a9f0236090c0b2415fa052057a0fbc01b011205bc25e84a50fc2297c55287eb0f7a027c01c81c780820a5c5584089811205c20aec03921c2297204fc597019a118c1a440898582129400d84bd21b2198c0448041013e05742978ae1064e2b4a0aecacb064e2b62044c01b21b21aac33183d100da035c25e84a501121c743e181c7010e027c0688327019a34e451640d1852e2b8204fc29714dd0226252801b097a436433182cd0af20f4403687910b42027c1bf82670ee615dc068859b08c60c9c1468a5b147e0e941b2844b064a4ffc04487d90d0607da068c5770af20f4403685a114fa29941e3822314960e941b2844b064a057204fc4a5003612f486c8663059a15e41e8806d0f22168404f83a506ca112c19280a10aea034453e8a6502bb1d540448329007103462ba859b08c60c9c2508a5b207e219a050cac914f6298c2378ad4813f129400d84bd21b2198c16685790ce619dc20587910b42065c0738399079e2b24531890f15aa292485c8261078e07e43b985770cea027c05087eb08c211941b58dd30f7a07ec06882a50546057401c85d508490f3e2f180a5064e292a166ca0f140a0c9c50842679592033453141cd82360732118c3a503fe19a41e782cd046105e60ff867f04cd0436996817881330264086403594722b844968a6f006a2c2a197d3e50cce419a16bc32f05ad0e36306863f0c7649e4019838c87770a5c26243af9cf200147f542c9859209bc0028fde8413182410443a78a064a7a1cecab114de09fc0a4438d912212b45f7438986c613841c3c5bb070b0d6c00a90a4870322840a643799e2a38740e98f1c86ef460c94f87a686db167c8bf894b04250d8654d87f717d6195c5bd4099813215821adc5bd082611b20b1c1631fc60a2c72f416382c6001473540598e5e01621aac34d0df6511a1a4c09709390ce60208354851b15d4934402f852609bc19c402b851a00bc015434183fe0f4c8218388867b11fc27043399cca08ac7f74337874a508a196c26f04663902195c3cf0ff10ca626481f6808f0e94402892f03fe011c1b043238b3e533a182c15901510bfe09f8e7e85e345fc173d22b0d5609aa0b9c76f205e05cca7742e5816e05c216bc40716820cac59b42d1817e07fc31442c98592397a032d1bb0ec20192164c2331cc90a5673882b11cbd0a4e738825d1cc9015e2bc84c9255a015c2b0422f845e39141378fa0845f09041458e428433167c45f420980ba0be446341ef89c620d20f0c2f109f208ba0e4c7e72052092c41a881882bf20d426c4117822e29c2079c07b010e03cc0af8e5908ea39720afc47308ee39a2079c07b010e03cc6fa84711be503ce043807b1bf101b600d82950526057c079806d1446299451f8a7321b21abc17381e114c503ce00d8295052603cc0b7879121b228ec0f986af0e4a295c5718a1d003602fc56a82ab014a3afc1048b0b0082055c01c80971d6d03ce0af80b58036371c587406d82be006c14a8273016a01b435690d914b207bc56b808700361ab486c815f0526094c06b82950d62072451e8a590efe05bc2938a1f0fce15dc03d87db1bfe382410c87ee80db02d40af801b052a0a4c13980f314b228f40f78ad7097a035c12982c9010e01b46e683ef1c090b260438b27147a07b46e680b2857f05bc00d41ef83f2006c155846305920b920f0c2ab0cba0b42079c01b21b2198c05a829504e603cc3328a2081e7021c14980d7016a01ec0668e0a816b057c00d8295052628bc572816f21b207cc35781e115c208243928a1114962b2407980b483c3006c0ab82be82bf006c14a829304e60b9c16b877f03c2292c53281f902de057a0f0c59d05ce0a5413981e1019a19bc17f81ef14910bfe33780cd07960aac94c41e185ae0b9c14a829314c628fc2b9865d073e078441642d1810e01ec73441e185ce0a4c53182ab05ae0a5451f865d01ae078424c8ee883c30b5c1498295147e0b9c531865d14460bfc3588ff1164e3e2480581d503c23d9c1688e7485ff0b5c1498295147e0b9c531865d1ffd0b5e149801b05ae371c53842d78b3a0f2c1738295052609cc17e8ae315aa295c1bf82d685fb371c00d42d78cde0aac1fa42c98cba15cc16b880d05910b9e00d82c71aed0b960b78a1e822f299c5028a6f14c6045c51f415f94222b2457180f302bd0b7e6bb801a85b7167418441c99b9a072216cd36d140501fe5858ad314362bb49718a548023006c21f837106a20a543e18377265a0d941d2816f010e4a4c04880110af21bec3b787690c6601fc13684cb05b901fe25e807f22821ae2008c34900221cac02280a885af0e7497e41c98392122205cc0b902910b562928ab08593029432e847c858f) (ReplayFast.packedGroup 6 0xafc507879115aa2b4c9b68acb21be1f9c3a081a08133047453d809915a6356c56a80c71522001c552801b0b3a0afc5079369007214ac1848aca8133026456a80c712f22a42063c11d14f6001c55282bf01be283a04cc00705fa2a92003c3d9023a29ec0038ad51ab603940638099141e047453d800715aa356c5698393003625dc41a883709c61f6c1f64007818e167404c8a0f121e03240038a908193032456980c70132283c1c983bd023a29ec1a680e107c209cc066824b024e091453140cd8132283c1c983bd018e0324569811d14f603841f08273069a2924a46940901e9032606383d90e9603940af40c78132283c1ec811d14f6006c56b819115aa031c0a486d914c62b240c690b904e60724a4f40c780362b5c06384ff15a6047453d819115aa026450780c9145a0d1414380cd01fe00e2063cad70132283c08e8a7b1522031c569833308f200e4066819115a9033604c8a0f072625dc41b83bd003652143a08aca818f026450780cd0292047453d890f0036356c0208ad5007203242cb81251492031c23c81b514c60c94078932708cd026600d809915a6051456b84ff029e2a420a2c11d14f602645698d5b15aa0e5401e8a9105520d340a29029063a2e441e98266828b047453d809915a6356c56a883509b20d0c516409980360d1c04c8ad702be2b540b2883512ee0e440a24165823a29ec1a3809915ae057c56a877712f22a449d18039075a052c81493d70232059437f82070c3206b20b2c09915ae40a41338b9082bf0ef400d948509b207bc5654099823a29ec00d8347075a15fc0a583bd0ef216840a78a9105520f5495d8ad50c56521401c8acb0992026208ec15f154a047400d8165141e05b456580c515ae053c54885dd15aa18ac0be8811007105b6297811c82cb173c0afc01b02de283c0af8dc715a9057e3db811d823a0ea456a411d95a6006c08e8ad709fe010454880390b2e16c4507815f02de2a9208ec39b0036047455287f5058a2b2a08ec01b023a00e40b78a0f0a5650ac565411d8b3a0f2c00d811d0cbe05bc507415f941e053e9708ad5072a053c0dd8038829f4b8456a83b907b20bac00d804115a60874a428acb023606cc0be86d109ee29ea0a2d2cf149103362e7801b0db2298c205870f159242e43f4811b105212cc51640a5877a05b203dc091148a01ec01c8a5500360334a3e8145149a0d1c0528a59077e07bc1ef40a5a1c2290c2088835205202920a2c52f14a90336048807c818b07bca1040bb8b5e006a048c09105fa295a048c091149a295400d816f05b1024603d80390036024452c816f21c2280c52187410fce029686f859b1495024600d816f0a56280a03dc52514a9019654980cd14b90076048801b003a12f415f80bf014a065c03684a500ca021c24880bb00f637bc6438deb05020a5c09881e3039e00e46f881651bda0a0c187830d0bd102ee5108a01145a28bc231828d1b8e28ea032c01b003a12f415f808900ca01ec07340658122006c00e84bd057e02fc052819700da0224043849101ce37bc6f5828103c6073c0f380391be237b46fb909f229e019428940918036007425e82bf017e02940cb806d011212943188091087e021c073807b01760a0414b8131018a00e4576826b09920db2073ca271442280451686e1147902ee6f288c3052e37a4050c11b1539024605f80d7012202847428147028a0bfc6f291a91cf90286129826703ee4d243f387db0f5a054c144409181ae0d44043818900f60eec6f2401d803605bc00d809103b612f42a780bb03f2024400d84bd0a9e02240ed92cf094a062403d815f014200740a783cd01ce2a2c50f825301ee37f20afc01b097a1294044818900f6024405d854f03b601b43188011038a05d40af826714c61ba454841f9874a01b40ff928903fa21c4355805083b712f40b78564814b021c04e80a50123076c00d84bd011212940488188829f07e45728a8b143e2c3c0a78aa08143028450741f98b3a07dc0d88153142229f42d88ae28363281453885b114b506265168a2f147a288c32d83268123006c967816f011206240ed80911516287c58783e30a4d02460c481db003612f40b792cf036201ec036809101cf0e9400d84bd00da12941f881f9066e039a0fcc32506b207dca3280f10fca0a0401c84c90d6644bc06741f79526054c52e41db874a0c0a0d8c3a5141e0c0c0504189803612f4036844b011218c4008823102ea057c548897915a505d614b8b0c82bf1294073c29701a329bc0a98ae0814b006c0b784bd00da02243ce80d100f60294073863102ea0cd49a494650fce03c4140829702621f6c01c83e503b619ea073c01b097a03440b780e7067e029403d80890f3a0f2c2ce806d02be05d408d88cd109e4d2408a94dd28ca0f9450187e70fd21c3c01c87e50792208c41484db140a0bc40c441758fae28220afc16f097a01ec643815f02cb0ea41a785a90b560a0401c82c30e5e155c26484ee814b006c25e80d100f605bc044879d0796167450780a501ce03dc19f884f0a1604c4548811d159600e414b859f09920b0c56940a5803612f4052826702de10fc0afc29707c9029600d84bd02de292406880890f3a01b45c887e70fd6204c0528a7b0c622a4414b827515a610fc53140a590461f6c524816f141e03dc9ff81b108560292068c01b097a)) (q (ReplayFast.packedGroup 6 0x2a405880e726d2218c1e59029106a1dac54640e79516229c55a40b1803612b4977863c80df004c15f835280d301a49bb8e2080d3050c09e8ef480af001c0a484ab145d010e967801a8027006c00982bf00ae0af41ae83b129ca02ac2bf825f0296010c03487b50fe101a600d83b1002653940a582bf0afe097c055805706ba0af4021863d0072512400d83131af9010e0ff83d307e63c2c034804321ce050c72a404387a60c7c054873f234a010a034cf0b0f6a04e479740578036004c91d83b129ca02ac2bf825f07a607fc27f82c10b3e21ec3da872f0a261ff4034817900de179c1488271098249e4059401383fe0ec402b8013016202de05b82bf22de07fc42040b78636492c3b740b183fe0ec40a580b100260c1c15f916f1082323c18d876481630afc04dc3b103fe00048b78238802707fc1d8801300af02c4025c04b0471010e30a827080270afc1ae80e702960ec417980b70026417413182c100360bcc2bf814b0b3e075c992809b00861fc4340401380360d741e981ff04e2469402b80e3223a004c92a846b0006086202bc3d3063e0c641c182af0682015c3ae80ed8c7e00ba02bc01b0b3e015a073c2bf06ba052c0ff83d3076245bc18180e706320e0c1a080e5057a0d74a24803881cf0f4c31f80030036447407191a9057e45bc0ff814b01ca447c0969255002a0214028827107fe16a427040e580360ec42bf81d709d208e2070c0e1065a3e62070c32d000a390a06fc4c91296254a066c00b2379032e03d820d000d032611582171c89028e723828b1f51022e03d86d3029101fe14a822b000a3f92036c06d1b8208ac639406d8516085c63b406b80d60524003844f119e40a403680f9152a0f0c08d81690b362b62036c06b029205ac003406b808e01ac03f801100da14bc578406d80361b6406b801b0db2022c036811b152a2a4c3608a5c811705443f2823b0e120444763808b02560192045c52f14fd01b600d840b0e1e1b6403683fb064a14bc54a8ad914ce28c41fc90b880ff006c00e84bb034101ae023801b0022001c5868a9d21b21b643318a6f15c2118c15581cc808f011c0148149002200742ce801b00d62a74184936901162bb2035c01b12f24db49d1808b1529011e014814900da006c00881510c6200741e5804704d24e8c04540478036007403686310022001c2ba8151150e4ffca6f87d9007240a425d807f0896011c1f440298132001a008c06b21aa00a40a480070aea006c00880a3079602640638a8901ee5344a6f87d9007240a43d940c78a960d3c1e683a30df60aa4318870706aa042c11f876f05c21cb449f920f021a06e4497855f03e61932051c011069e006c27f806b21aa00a40a480070aea2c3c1d08655050200e4a2383550da222d45454011803601ac86a8579005205240088007153e026455084c10b6901ae01481490022006c003806b01462a5453a81851b8e2a7a051c01b000e00a40a4806b069e05443f28dc7014502fe4288a588147006c27f85750146031c28d83cb007200c42cf872f15121da43b694d10bd61c2c3ec88070251028e5788aef01330f2c018406b8052052400d8151000e0e8c1a88d5b013213fca11820100d600e4051851b15dd01ae1d182a9079a0d4439780590c6a02bc437861300e24314065825b00d6374a051c3cd0746037c32a83a104e60aa42ba8af11b0a1f8c46d87890da24b1c170818f034e089c9c78a588133356c01481490022001c54a824f153d00a60148011013204c454a4099805201b40a883710132007435d4099817e433400e800701e604c451840298036007425d82c08023006c04c80110146001c2ba83c3003a215425d84270b1a00e486f94df0fce1f6c8878029151629f4520871b0e2a14e4331832b14b500a62bc806d06a21bec16e90b28023028c0148099075205445788aef0786046c9a4859d29c21f9c3f287db002219ea04cc01b019243542bc81490146001c06683a306a21bec3b481730e1e001c01c8099161e1c543338ae2819b006c2bc82eb0aea05441e1811b019a00c454594df0572043c01c86d10e1e40bc08485e8819b2c3c12a8a888193052401480a3000e15d457883c300622bbc9a48d5b0fce40fc53f40c79516061458740298146054400380c71ab603e4014801101960524064815515ca0f040188369147500a617580e7066a046c1a884d5000e528c0148f0710663ca2064ca7305b629c2063c01b1b8e028c06480a3000e15d406382b881932a2416d8a8a818f1b7444d8b0e8147028c020803900361e4400385750786031ca6f8a88818f031c0208039024a165c1e180a30036102c38787910b421de417580070aea054428f94df1aba538453f87e70fd203c42bc88550fb623444148089221e05245208655274e1b4451284ed1ba612cc07681230361031e020803907860bdc05180410072006c3c894791511028e020803900361e541ec8007018e032428d80a281930f4400d87c300da05241a883a3008200e4205870f0131031e1a890d90b421bec42a81330edd02661d0811f0786165c90494e10fce03c446893a70da20b8c14f85e52579001e003859b1591001e08e8a7b0036001c552809915ae1e4456a840b057e283c063835109fe01041748a9105423cbc1e185e4818f026456b8ad3018e069454840c78036001c552809915ae) (ReplayFast.packedGroup 6 0x1941598143094a01b41d4818f0166001c2fe805e80db02a4003801d011203441d4806c81a3057455a406580ca010c04480a9094a01b42938b0f14e640a441a827b031101b65c89029106a1f9c46880890152001c252818f22d613642b9870f064a0d1c9a080d10da21da2032c1430086022400e82b30152001c252825306fe16740ae8395054e019402f8153013201b43d4814f0da901b60988ad880bf16741bf8395054e019402f84c500da04c4533406d8f52053c52d405f868e01b402f83de82bb129452f8153154d02ce0598a3e828700740b840b382a6292a02ac0b300aa021209cd4d7059104de31f807e81ff021c09b80ff02e60bbc164918707de42bc84f922b035e07fc13882e5044104de03f8763033a044691782c881ff021c03f40bb82220482058c0b1032a3f7a058c233032102661e58aa715c62b841ca8347290a25dc56c805f82ae20d2008c0230022129402f80ff15c9017e0118007002212941e5805f142215d405d80390a36537c56c878f14f9017e0118011076e129402f93a315c24c6402bc51b15b1008e09b80068023001c09b84a500ae05245718a11004602640c28ae5002202c4570936d02662b6202bc4a500e2017c003813702720afc0c28c3d298640a441a84d90686015a09cc007026e2b8c01182bf0309008e32a8573072a1f441de88db00461f0434c84d9105a0574572405f80be00e209bc4ab029103760a48011000e195450e408d85321f34033402588d211ac030842f004901e60718380808f011c586405f81c6026a02ec29d06220a6a023ca1b008e2c2a029c1bb006e001473a403780be00dc0ba8139213e3f9c0a18f830302014c02e81d900f207440ee8fb1247a061c4a1819301ee3c34760843124c213c48c1929f0bee3cdc77281a520260be406e808d032d017684f8f8300de374c1458ff708fe0704809805d24c200e427d8f3680bb18246e980e30ac2141479b82f900ba200c43c813705da3c34273900882873f9c02f803702ea374ca6b87fb001652740b2847f009500ce071812908d20894019806080bf00dc0ba8dd31fce003621980e303920514006800b214a017c2dd841709be050a0bacdc51b4617b415b4139806e397473685ed0c2204e4696841a827301bc2f68c7b1ba6535c3fd80e3001610740b2847f013500de6e9822b1cba31ec10b8e69006e39cc2738e1302ea01bc23f81c12026072c07185610a0a04e470f41758be21d4420d800d001610cc02f8174806f085c7348c7b1ba600dc8098135826a070430d929f039242940058144838301bc23f83a6806f085c7348c7b0c42374c35f803700de11fc84f8e39039613d407180ad0ac2074428281c11c3d072e01c926109f6387a01bc75718f618846e990b51c561d1c26a909f03a200dc709843301c607220e0c74d038107261c490d0838b1324a5941c383860a2c1378fec838739941208e6a83831afc10441bf913201a20dec1bb0d2639dc1378ff2837739d41378ff0837306ec0da81b8837706d480541b9a01e1a5c7dd41b5836a1a3c34e8fbc836b40343498fb6836700cc31f41b1a19a00ba0d6c1e9023d033e2e285bb04524282066c11f02464602036ca5f14e2299c1de845680cf019c7cd80051c8d015602a80cd0ff5015602a84330006132407180b700da15841c3841b06c6002c0674055a19a105c02a84190b7634b4042403f81c602dc01f41ab824a18fa0d2cf831dca0924803419d8c7e107c0628868832f0ecc3ff81bc832b0ac47f7419184ba3f920c7c781161d033e05b80cf00da00340ca40a58b3612a40528ab4831b0ab40a44185800e05242558aa682fb13240b64179877e008c46e8ae282eb038c26f40c58bd600cc3b4401b818a006a0aec15d003505ce1c6801a82df540400d40cf819e006a0b6d0a30035059610c801a82bf0c8c00d405b80b6006a0abc4e30035053e162801a828f07c400d41458602006a074c0e90035050e136801a8267215400d412d82ae006a093c1ab00350496233801a824712b400d411f9122006a08ec5b50035044e294801a821f13fc00d410d8816006a085c4db00350426a77801a81ff16dc00d40f7a9c6006a077d1450035039ea72801a81cb1e4400d40e38b3e006a05bc579003502c62d0801a815312f400d409b8b5a006a03ac5a9003501c62bf801a80df15ec00d406784560ac4720404b8976006a009c01b0afe052c0ff83b1057e004c0258067276601bca7285c300e20f4c1f981c1055e096c1c585590fa603bc18b8d95281a0af2038c353025e0c12037c2bf00de0d740258067223e00e415e944880df004c15f80b706a60ec40ff814b01360b3a033c0a9057e004c0df82d706a6070c033807100ea012c01c83b1029602c403781e101ce1d24977877b04ad02a6009806700e20afc0df83530151012e00d8013057e0ec42bf804b29ca097c85b80e3037e01c41a9806e81c7006c2e1887b09a20db2025c01b0026012c005807500e2075c109404b81c607fc2e1804b01ca044a025c3b101c6170c0ff804a81cf0ec482e40e38026005c9f584d101c6039c0e580f7061e03ca07bc01b0b3e1442073c01b0b3e187430f851680df45bc0544013810e01bc090801301ee44bc88e80e7057e07fc8b780e481ef01bc07ac08701e71aa40a3819c81cf004c09782bf007201bc04383b10296))) (q (q (ReplayFast.packedGroup 6 0x4f241c78a5a811300dc03a8089018204fc8454089800601341ec81711632004c821948280ff00dc0a48ad915c62a4c525856f011d01d6578804d07b2013c03a8a59006e052402681e50dca2c3a03ac05715e2510c587804d07b2013c22b87f5161a2a2c9bf80011479015e01c807500ae00dc05c803880f3463c0264075807200dc0268149298640a441a86411479013601b804d00f201fc55a814900ea2a9a03fc04d00f228a400085bf0b9a051a03cc07f21c200e4292801500fe0434399807880ff005414b8ae1006e052400a829700ea2c3203bc119000901360268077052e01fa041c051004248e203fc015161a005454e80a1058e0054086870f0786434c3318ae10b3618b43f587e90f7a1eec03480390e6201e60008a3880ef013455a807700ca2ac203bc1a1009a071c55a4075800a0464254404d806e01345468aa70b320f140a4866727b21e6a026c0370292005403a80a1009901d6002811912f201b601b814909522a4a034c037031a025c24d850080c7027c0d5405d806e05ca02dc0371141016601b81b280ab00dc31f405380de1232027c3cb077a2ad200ac00d057e013c02980f5025e44bc00a934d058e04cc05b80030282048419e88470e1900561638053002a04ca029c2bf00a64f7c02790a10009014e0278005269a0482027c04f0e5e1db406282bf006e0164043863b0c22042c05d404f81ea45340908899057e059c06380c2809b12a4570402d801a1dba015ca6704fe2aa2006c02d001a00ac025c0b10f2e0012015c00d005a00ba006c00d24c20012006c087005a003401d80e300de026c001800500fe141423f802b0ac100ee2608054806f021c006402d8582021c3b1804b057e539c0068149005a00ec1f78036805b539c06e8052801b0034016404b810e00b400a8087005a00340a48083094a00140208621000248bc0b98a3d145e28a40de832e8077021c0888004806f038c043834f06a201bc1f380410d1a00dc20984c900f2037c0dc80d900761bb40c58063264900ee0718183005d00de020868d006e1d84a4e90390c7100de34681b920e241bc06c870b083a1d94005929122c2062a019c4630d1100160438005005b070c0b1804b005a3fec1458e70805b08ac10b8e6a8057321c1158dc8800b001403f800d000600ac03484e7009a0a040988297027a00e47388293190e39e407180ad026a17647178e7b0eca144489c805302f605fc2fd86bf188231140eb864f056a0faa002c00508420b24034804d293a05bc1604005805600dc002800b0ff50016006802b005a00cc31f80050e9604e4071812900d203cc09892330ec21d8c7178e7b0a2244e41d782d300761afc0e281d70f160afc0ac82b5069a066c8e3811b00020d84029402d801a18fc015802d006f04f4732402da37a527423f800329ae038c0a68165005a04ec6434033805604f472f402b9a4634840158f35001a013c01b8f3900b63ccc30887fb0c7e47d4a6b800b1c42038c01988bf000a5274798405b810e09bc71040378562097411580371e61013e01580151e6900ae0158f3304a2021c710402b809e00ac79884a500971feca6b800b00965272027c02b1e623ce410d8247006f38848dc8f32805700ac20184a501dd00ae00384711e75009623f86c70be2158426f800e8043009412e8020804b31dc1378db2804308ac637401f8232422a000c2c101c6007c16f863f0002021c45085130232010403c8131029203ec8458af0803f021c000802e803301bc04d4017a47605c2000c087000201fc000909f29ae47d430880e3003e17bc00b800d0c7e006400680fe803f0b7c31d401781de000600094d701c601d2000d1b9002e000430b8021003e17d491e91f703e900868d5800b2306038c8dc909f004248f40568c67191e250c07b4021890601dc23f800d235601cc00591832372427c65e81eb038205948c383ef083a471c83783ab03be0ce2000c0172372427c0108001004a4a7c930803900b608ac20681d50a8238b2012d09f237232f40f5848308fe003403780e3230e08841f7805d238e0dbc21a85bb06ea05942b0841d017a07ac1a981eb033e0eac0ff91c701aa0d441dd81ec8003008423f8001247a17d402781a9246e018430d82c101c605943fe80a68043005c03780210bea47dc998809a804346e400fd09f0041005e00b801f2372100c01b800d036a052200bd09f237200ac00b85bd082617d465e8e31004a01b42c08148804b460c30b800d072e07043408235021a01040454017a356002c00b918301c6427c8dc802b083a00940bb88be80eb0b7c81c40718192028a036c2591c622124350866c80b30e8c1a883cd05521cbc31a8059015e336202fd05d046d016e1bc84fb1cde3e140e98f628063001c51d8a01006228f2024c5cd286d007604c8ae4802b1304006c01d001a021c02f82c900fe427c35882e6801b00340268014801b02a40068433010e46f40174015801a021c0df400d815200540a28049015200540a281710296021c0738113042a0dd400681b1099203dc02d810b225e057c185401580ea05c4038814b0152017c0ad84e721a20d8c9d484c9020200540018560802b16ec2ae835b070a45d400a8205255a03a418a838a80cb0104160405f8152001c00e808901a2019402f8a590a4e121c539405f8152001c00e808901a2) (ReplayFast.packedGroup 6 0xdc0018009072a052400080070fa2233c81488db0f82002c0028641147200dc0a48001000e1f4446d87c1119e40a42b983d9087a005c00c810f009e1b2ca58800d1481006601b81490002001c3e888db0f820e549a2847b14e9005e9d794c30071002e01b800507b205245768a13077a530ca4a86cb268a00e40158a7f020a2a52004c003000a2c2c577800b153e043c5878009143a1ea4544838f029d002601b80051616002c54f810f161e0efc00080070292054401883430011000e01b81490002001c00193910fc6236c3e887db106e190451d40038006003e01b81490002001c50e82031401000e00b800f003200dc0a48001000e1f44467902327ca236c3e09029072a15b46cd803d292a530c6cb84d904e600e43878325000650245324019806e003c0a4814b000a00040038b0b15c6063c98784a914ae046c009820b153d005e00c83bd002d00660028b0b008203f200bc0370ef2052c00283d90002001c0a483950fa2236c3e08017021e07941f0864100f600641ce4017806e052400080070fa2236c3e0839529060f7a007c03702922c3c0078017050e28f200bc03700020dcc003400f87b2013a002c037000a00041a38149000e003c00b83950ca21f4200cd04300262802007c037000a00040a4874b000e14bc02183dd00f60ed41b38a12800b0684163800f00021324002801d0a1a1cf439b8aa100320b1c00284c900020074286873d0035007601b8611007e00ea002c3d916321b94002801b806e003c0a48001068e2a7c41888d710be001c2b986550e960f64549882b080605f408483571fa9001616380370dca132405b834721c2007400285610efa375434080211bb9001601b8001068e1d2c1ec80070292157400d8005018200842ed807b050a05e417a8b0e804300dc0008011000e052432a86930d1e2b8c1978b0e800b00dc00083470292001c807865515c62c3c9f288e90f8200141af401b806e006a00ec2c7006e000400381491b2a3f542b0865515c62c3c3338fd70037191c3404019806e00040078347000e0524004801b1412114453a400f8dca003a00bc52f15dd003e01b80010292001c049800b800a405c41a90290015001601b8004801b281c0098a5a80174c4c571400582920a1c51d4003806e0b1c2ce87750002001c0a4806d1526046423193e5251a1442000c003000201341ec8005001604b400680870162003c0628124801701341ec80010006002c0028017006e021c31f8020802f00dc01f8136800b0b1c00c804d07b22c64163800b082600043bc833d000a009400b801c804b00dc026800307b2000431f8063001a1f3414c837c800b002c20a90e70009008601b82c700a202341eb8376801700140018001009a0f640129261005a00bc010804b0016048c007c0370f9a0a64070400b806e0b1c3bc806f0bda5274a568063001e002c3e68299004e48e4117404b806e0332010c2c7006e00040129261005a00bc3bc806f010a0084028847f0ac203ac0668400805f0b1c3bc806f0346016c017402d804a4984000802d00aa1e5c058402d821e4d32012c087006e01341ec800100060524020807b050a0094016402f81060212016c037000201040764025806e0b1c3bc806f086e01cc9178505214a46ac0cc80810f4e0a641bd93d300e2158423f8066800700040018017800a10dc03991ab023d000e01b800300021de40378017023a01040068127009600940628125005e18348c0806108d20b24163923d295a003c8808238804b0b1c03780b1005a0084012404b802e000c02580b102c200b2025c001001a031402e802fa46e06b200bc0550039000e0018055058e000c02580010ef201341ec800d023e1e8c3b4860d06f6099423484df05ca014a001c04b000600343b64003858e01341ec80010096005c01c8057005e0ddc1ea83d7000601648148835043a0d7a02cc03904fa0fa202bd19d0039005e163810b22721ff485291ab019e005a025c0370e1e000404484a500960074310863f00b2043c02081e9024a00e491b8663009a20e40028119006e01340a48597240a1fac3f487bd116e1eec353806904fe2992025c43700090076025802e800700dc02683d904fa0e72000c079009a0f64027800315ca166c00e803702920134000920314b20f6403b80a4803b00dc026814915160074142827f14b2004c539401d809a0f6c41a902900ee05a2001c037000201340a48003003a0e44317814f14f9007601b801d00260304045833b012900762b8814f1481000e01b804d2406000c03d93af01a5000e01b8149050a12c431788350ea6055c54987a915c1000602683d9000200740b84001806e01340018571029201d40008a4b0ebe2902000c037058e0524026807500ae12c441a90231b6e4be426780010205007601b800300ea01341ec801d0f9a0a6406b80c101b23b6c03f8d5b28fa0dfc01b83bf0292407456c81e5149501fe01b814900f618bc17d401d806e000c0a4804d00ea015c1ec807f00f60a141c8901d25c2007203fcd5b020a51f403f80370292199c31785190662290a044c2c70031000e02683d902e20134001808f03fe022403a814b0762510c00986ff006e052404b813101f5025e2ce908b2792046c1ca8a9e811f022401b8075018201342ce902727920e54a21837e811700dc0a4859d0d0e)) (q (ReplayFast.packedGroup 5 0x2b8c0c7846310a2215c04887d907ee1b8a005c00905fa2872004c0370002001400381490caa00a42b980090a3e20b43338a10801300dc0a48005002a00043ca877f008e00a44bc8a090ee21f6c46880cb07ee0842002c005001e02d401b8005029200040078007057e287c22788cf20522b94107800b0a4e02742d94005858e00dc0048005001e434c33182bf01ca0004003814900222b8c5088655043e188c5174009801a2b84002c00f057e0f44006800100260e8c00b80090032001200bc037001e004c1d182bf01ca0f440068001000e05240aa8017143a29c4428809100330a3c82e83f70031005e16380370002001c0a4859b0046003c8698663057e195400b8a010c461a8c4598525205200e486f86c2802f0b1c01b800f00260e8c000800708c6008c8698663021a1854006814907420a34107851501220274139805e80270b1c01b8013001e434c33182bf021a0394006801b002e1b4402486c5280a325c11e80210b360072010c0370002001c2318023000605245448a070caa147c7198439043e14547b3862301b50076086870f057e039408a85250072438450487b7153d006e01b800f021a1c3c15f8779000200345438009000a166c08a83a5051e049c497844b060e2a7200bc10d057e039400b80f10036287454485250256130c01c401b806e1c3c0008007029205ac503859b022a1494504873b0071005e07b81a08027003c15f80e5001a09a400b82c7006e003c86983a307a2004c1f88c51057e03943bc800d0002001c0a48669024e00d48c08bef03e61c1400d8239003a103c0d392c6803b0afc07280011dda0dfc03585de803701141164013801e0afc1e8800107de0d2c00980170b6600662a782d0802f00dc00782bf00020034003814901220014428852f1425004e1638037001e434c0868615057e0394000800d000e052434286490026055408b401387a2112c40a400f801a000c55a8003001e0b5401c400f806e0004003800300fa2acc5538463030a05240078a0b087205ac201800301e205f407c8aa8801f000c19080370002001c001807d156615cc0a48655154e13242cd800f020e004c04e80ab0cc206dc42d948b1519004e01b80030002001c0a492590026055452f400f806e000c2648001000e2ac403e8ab30ae6052432a8aa7030a291442c839f04f2235446b882510be22dc330882b049a02742019259021205b453b82bd0da203c416592bf01b62a342b38514801b000c00a80651569000e001918e801700dc0008007029202fc50f4003a5c2000a004c0370002001c0a4815514dd001601b8001000e052450d885100f5000e1ec85cf001e) (ReplayFast.packedGroup 2 0x48003154e000c00480010582001c002857300fa2aca002c037058e00142ce87750002001c0a484630cce4b3400f88e111ca207c3de84c7057600ca004c037058e000400382bf001615d40048015000a1e540a482fd008e25e49d18a9f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28703 : (runProg 6 (evenMask 217) (s28703,get4 s28703 0) p28703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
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
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R Z7814 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5716 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6735,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3759,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1212,(R (R Z4832 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1954,Z6018,Z1954,Z1954⟩,⟨(R Z2834 u103 103),Z6887,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4002 u8 8) u72 72),Z492,Z492⟩,⟨Z1385,(R (R Z4896 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2215,Z6220,Z2215,Z2215⟩,⟨Z2991,Z7227,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4358,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6494,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3175,(R (R Z7611 u64 64) u128 128),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1119,Z1119⟩,⟨Z1765,(R Z5773 u100 100),Z1765,Z1765⟩,⟨Z2628,(R (R Z6778 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z264,Z3811,Z264,Z264⟩,⟨(R u29 Z1255 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z6062,Z2001,Z2001⟩,⟨Z2859,(R Z6966 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4026 u8 8) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1411,(R Z5150 u100 100),Z1411,Z1411⟩,⟨(R u44 Z2250 44),(R (R Z6290 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3028,(R (R Z7331 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z927,Z4434,Z927,Z927⟩,⟨(R u29 Z1510 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),(R Z6550 u118 118),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3259 u128 128),Z7652,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R (R Z4800 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u44 Z1823 44),Z5847,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2680 u84 84) u100 100),Z6819,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩⟩,⟨⟨Z298,Z3849,Z298,Z298⟩,⟨Z1323,(R (R (R Z4864 u8 8) u72 72) u100 100),Z1323,Z1323⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6120,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u49 Z2901 49),(R Z7022 u118 118),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4138,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1429 12),(R Z5352 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2306 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,Z7490,Z3047,Z3047⟩⟩,⟨⟨Z980,Z4531,Z980,Z980⟩,⟨(R u29 Z1564 29),(R Z5611 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z7689,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1183,Z1183⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2759,Z6848,Z2759,Z2759⟩⟩,⟨⟨(R u1 Z421 1),Z3882,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨Z2171,(R (R Z6168 u64 64) u128 128),Z2171,Z2171⟩,⟨Z2969,(R (R Z7127 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z714,(R Z4294 u84 84),Z714,Z714⟩,⟨(R u29 Z1469 29),(R Z5388 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z7552 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z999,(R Z4642 u103 103),Z999,Z999⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5668 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R Z7743 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7834 u118 118),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z4756 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1733,Z5734,Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R Z6743 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3765,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R Z1222 u8 8),(R (R Z4836 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z1973 u118 118),(R (R Z6028 u64 64) u128 128),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2838 u103 103),(R Z6896 u118 118),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z504,(R (R (R Z4009 u8 8) u72 72) u100 100),Z504,Z504⟩,⟨Z1391,(R (R Z4900 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2232,Z6238,Z2232,Z2232⟩,⟨Z2995,Z7239,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5466 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6510,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,(R (R (R Z7626 u64 64) u118 118) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1124,Z1124⟩,⟨Z1788,(R Z5778 u100 100),Z1788,Z1788⟩,⟨Z2650,Z6800,Z2650,Z2650⟩⟩,⟨⟨(R Z270 u8 8),Z3817,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R Z2866 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4034 u8 8) u72 72),Z558,Z558⟩,⟨Z1415,(R Z5314 u84 84),Z1415,Z1415⟩,⟨(R u44 Z2254 44),Z6354,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3032,Z7343,Z3032,Z3032⟩⟩,⟨⟨(R Z932 u84 84),Z4458,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1530 93),Z5587,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),Z6560,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,Z7661,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R Z4804 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 Z1827 44),Z5858,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2720 113),(R Z6824 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1330,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6130,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4167,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1433 12),(R Z5360 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2315 109),Z6408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z7501,Z3051,Z3051⟩⟩,⟨⟨(R Z985 u84 84),(R Z4563 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1568 29),Z5618,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z7703,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1196,(R (R Z4820 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z5988,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z6858 u118 118),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z4884 u8 8) u72 72),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,(R (R (R Z7166 u64 64) u118 118) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4310 u84 84),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5405 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6454,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7563 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1003,Z4670,Z1003,Z1003⟩,⟨(R u80 Z1640 80),Z5674,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2532 49),Z6715,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R (R Z7765 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1105,Z1105⟩,⟨Z1737,(R Z5754 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6752,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1231,(R (R Z4840 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1983,Z6035,Z1983,Z1983⟩,⟨Z2843,(R (R Z6916 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4014 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1396,(R Z5075 u84 84),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6256,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3005,(R (R Z7291 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z894,Z4402,Z894,Z894⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6524,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7637,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1142,Z1142⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5792 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2654,Z6806,Z2654,Z2654⟩⟩,⟨⟨Z290,Z3824,Z290,Z290⟩,⟨(R u93 Z1293 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z6086,Z2038,Z2038⟩,⟨Z2885,Z6995,Z2885,Z2885⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4039 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5325 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2259 44),Z6362,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3037,(R (R Z7361 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z941,Z4478,Z941,Z941⟩,⟨(R u93 Z1534 93),(R Z5598 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6572,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,(R Z7673 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,(R (R Z4808 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨Z2742,(R Z6834 u118 118),Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3874,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1344,(R (R Z4872 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6148,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z671,(R Z4258 u84 84),Z671,Z671⟩,⟨Z1452,(R (R Z5373 u84 84) u100 100),Z1452,Z1452⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3060 44),Z7512,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z991,(R Z4582 u100 100),Z991,Z991⟩,⟨(R u93 Z1583 93),Z5635,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R Z6680 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,(R (R Z7722 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R Z4824 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨Z2810,(R (R Z6873 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z459,(R (R (R Z3986 u8 8) u72 72) u84 84),Z459,Z459⟩,⟨Z1369,(R (R Z4888 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨Z2983,Z7176,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4318,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1486 93),(R Z5433 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6472,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z7572,Z3105,Z3105⟩⟩,⟨⟨Z1007,Z4698,Z1007,Z1007⟩,⟨(R Z1654 u128 128),Z5695,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2556 113),Z6720,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R Z7790 u64 64) u118 118) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z4764 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1760 u100 100),(R Z5768 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1251 u72 72),(R (R Z4844 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1996,Z6052,Z1996,Z1996⟩,⟨Z2850,(R Z6954 u118 118),Z2850,Z2850⟩⟩,⟨⟨Z512,(R (R (R Z4019 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨Z1407,Z5093,Z1407,Z1407⟩,⟨(R u44 Z2244 44),Z6280,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3017,(R (R Z7319 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z906,Z4418,Z906,Z906⟩,⟨(R u29 Z1506 29),Z5491,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2396 45),Z6536,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),Z7643,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1146 u118 118),(R (R (R Z4796 u8 8) u72 72) u84 84),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1819,Z5811,Z1819,Z1819⟩,⟨(R Z2676 u84 84),(R Z6813 u118 118),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1316,(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),Z1316,Z1316⟩,⟨Z2047,(R (R Z6100 u64 64) u128 128),Z2047,Z2047⟩,⟨(R (R Z2890 u118 118) u128 128),Z7003,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4047 u8 8) u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1424,(R (R Z5342 u84 84) u100 100),Z1424,Z1424⟩,⟨(R u44 Z2263 44),(R Z6382 u118 118),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3043,(R (R Z7387 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z959,Z4506,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5604,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7678 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1178,(R (R Z4812 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u44 Z1835 44),Z5968,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2750,Z6840,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3878,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1349,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6156,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2962,Z7112,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4274 u84 84) u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5378 u84 84) u100 100),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R Z6432 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z7526 u118 118),Z3067,Z3067⟩⟩,⟨⟨Z995,Z4594,Z995,Z995⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7731 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z157,Z3733,Z157,Z157⟩,⟨Z1205,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1205,Z1205⟩,⟨Z1945,Z6008,Z1945,Z1945⟩,⟨Z2820,(R (R Z6882 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z3994 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1380,(R (R Z4892 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2198 44),Z6200,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2987,Z7204,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4338 u103 103),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1490 93),Z5441,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6480,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4714,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5710 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6726 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3495,Z7804,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R (R Z7816 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3762,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1214,(R (R Z4833 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1963,Z6020,Z1963,Z1963⟩,⟨Z2835,Z6888,Z2835,Z2835⟩⟩,⟨⟨Z495,(R (R Z4003 u8 8) u72 72),Z495,Z495⟩,⟨Z1388,(R (R Z4897 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2229,Z6224,Z2229,Z2229⟩,⟨Z2992,(R Z7233 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1495 93),Z5459,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6496,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3180 u64 64),(R Z7618 u118 118),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1120,Z1120⟩,⟨Z1770,(R Z5775 u100 100),Z1770,Z1770⟩,⟨Z2646,Z6793,Z2646,Z2646⟩⟩,⟨⟨Z265,Z3813,Z265,Z265⟩,⟨(R u29 Z1260 29),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2002,Z6064,Z2002,Z2002⟩,⟨(R Z2861 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4027 u8 8) u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1412,(R Z5153 u100 100),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z6292 u64 64) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3029,Z7332,Z3029,Z3029⟩⟩,⟨⟨Z929,Z4442,Z929,Z929⟩,⟨(R u93 Z1527 93),(R Z5545 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6552 u118 118),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3260 u128 128),(R Z7655 u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R Z4801 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1824,Z5848,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3854,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R (R (R Z4865 u8 8) u72 72) u100 100),Z1327,Z1327⟩,⟨(R (R Z2080 u72 72) u103 103),Z6122,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2902 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4142,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u12 Z1430 12),(R (R Z5353 u84 84) u100 100),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6402,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3048,Z7495,Z3048,Z3048⟩⟩,⟨⟨Z981,Z4538,Z981,Z981⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5613 u100 100),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,Z7694,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z4817 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u45 Z1873 45),Z5982,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2179,Z6170,Z2179,Z2179⟩,⟨Z2970,(R (R Z7136 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z722,(R Z4298 u84 84),Z722,Z722⟩,⟨(R u29 Z1470 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R (R Z6446 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3093,Z7555,Z3093,Z3093⟩⟩,⟨⟨Z1000,Z4651,Z1000,Z1000⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5670 u100 100),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,(R (R Z7747 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z4757 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1734,Z5739,Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1223,(R (R Z4837 u8 8) u72 72),Z1223,Z1223⟩,⟨(R Z1974 u118 118),Z6030,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2839 u103 103),Z6903,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z505,(R (R (R Z4011 u8 8) u72 72) u100 100),Z505,Z505⟩,⟨Z1393,(R (R Z4901 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2235,Z6244,Z2235,Z2235⟩,⟨Z2997,(R (R Z7247 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5469 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6512,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7629 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z1132,Z1132⟩,⟨Z1789,(R Z5784 u100 100),Z1789,Z1789⟩,⟨Z2651,(R Z6801 u118 118),Z2651,Z2651⟩⟩,⟨⟨Z281,Z3820,Z281,Z281⟩,⟨(R u93 Z1286 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z6080,Z2033,Z2033⟩,⟨Z2872,Z6989,Z2872,Z2872⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4035 u8 8) u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z5317 u84 84) u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6356,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3033,Z7344,Z3033,Z3033⟩⟩,⟨⟨(R Z933 u84 84),Z4462,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5588 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),Z6564,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3318,(R Z7662 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1169,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1169,Z1169⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6826,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1333,(R (R Z4869 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z6132,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4178,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,(R (R Z5363 u84 84) u100 100),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6410,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,Z7506,Z3052,Z3052⟩⟩,⟨⟨(R Z986 u84 84),(R Z4566 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5620,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R (R Z7704 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1197,(R (R Z4821 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2797,(R (R Z6862 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),Z3927,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z4885 u8 8) u72 72),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6184,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,(R (R Z7169 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4311 u84 84),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5408 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2333 45),Z6456,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3102 u108 108),(R (R Z7565 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1004,Z4682,Z1004,Z1004⟩,⟨(R u80 Z1644 80),Z5678,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),Z6717,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R (R Z7767 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z23 65)⟩,⟨Z1107,(R (R Z4761 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1755,(R Z5757 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6759 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨Z1984,Z6036,Z1984,Z1984⟩,⟨Z2844,Z6946,Z2844,Z2844⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4015 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1402,(R (R Z5078 u84 84) u100 100),Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6258,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3006,Z7307,Z3006,Z3006⟩⟩,⟨⟨Z895,Z4410,Z895,Z895⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6530 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3209 u118 118),(R Z7638 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u118 118),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5793 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2659,Z6807,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨Z1304,(R (R Z4857 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2041,Z6090,Z2041,Z2041⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6996 u118 118),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4042 u8 8) u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1420,(R Z5328 u84 84),Z1420,Z1420⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6366,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3038,(R (R Z7369 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z942,Z4486,Z942,Z942⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z6578,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,Z7674,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,(R (R Z4809 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u44 Z1832 44),Z5960,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2743,Z6836,Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3875,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1345,(R (R Z4873 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2133,(R Z6150 u118 118),Z2133,Z2133⟩,⟨Z2953,Z7095,Z2953,Z2953⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4262 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5374 u84 84) u100 100) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),Z6426,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,Z7513,Z3061,Z3061⟩⟩,⟨⟨Z992,(R Z4585 u100 100),Z992,Z992⟩,⟨(R u93 Z1590 93),Z5636,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3385,(R Z7724 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,(R (R Z4825 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨Z2815,(R Z6875 u118 118),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3990 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1370,(R (R Z4889 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6192,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,Z7177,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4322,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1487 93),Z5436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6474 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7573 u118 118),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1008,Z4702,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6721,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R Z7793 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1116,(R (R Z4765 u8 8) u72 72),Z1116,Z1116⟩,⟨(R Z1761 u100 100),(R Z5770 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2615 113),Z6768,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4845 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1998,Z6054,Z1998,Z1998⟩,⟨Z2852,(R (R Z6958 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4022 u8 8) u72 72),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1408,(R Z5117 u100 100),Z1408,Z1408⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6284,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3018,Z7320,Z3018,Z3018⟩⟩,⟨⟨Z907,Z4422,Z907,Z907⟩,⟨(R u29 Z1507 29),Z5497,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6538,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R Z3235 u64 64),Z7646,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u118 118),(R (R (R Z4797 u8 8) u72 72) u84 84),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u44 Z1820 44),(R Z5832 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6816,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z295 u72 72),Z3843,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1317,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1317,Z1317⟩,⟨(R Z2053 u8 8),Z6108,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7004 u118 118),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4126 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),(R Z5345 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2297 45),Z6386,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R (R (R Z7391 u64 64) u118 118) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z960,Z4510,Z960,Z960⟩,⟨(R u29 Z1555 29),Z5605,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R (R (R Z7681 u64 64) u118 118) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1179,(R (R Z4813 u8 8) u72 72),Z1179,Z1179⟩,⟨(R u44 Z1836 44),Z5974,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2752,Z6842,Z2752,Z2752⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3879,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1350,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z6160,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2964,Z7114,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4276 u84 84) u100 100),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5379 u84 84) u100 100),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3072 44),(R (R Z7530 u64 64) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z996,Z4610,Z996,Z996⟩,⟨(R Z1627 u16 16),(R Z5653 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,(R (R Z7732 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3735,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1206,(R (R Z4829 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1946,(R Z6012 u118 118),Z1946,Z1946⟩,⟨Z2822,(R (R Z6883 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3995 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1381,(R (R Z4893 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u44 Z2199 44),Z6210,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2988,(R Z7210 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4340 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1491 93),Z5445,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6484,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7596 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1056 29),Z4722,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5711 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3496,(R (R Z7807 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R (R Z7817 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6737,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3763,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1216,(R (R Z4834 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z1971 u118 118),Z6024,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2836 u103 103),Z6890,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4006 u8 8) u72 72),Z502,Z502⟩,⟨Z1389,(R (R Z4898 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2230,(R (R Z6230 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2993,(R (R Z7237 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5464 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6498,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3181 u64 64),Z7621,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1121,Z1121⟩,⟨Z1782,(R Z5776 u100 100),Z1782,Z1782⟩,⟨Z2648,Z6794,Z2648,Z2648⟩⟩,⟨⟨Z267,Z3814,Z267,Z267⟩,⟨(R u29 Z1261 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨(R Z2864 u64 64),Z6972,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4030 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z5174,Z1413,Z1413⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6350,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3030,Z7341,Z3030,Z3030⟩⟩,⟨⟨(R Z930 u84 84),Z4450,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5547 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨(R Z3261 u128 128),Z7657,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,(R (R Z4802 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1825,Z5850,Z1825,Z1825⟩,⟨(R u49 Z2693 49),Z6821,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,Z3855,Z300,Z300⟩,⟨Z1328,(R (R (R Z4866 u8 8) u72 72) u100 100),Z1328,Z1328⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6124,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2921 113),(R (R (R Z7030 u64 64) u118 118) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4151 u100 100),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1431,(R Z5357 u84 84),Z1431,Z1431⟩,⟨(R u109 Z2313 109),Z6404,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R Z7496 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R Z983 u84 84),Z4542,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5615 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6656 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7696 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨(R u45 Z1885 45),Z5984,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2792,(R (R Z6855 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨Z2972,(R Z7158 u118 118),Z2972,Z2972⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4302 u84 84),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5399 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z1001,Z4662,Z1001,Z1001⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5671 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6713,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R (R Z7758 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,(R (R Z7839 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1099,(R (R (R Z4758 u8 8) u72 72) u100 100),Z1099,Z1099⟩,⟨Z1735,Z5743,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1224 u8 8),(R (R Z4838 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z1975 u118 118),Z6032,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2840,Z6905,Z2840,Z2840⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4012 u8 8) u72 72) u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,(R (R Z4902 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6250,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,(R Z7278 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4388,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5471 u100 100),Z1500,Z1500⟩,⟨Z2382,(R Z6516 u118 118),Z2382,Z2382⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7631 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1133,Z1133⟩,⟨Z1791,(R Z5785 u100 100),Z1791,Z1791⟩,⟨Z2652,Z6804,Z2652,Z2652⟩⟩,⟨⟨Z282,Z3821,Z282,Z282⟩,⟨(R u93 Z1287 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R Z6082 u118 118),Z2035,Z2035⟩,⟨Z2873,(R (R Z6991 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4037 u8 8) u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1417,(R Z5318 u84 84),Z1417,Z1417⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6358,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3034,Z7351,Z3034,Z3034⟩⟩,⟨⟨Z934,Z4466,Z934,Z934⟩,⟨(R u93 Z1532 93),Z5594,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6566 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3319,Z7663,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,(R (R Z4806 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u44 Z1829 44),Z5954,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2731 u118 118),(R (R Z6828 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1335,(R (R Z4870 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z7084,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4186,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1443,(R Z5369 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2317 109),Z6412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R Z7507 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z988,(R Z4578 u100 100),Z988,Z988⟩,⟨(R u93 Z1580 93),Z5621,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6674 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R Z7711 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1198,(R (R Z4822 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5992,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2802,(R Z6869 u118 118),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3978 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,(R (R Z4886 u8 8) u72 72),Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z6186,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,(R (R Z7171 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4314,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1484 93),(R Z5416 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6460,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7567,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1005,Z4683,Z1005,Z1005⟩,⟨(R u80 Z1646 80),Z5689,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2551 113),Z6718,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7775 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7850 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z4762 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1756,(R (R Z5764 u100 100) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,(R (R Z4842 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1987,Z6046,Z1987,Z1987⟩,⟨Z2846,Z6947,Z2846,Z2846⟩⟩,⟨⟨Z510,(R (R Z4016 u8 8) u72 72),Z510,Z510⟩,⟨Z1405,(R Z5081 u84 84),Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,Z7314,Z3009,Z3009⟩⟩,⟨⟨Z897,Z4414,Z897,Z897⟩,⟨(R u29 Z1504 29),Z5480,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u118 118),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5795 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2665,Z6810,Z2665,Z2665⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨Z1307,(R (R Z4858 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2042,Z6092,Z2042,Z2042⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z7000 u64 64) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4043 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u12 Z1421 12),(R (R Z5330 u84 84) u100 100),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6368,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3041,(R (R Z7376 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z943,Z4494,Z943,Z943⟩,⟨(R u93 Z1536 93),Z5601,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2499 49),Z6580,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1174,(R (R Z4810 u8 8) u72 72),Z1174,Z1174⟩,⟨(R u44 Z1833 44),Z5962,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2748,(R (R Z6838 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3876,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,(R (R Z4874 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2136,(R Z6152 u118 118),Z2136,Z2136⟩,⟨Z2958,Z7101,Z2958,Z2958⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4266 u84 84),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1461 u84 84),(R (R Z5375 u84 84) u100 100),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2321 109),Z6428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3062 44),Z7519,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z993,(R Z4587 u100 100),Z993,Z993⟩,⟨(R u93 Z1592 93),Z5639,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2522,Z2522⟩,⟨Z3432,(R (R (R Z7726 u64 64) u118 118) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,(R (R Z4826 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨Z2817,(R (R (R Z6877 u64 64) u118 118) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z465,(R (R Z3991 u8 8) u72 72),Z465,Z465⟩,⟨Z1374,(R (R Z4890 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨Z2985,(R (R Z7187 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4334,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R Z6476 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1009,Z4706,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5708 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6723,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,(R (R Z7795 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R (R Z4766 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1762 u100 100),(R Z5771 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),Z6773,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4846 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1999,Z6058,Z1999,Z1999⟩,⟨Z2853,Z6959,Z2853,Z2853⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4023 u8 8) u72 72),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1409,(R Z5138 u100 100),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z6286,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3023,Z7326,Z3023,Z3023⟩⟩,⟨⟨Z908,Z4426,Z908,Z908⟩,⟨(R u29 Z1508 29),Z5499,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6546,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3237,(R Z7647 u118 118),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨Z1821,(R Z5833 u103 103),Z1821,Z1821⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R Z6817 u64 64) u128 128),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩⟩,⟨⟨(R Z296 u72 72),Z3847,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1321,Z1321⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,⟨Z2893,(R (R Z7008 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4130,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1426,(R Z5348 u84 84),Z1426,Z1426⟩,⟨(R u45 Z2303 45),Z6392,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,(R (R Z7397 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z962,(R Z4513 u100 100),Z962,Z962⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5608 u100 100),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R (R Z7684 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,(R (R Z4814 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨Z2754,(R Z6843 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨Z2156,Z6164,Z2156,Z2156⟩,⟨Z2965,(R (R Z7117 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z710 80),(R Z4286 u84 84),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5380 u84 84) u100 100),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z6438,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R (R Z7538 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z997,Z4618,Z997,Z997⟩,⟨(R Z1628 u64 64),Z5659,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,Z7735,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3756,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1208,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1208,Z1208⟩,⟨Z1948,Z6014,Z1948,Z1948⟩,⟨Z2828,Z6884,Z2828,Z2828⟩⟩,⟨⟨Z476,(R (R Z3998 u8 8) u72 72),Z476,Z476⟩,⟨Z1383,(R (R Z4894 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨Z2989,(R (R Z7214 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z830,Z4342,Z830,Z830⟩,⟨(R u93 Z1492 93),Z5452,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7604 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),Z4726,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5713 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6731,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,(R Z7808 u118 118),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R Z7833 u118 118),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1730,Z5721,Z1730,Z1730⟩,⟨(R u49 Z2589 49),Z6742,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3764,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1219,(R (R Z4835 u8 8) u72 72),Z1219,Z1219⟩,⟨Z1972,(R (R Z6026 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2837 u103 103),Z6892,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z503,(R (R Z4007 u8 8) u72 72),Z503,Z503⟩,⟨Z1390,(R (R Z4899 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2231,(R (R Z6232 u64 64) u128 128),Z2231,Z2231⟩,⟨Z2994,Z7238,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6500,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z1122,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1122,Z1122⟩,⟨Z1783,(R Z5777 u100 100),Z1783,Z1783⟩,⟨Z2649,Z6795,Z2649,Z2649⟩⟩,⟨⟨(R Z268 u8 8),Z3816,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1278,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨Z2031,Z6070,Z2031,Z2031⟩,⟨(R Z2865 u64 64),Z6979,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z554,(R (R Z4031 u8 8) u72 72),Z554,Z554⟩,⟨Z1414,(R Z5313 u84 84),Z1414,Z1414⟩,⟨(R u44 Z2253 44),Z6352,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3031,(R (R Z7342 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R Z931 u84 84),Z4454,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5550 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6556,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7659 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1160,Z1160⟩,⟨(R u44 Z1826 44),Z5856,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2719 113),Z6823,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3857,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1329,(R (R (R Z4867 u8 8) u72 72) u100 100),Z1329,Z1329⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7050,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4162,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u12 Z1432 12),(R Z5359 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R (R Z7500 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R Z984 u84 84),Z4546,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5616 u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7702,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1195,(R (R Z4819 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨Z2795,Z6857,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z4883 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2182,Z6180,Z2182,Z2182⟩,⟨Z2975,(R (R Z7162 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4306 u84 84),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5404 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6452,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7560 u64 64) u118 118) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1002,Z4666,Z1002,Z1002⟩,⟨(R u80 Z1638 80),(R Z5672 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z6714,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R (R (R Z7762 u64 64) u118 118) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z4759 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1736,(R (R Z5753 u100 100) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6751,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1229,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1229,Z1229⟩,⟨(R Z1976 u118 118),Z6034,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2841,Z6906,Z2841,Z2841⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4013 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R (R Z4903 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6252,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,(R (R (R Z7286 u64 64) u118 118) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4394,Z883,Z883⟩,⟨(R u29 Z1501 29),(R Z5473 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),Z6520,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3207 u128 128),Z7633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1135,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1135,Z1135⟩,⟨Z1811,(R Z5788 u100 100),Z1811,Z1811⟩,⟨Z2653,(R (R Z6805 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨(R u93 Z1292 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2036,(R Z6084 u118 118),Z2036,Z2036⟩,⟨Z2876,Z6992,Z2876,Z2876⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4038 u8 8) u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1418,(R Z5323 u84 84),Z1418,Z1418⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6360,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3035,(R (R Z7352 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z936,Z4470,Z936,Z936⟩,⟨(R u93 Z1533 93),Z5596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,(R (R Z7666 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1171,(R (R Z4807 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨Z2736,Z6829,Z2736,Z2736⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1341,(R (R Z4871 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z7089,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4254 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1446,(R Z5370 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3055 44),(R (R Z7511 u64 64) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z990,(R Z4579 u100 100),Z990,Z990⟩,⟨(R u93 Z1581 93),Z5634,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6676 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3380,(R Z7718 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,(R (R Z4823 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z2807,Z6872,Z2807,Z2807⟩⟩,⟨⟨Z455,(R (R Z3979 u8 8) u72 72),Z455,Z455⟩,⟨Z1368,(R (R Z4887 u8 8) u72 72),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6188,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2982,Z7175,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z819 80),Z4316,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1485 93),Z5422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6470,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7568,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1006,Z4686,Z1006,Z1006⟩,⟨(R u80 Z1649 80),Z5693,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2552 113),Z6719,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R (R Z7786 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R (R Z4763 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1759 u100 100),(R (R Z5767 u100 100) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2613 113),Z6765,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4843 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1993,Z6050,Z1993,Z1993⟩,⟨Z2847,Z6948,Z2847,Z2847⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1406,(R Z5092 u100 100),Z1406,Z1406⟩,⟨Z2241,(R Z6276 u118 118),Z2241,Z2241⟩,⟨Z3016,Z7318,Z3016,Z3016⟩⟩,⟨⟨Z905,Z4416,Z905,Z905⟩,⟨(R u29 Z1505 29),Z5490,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6534,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3233 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u118 118),(R (R (R Z4795 u8 8) u72 72) u84 84),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1817 u103 103),Z5798,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2675 u100 100),Z6812,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1309,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1309,Z1309⟩,⟨Z2044,(R (R Z6098 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2889 u118 118),Z7001,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4046 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1423 12),(R Z5341 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6378,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3042,(R Z7383 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z945,Z4502,Z945,Z945⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R Z6582 u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3327,(R (R Z7677 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1175,(R (R Z4811 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨Z2749,Z6839,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3877,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1348,(R (R Z4875 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6154,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2959,(R (R Z7106 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z696 u13 13),(R Z4270 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1462 u76 76),(R (R Z5376 u84 84) u100 100),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2322 109),(R Z6430 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3066 44),(R (R Z7521 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z994,(R Z4592 u103 103),Z994,Z994⟩,⟨(R u93 Z1594 93),Z5641,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,(R (R Z7729 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z1203,(R (R Z4827 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2818,(R (R Z6880 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3992 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1376,(R (R Z4891 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z6198,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2986,Z7203,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4336,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6478,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7583 u118 118),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,Z4710,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5709 u100 100) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6725,Z2575,Z2575⟩,⟨Z3493,(R Z7803 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R Z4767 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1763,(R Z5772 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z6774 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,Z3810,Z255,Z255⟩,⟨Z1254,(R (R Z4847 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2000,Z6060,Z2000,Z2000⟩,⟨Z2856,Z6962,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4025 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1410,Z5141,Z1410,Z1410⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6288,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3026,Z7330,Z3026,Z3026⟩⟩,⟨⟨Z926,(R Z4430 u100 100),Z926,Z926⟩,⟨(R u29 Z1509 29),Z5541,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6548,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3258 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1149,(R (R Z4799 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1822,Z5840,Z1822,Z1822⟩,⟨(R (R Z2679 u84 84) u100 100),Z6818,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩⟩,⟨⟨(R Z297 u72 72),Z3848,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,(R (R (R Z4863 u8 8) u72 72) u100 100),Z1322,Z1322⟩,⟨(R (R Z2077 u100 100) u103 103),Z6118,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u49 Z2895 49),Z7010,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4134,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u12 Z1427 12),(R Z5349 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2304 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3046,Z7489,Z3046,Z3046⟩⟩,⟨⟨Z979,(R Z4515 u100 100),Z979,Z979⟩,⟨(R u29 Z1557 29),(R Z5610 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R Z7686 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,(R (R Z4815 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 Z1838 44),Z5978,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2757,(R (R Z6847 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1354,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2170,(R (R Z6166 u64 64) u128 128),Z2170,Z2170⟩,⟨Z2967,Z7122,Z2967,Z2967⟩⟩,⟨⟨(R u80 Z712 80),(R Z4288 u84 84),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R (R Z5381 u84 84) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,(R (R Z7545 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z998,(R Z4638 u103 103),Z998,Z998⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5666 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6704,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R (R Z7740 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3758,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1210,(R (R Z4831 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨Z2831,Z6885,Z2831,Z2831⟩⟩,⟨⟨Z478,(R (R Z3999 u8 8) u72 72),Z478,Z478⟩,⟨Z1384,(R (R Z4895 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2209,(R Z6216 u118 118),Z2209,Z2209⟩,⟨Z2990,Z7216,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5454 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,Z7606,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1070 93),Z4730,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6734,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R (R (R Z7811 u64 64) u118 118) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28703 ok28703)
