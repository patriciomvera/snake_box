import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s15207 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6124949611188743929864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 66524816023593) (lf 66528037642281) (lf 810742501865848876)) (node (node (lf 918828892453707914) (lf 90169349013516) (lf 918828892453707914) (lf 918828892453707914)) (lf 8412670172895966150788) (lf 132507057856689) (lf 7895990175650529263644)) (node (node (lf 10537312397) (lf 114360215797796) (lf 10537312397) (lf 10537312397)) (lf 7583965257) (lf 136905708437736) (lf 7379562415175108132908)) (node (lf 97318524477583) (lf 15101304989) (lf 3539277) (lf 105565330604086))) (node (node (node (lf 4630814725) (lf 6493920521460625080328) (lf 4630814725) (lf 4630814725)) (lf 2072769) (lf 16040960235) (lf 12214362166)) (node (node (lf 5435924489) (lf 129751768203276) (lf 5435924489) (lf 5435924489)) (lf 44535120453641) (lf 68727329300533) (lf 131951865233436)) (node (node (lf 88255274378863047984037892) (lf 101166881374256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12544308438262509879364) (lf 17114775774) (lf 7896161321232462676012)) (node (lf 7583703085) (lf 15101321425) (lf 3514795) (lf 9298059838636526469184))) (node (node (node (lf 13355786375) (lf 91268592222216) (lf 13355786375) (lf 13355786375)) (lf 1040447) (lf 132507057627309) (lf 954875276826345539)) (node (node (lf 117110136348821) (lf 9076734911060837531662) (lf 117110136348821) (lf 117110136348821)) (lf 1044949476249747652) (lf 2023543) (lf 12080021544)) (node (node (lf 22542605918217) (lf 108863999754296) (lf 22542605918217) (lf 22542605918217)) (lf 12617996332616565440534) (lf 3440925) (lf 116559910174766)) (node (lf 64325255864357) (lf 7047258181) (lf 3187075) (lf 139651399532616))) (node (node (node (lf 1006739467) (lf 114358336749576) (lf 1006739467) (lf 1006739467)) (lf 1630403) (lf 140203773485231) (lf 1144030864524427348)) (node (node (lf 117659959222418) (lf 96767089967126) (lf 117659959222418) (lf 117659959222418)) (lf 100344237589254090412032012) (lf 135805995245751) (lf 1135017065582231592)) (node (node (lf 89464347826477860678582280) (lf 127557308317776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1810643) (lf 3359031) (lf 9150449850652492824628)) (node (lf 101167352037526) (lf 7986864231) (lf 810737553593761820) (lf 138552693194836)))) (node (node (node (node (lf 1335429) (lf 8559919828922833928200) (lf 1335429) (lf 1335429)) (lf 136901614297269) (lf 132506789404873) (lf 11678277678)) (node (node (lf 385039) (lf 7674638245168773726220) (lf 385039) (lf 385039)) (lf 127007083520135) (lf 1085498367919390896) (lf 98966515908636)) (node (node (lf 157236471185422) (lf 129753378816036) (lf 157236471185422) (lf 157236471185422)) (lf 132506252353741) (lf 136905574121656) (lf 7527172396562072010796)) (node (lf 130853696299174) (lf 16980353229) (lf 3424597) (lf 9298059833138968330294))) (node (node (node (lf 13221568645) (lf 82472499068936) (lf 13221568645) (lf 13221568645)) (lf 1417373) (lf 68727060930667) (lf 12885450816)) (node (node (lf 1225023080049508360) (lf 82472901722126) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 57729259970569) (lf 136905641320661) (lf 783720896249823272)) (node (node (lf 1026919682161262724) (lf 108863462883376) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 134704470319301) (lf 3318163) (lf 7896017207143898185774)) (node (lf 7583834161) (lf 1892581) (lf 3211625) (lf 131954281152576))) (node (node (node (lf 11208417415) (lf 7674638242969750470664) (lf 11208417415) (lf 11208417415)) (lf 175926223028280) (lf 9298240007368015970476) (lf 14362632278)) (node (node (lf 954862087049461892) (lf 6789149498030877360148) (lf 954862087049461892) (lf 954862087049461892)) (lf 1044949476249731208) (lf 69826975031351) (lf 900819985864507432)) (node (node (lf 57727649128487) (lf 1507384) (lf 57727649128487) (lf 57727649128487)) (lf 135804116066455) (lf 3359007) (lf 138550143057966)) (node (lf 12416622741) (lf 15906709733) (lf 3416479) (lf 9371909869724328706120))) (node (node (node (lf 1155085) (lf 5460875833932270125068) (lf 1155085) (lf 1155085)) (lf 46734412161093) (lf 1144046262788374702) (lf 810733698323644444)) (node (node (lf 3825393685) (lf 114359276273686) (lf 3825393685) (lf 3825393685)) (lf 130306155323589) (lf 9372063017957968363734) (lf 16107044904)) (node (node (lf 59926672416781) (lf 1900648) (lf 59926672416781) (lf 59926672416781)) (lf 1728715) (lf 3375425) (lf 7896107282434980642868)) (node (lf 1515577) (lf 16040927463) (lf 954852741669879836) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 6493893499862860808200) (lf 1335431) (lf 1335431)) (lf 1116998273120780468) (lf 136904835899593) (lf 918833285130903604)) (node (node (lf 11678113926) (lf 108861046964236) (lf 11678113926) (lf 11678113926)) (lf 1035937878814244998) (lf 16577896691) (lf 7527172387765978988572)) (node (node (lf 1573020) (lf 96768163708966) (lf 1573020) (lf 1573020)) (lf 14430150867) (lf 208915598770268) (lf 9298077842039919706156)) (node (lf 1450033) (lf 8523604055) (lf 3424599) (lf 131953610063926))) (node (node (node (lf 13221666949) (lf 90169080578056) (lf 13221666949) (lf 13221666949)) (lf 4362592303) (lf 62129722466349) (lf 1135012670153392192)) (node (node (lf 10134659219) (lf 8560036925811680657422) (lf 10134659219) (lf 10134659219)) (lf 110514274869385) (lf 136905641205973) (lf 11543085096)) (node (node (lf 100617059360903) (lf 114361021104176) (lf 100617059360903) (lf 100617059360903)) (lf 134704470204565) (lf 3547567) (lf 9371810776238875213870)) (node (lf 132504104607917) (lf 1925351) (lf 3457393) (lf 9372062987713613070400))) (node (node (node (lf 335881) (lf 101164197019656) (lf 335881) (lf 335881)) (lf 1581241) (lf 69826572574827) (lf 16107462768)) (node (node (lf 450583) (lf 101165002326036) (lf 450583) (lf 450583)) (lf 1679437) (lf 140204444672231) (lf 12885426216)) (node (node (lf 31339370061861) (lf 134152767569976) (lf 31339370061861) (lf 31339370061861)) (lf 1108003719927611542) (lf 3490079) (lf 9150548926545760272430)) (node (lf 1499191) (lf 16443613413) (lf 3539325) (lf 117661435084876))) (node (node (node (lf 42334217805837) (lf 78074720927756) (lf 42334217805837) (lf 42334217805837)) (lf 112713432342661) (lf 62129856946257) (lf 954848888546983964)) (node (node (lf 153935386165268) (lf 6789149506826970382372) (lf 153935386165268) (lf 153935386165268)) (lf 8707854109071898132676) (lf 9372058511608756486326) (lf 1144050653250650152)) (node (node (lf 97318390243469) (lf 2015350) (lf 97318390243469) (lf 97318390243469)) (lf 8389369941) (lf 3547567) (lf 112162266251316)) (node (lf 4362543159) (lf 16577847527) (lf 1144000075715338268) (lf 139654083887216)))) (node (node (node (node (lf 1335443) (lf 9076437670186895654920) (lf 1335443) (lf 1335443)) (lf 172627486720042) (lf 1117020816129425608) (lf 963869287243235380)) (node (node (lf 3288457225) (lf 114358605185036) (lf 3288457225) (lf 3288457225)) (lf 44535120453701) (lf 68727329415221) (lf 7822338307344378200092)) (node (node (lf 1351843) (lf 127554489745446) (lf 1351843) (lf 1351843)) (lf 14430134419) (lf 1720444884563640382) (lf 131952938975276)) (node (lf 7583703087) (lf 17114603743) (lf 3440987) (lf 7527172407557188288576))) (node (node (node (lf 4764917767) (lf 6789149491433807593480) (lf 4764917767) (lf 4764917767)) (lf 516151) (lf 132507057873069) (lf 13423370312)) (node (node (lf 5704687637) (lf 96766553096206) (lf 5704687637) (lf 5704687637)) (lf 128107132035269) (lf 9298276040563618513076) (lf 11677319208)) (node (node (lf 1035927981061849222) (lf 129754184122416) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1098995421161226388) (lf 3424537) (lf 8855337970971087274030)) (node (lf 131954281685164) (lf 1925283) (lf 3252619) (lf 123158724870216))) (node (node (node (lf 109960357789828) (lf 108860778528776) (lf 109960357789828) (lf 109960357789828)) (lf 581699) (lf 132507192090799) (lf 16912769148)) (node (node (lf 5838659591) (lf 129752305074196) (lf 5838659591) (lf 5838659591)) (lf 42336231399437) (lf 136905775440055) (lf 918844280247222312)) (node (node (lf 57728185999397) (lf 1605700) (lf 57728185999397) (lf 57728185999397)) (lf 778315) (lf 3457325) (lf 9150404814656219037748)) (node (lf 101717107859607) (lf 16443547813) (lf 3506559) (lf 139651667968076))) (node (node (node (lf 112711552835717) (lf 7674512144379207122956) (lf 112711552835717) (lf 112711552835717)) (lf 8412670172896167502018) (lf 13577312604388730732592) (lf 94568469331996)) (node (node (lf 156132597465100) (lf 96768029491236) (lf 156132597465100) (lf 156132597465100)) (lf 8707854109071898083468) (lf 136905775554793) (lf 7379508371979579588652)) (node (lf 130303739076749) (lf 8389369885) (lf 3162439) (lf 131953475846196)) (node (lf 66524816023605) (lf 16577781927) (lf 109962102112296) (lf 9371909876321398472788))))) (node (node (node (node (node (lf 1106053) (lf 6493884492663606050824) (lf 1106053) (lf 1106053)) (lf 8120705081) (lf 66527500509225) (lf 864785697394393132)) (node (node (lf 7527046286980775231620) (lf 8707601870102859120652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1630279) (lf 132506789224625) (lf 8855220867485170778140)) (node (node (lf 1286293) (lf 127554355527716) (lf 1286293) (lf 1286293)) (lf 12396716473473078755400) (lf 1121531563521933496) (lf 7527136367765052981292)) (node (lf 131403519221927) (lf 14832804045) (lf 3178833) (lf 9150449851752004452406))) (node (node (node (lf 9463472261) (lf 6789068426640514777096) (lf 9463472261) (lf 9463472261)) (lf 1482925) (lf 16040943819) (lf 954863182198366262)) (node (node (lf 5436219405) (lf 6493920524759159963662) (lf 5436219405) (lf 5436219405)) (lf 57729259986953) (lf 68727329169461) (lf 136349911810076)) (node (node (lf 88255274414894044026257412) (lf 7305793455477668479024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12544200348022960848916) (lf 17114710238) (lf 9150548925446248644652)) (node (lf 4362477609) (lf 15101305041) (lf 3162467) (lf 112163071557696))) (node (node (node (lf 10134610055) (lf 6789194527430081380360) (lf 10134610055) (lf 10134610055)) (lf 1581121) (lf 139104127590605) (lf 963882476215304259)) (node (node (lf 810733704834072708) (lf 114358739402766) (lf 810733704834072708) (lf 810733704834072708)) (lf 936859236700815496) (lf 69827109511255) (lf 954862082686615592)) (node (node (lf 57727112241189) (lf 108863999754296) (lf 57727112241189) (lf 57727112241189)) (lf 12618104422856248672278) (lf 3473693) (lf 117659421818926)) (node (lf 64325255864341) (lf 7852630117) (lf 3219847) (lf 9298113886230101524552))) (node (node (node (lf 2885804043) (lf 127552476479496) (lf 2885804043) (lf 2885804043)) (lf 1663171) (lf 140203773452463) (lf 1144030862041055299)) (node (node (lf 963870385950048390) (lf 101165136543766) (lf 963870385950048390) (lf 963870385950048390)) (lf 100344827939109294114947084) (lf 140204310323415) (lf 1144024264971190312)) (node (node (lf 3154485291) (lf 135253889826896) (lf 3154485291) (lf 3154485291)) (lf 1810635) (lf 3424567) (lf 7527172400960118521908)) (node (lf 135252279746726) (lf 7449927751) (lf 819740898585133084) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 5460875831733246869512) (lf 1597573) (lf 1597573)) (lf 136902151184567) (lf 136904835915977) (lf 954858789453594670)) (node (node (lf 9597698182) (lf 96766418878476) (lf 9597698182) (lf 9597698182)) (lf 127008023044231) (lf 1085498367650955440) (lf 7527091322972686172188)) (node (node (lf 157236471513110) (lf 6789194543922755797030) (lf 157236471513110) (lf 157236471513110)) (lf 132506252353737) (lf 2072701) (lf 109962706092076)) (node (lf 130853696299150) (lf 14832738461) (lf 3539285) (lf 9371846809433940754486))) (node (node (node (lf 10000375941) (lf 6125057697579801018376) (lf 10000375941) (lf 10000375941)) (lf 2072749) (lf 68726792478797) (lf 954868679756505152)) (node (node (lf 1225023082331226120) (lf 6125057700878335901710) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 57729796874249) (lf 136905641320629) (lf 864785690750451752)) (node (node (lf 1368103) (lf 8560181059691454447664) (lf 1368103) (lf 1368103)) (lf 117112149942421) (lf 3449251) (lf 7379562416274619760686)) (node (lf 106114751783085) (lf 1925349) (lf 3244399) (lf 136352327729216))) (node (node (node (lf 13355901063) (lf 96766150443016) (lf 13355901063) (lf 13355901063)) (lf 175926223028272) (lf 9298226494919463764140) (lf 14362001475)) (node (node (lf 7822230220957683957892) (lf 6789194534027151147028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15772262603) (lf 113038991888536552793096246) (lf 12214255656)) (node (node (lf 31338833174537) (lf 127555697705016) (lf 31338833174537) (lf 31338833174537)) (lf 1108007568553951430) (lf 3408159) (lf 139649654702126)) (node (lf 16443187381) (lf 16443580645) (lf 3441021) (lf 9298239987019668127816))) (node (node (node (lf 3020136461) (lf 6493893502061884063756) (lf 3020136461) (lf 3020136461)) (lf 97926681079912863791333380) (lf 1144046262788341934) (lf 900805692213231644)) (node (node (lf 3825393673) (lf 114359276273686) (lf 3825393673) (lf 3825393673)) (lf 114912724033677) (lf 9372063017957968232630) (lf 16643981352)) (node (node (lf 59926403915789) (lf 1933420) (lf 59926403915789) (lf 59926403915789)) (lf 122060556353738) (lf 3408193) (lf 8855337974269622157364)) (node (lf 35737953558581) (lf 16577798375) (lf 954848888547205148) (lf 139652339056726)))) (node (node (node (node (lf 1597575) (lf 7674485120582419595272) (lf 1597575) (lf 1597575)) (lf 136352328261812) (lf 136905372803273) (lf 12080021539)) (node (node (lf 1006739465) (lf 114358605185036) (lf 1006739465) (lf 1006739465)) (lf 8486466154191170060422) (lf 16443662547) (lf 109961632350236)) (node (node (lf 1835164) (lf 101166210285606) (lf 1835164) (lf 1835164)) (lf 16309199059) (lf 1711436585663037532) (lf 9371864818334892130348)) (node (lf 3288719405) (lf 778327) (lf 3539287) (lf 136351656640566))) (node (node (node (lf 13221798021) (lf 8560027915313891016712) (lf 13221798021) (lf 13221798021)) (lf 532543) (lf 68726792429645) (lf 1144019869408149568)) (node (node (lf 1220629) (lf 7674638246268285353998) (lf 1220629) (lf 1220629)) (lf 128107132035271) (lf 136905641205941) (lf 1080958476085461032)) (node (node (lf 127005875364007) (lf 127555160834096) (lf 127005875364007) (lf 127005875364007)) (lf 1098999269653364932) (lf 3408145) (lf 7527172397661583638574)) (node (lf 105564995961004) (lf 1990887) (lf 3482023) (lf 112163608428616))) (node (node (node (lf 598025) (lf 101164197019656) (lf 598025) (lf 598025)) (lf 1581233) (lf 69826572574823) (lf 16107044931)) (node (node (lf 712727) (lf 114359142055956) (lf 712727) (lf 712727)) (lf 44535388921925) (lf 140204444672215) (lf 1080969471201902632)) (node (node (lf 26940786647049) (lf 108864805060676) (lf 26940786647049) (lf 26940786647049)) (lf 1108007568553853078) (lf 3522847) (lf 7084369478396991160372)) (node (lf 30239992635415) (lf 15906676933) (lf 3359103) (lf 131955086458956))) (node (node (node (lf 112710479093899) (lf 6051198665889813790732) (lf 112710479093899) (lf 112710479093899)) (lf 125908377215173) (lf 62129856913489) (lf 6420241642551826022428)) (node (node (lf 153935386165256) (lf 91270471270436) (lf 153935386165256) (lf 153935386165256)) (lf 8117504253868195217548) (lf 2039929) (lf 7084333445201925619756)) (node (node (lf 130304007577765) (lf 134156257230956) (lf 130304007577765) (lf 130304007577765)) (lf 6241820701) (lf 3178821) (lf 7822338320538517733428)) (node (lf 8120639543) (lf 16040911047) (lf 94568939094056) (lf 138555109113976)))) (node (node (node (node (lf 7158066364012550996100) (lf 78074452492296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1581237) (lf 1117024664621465800) (lf 1144013272338382900)) (node (node (lf 5435940873) (lf 127552744914956) (lf 5435940873) (lf 5435940873)) (lf 57729259987013) (lf 68727597867093) (lf 9371864809538799108124)) (node (node (lf 1368227) (lf 1359910) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 1720444884563509310) (lf 136350985551916)) (node (lf 3288703017) (lf 17114587351) (lf 3539291) (lf 109964048269376))) (node (node (node (lf 9597689991) (lf 7674593206973476683784) (lf 9597689991) (lf 9597689991)) (lf 8523341879) (lf 130307900154029) (lf 1144024264971190307)) (node (node (lf 46732801187861) (lf 101164599672846) (lf 46732801187861) (lf 46732801187861)) (lf 114912455598217) (lf 9298276040563618382004) (lf 1080959575597105192)) (node (node (lf 8486322024707295297670) (lf 130853695766576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1098999269653250196) (lf 3490073) (lf 9298059828740921819182)) (node (lf 3691421747) (lf 1990819) (lf 3277175) (lf 131954818023496))) (node (node (node (lf 109960357789828) (lf 114358336749576) (lf 109960357789828) (lf 109960357789828)) (lf 614467) (lf 140203907735783) (lf 16912449603)) (node (node (lf 5838921751) (lf 134150351650836) (lf 5838921751) (lf 5838921751)) (lf 44535388872717) (lf 136905775308983) (lf 13422362664)) (node (node (lf 57727112224777) (lf 114362497499206) (lf 57727112224777) (lf 57727112224777)) (lf 680011) (lf 3359023) (lf 7379562419573154644020)) (node (lf 135802102669479) (lf 15369543845) (lf 3539327) (lf 117661971955796))) (node (node (node (lf 112711552966797) (lf 81373255860236) (lf 112711552966797) (lf 112711552966797)) (lf 7822338331541218279556) (lf 132507192107241) (lf 9371720694350722990108)) (node (node (lf 1279072873654419468) (lf 8560081973902582349860) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1712209) (lf 136905775554745) (lf 7527082324569524437036)) (node (lf 1062946280693858444) (lf 15101305045) (lf 3211591) (lf 136351522422836)) (node (lf 3825639465) (lf 15503777959) (lf 116559171977256) (lf 9372062999808240975958))))) (node (node (node (node (node (lf 1138821) (lf 7674476113383164837896) (lf 1138821) (lf 1138821)) (lf 8120639529) (lf 108807456308923179341512744) (lf 11544059948)) (node (node (lf 918828892453707908) (lf 6494001588452941152268) (lf 918828892453707908) (lf 918828892453707908)) (lf 12027736542807803314182) (lf 1085498367919587536) (lf 7379508363183486566428)) (node (node (lf 10537312397) (lf 1343524) (lf 10537312397) (lf 10537312397)) (lf 123709085556937) (lf 136905708437688) (lf 105564659515436)) (node (lf 131403384938639) (lf 16980353237) (lf 3375445) (lf 109963377180726))) (node (node (node (lf 10000343173) (lf 7674512142180183867400) (lf 10000343173) (lf 10000343173)) (lf 1482909) (lf 130857723322570) (lf 918839882200670272)) (node (node (lf 5436219401) (lf 7674512145478718750734) (lf 5436219401) (lf 5436219401)) (lf 57729796874309) (lf 112434676557187077582389300) (lf 138548935098396)) (node (node (lf 810742502000967812) (lf 107763951239216) (lf 810742502000967812) (lf 810742502000967812)) (lf 12544308438262509879316) (lf 3162371) (lf 7379508373079091216430)) (node (lf 62126769446953) (lf 123709958095056) (lf 3228003) (lf 116561118134336))) (node (node (node (lf 11208351879) (lf 7231916385199915925512) (lf 11208351879) (lf 11208351879)) (lf 1441187619047669808) (lf 130307497500845) (lf 14227767363)) (node (node (lf 954848892909928580) (lf 1163278) (lf 954848892909928580) (lf 954848892909928580)) (lf 1044945627757707400) (lf 69826975260759) (lf 1080962874132037672)) (node (node (lf 31339370061863) (lf 114361557975096) (lf 31339370061863) (lf 31339370061863)) (lf 135804116164807) (lf 3490077) (lf 131953073193006)) (node (lf 64324987297813) (lf 7852564549) (lf 3375485) (lf 9371900862525073948744))) (node (node (node (lf 9597722763) (lf 1114120) (lf 9597722763) (lf 9597722763)) (lf 1728707) (lf 1144046262788374758) (lf 1144031961552699459)) (node (node (lf 117659959222406) (lf 101165136543766) (lf 117659959222406) (lf 117659959222406)) (lf 114912724082885) (lf 140204310323383) (lf 13690830888)) (node (node (lf 1417261) (lf 1704016) (lf 1417261) (lf 1417261)) (lf 1827027) (lf 3359035) (lf 109963242962996)) (node (lf 135252279746710) (lf 7449927719) (lf 918820090991370268) (lf 131955757547606)))) (node (node (node (node (lf 1138823) (lf 6051171642093026263048) (lf 1138823) (lf 1138823)) (lf 136902151184565) (lf 136905372803301) (lf 819754099167117364)) (node (node (lf 95667109314694) (lf 96766418878476) (lf 95667109314694) (lf 95667109314694)) (lf 1035945575462789314) (lf 1085497268139327664) (lf 7379562406379015110684)) (node (node (lf 157236471513102) (lf 7674638259462424887334) (lf 157236471513102) (lf 157236471513102)) (lf 131955422757064) (lf 208915598835820) (lf 8855337969871575646252)) (node (lf 1071953480082833550) (lf 1826911) (lf 3359063) (lf 112162400469046))) (node (node (node (lf 11074117765) (lf 6493992579054663139336) (lf 11074117765) (lf 11074117765)) (lf 2072733) (lf 68727060930637) (lf 963875884313002048)) (node (node (lf 1225023082331209736) (lf 8560027918612425900046) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 114912455614661) (lf 139104933028069) (lf 900814488306286632)) (node (node (lf 30239724216359) (lf 108863462883376) (lf 30239724216359) (lf 30239724216359)) (lf 134705007206597) (lf 3482023) (lf 105564793733166)) (node (lf 132503030849709) (lf 1990885) (lf 3285391) (lf 138551351017536))) (node (node (node (lf 13356032135) (lf 8560081958509419560968) (lf 13356032135) (lf 13356032135)) (lf 1441187619047669808) (lf 9298240007367613317292) (lf 15033172035)) (node (node (lf 954862087519248516) (lf 7674638249566820237332) (lf 954862087519248516) (lf 954862087519248516)) (lf 13758980235) (lf 136905775538391) (lf 1080963973643681832)) (node (node (lf 57728185999399) (lf 129754720993336) (lf 57728185999399) (lf 57728185999399)) (lf 999917328870719638) (lf 3440927) (lf 8855392014166615818286)) (node (lf 16443154581) (lf 15638241477) (lf 3473789) (lf 9372081006510169096264))) (node (node (node (lf 5167620109) (lf 7674485122781442850828) (lf 5167620109) (lf 5167620109)) (lf 117111747322053) (lf 1144045712696983726) (lf 918820090991149084)) (node (node (lf 3825377289) (lf 1228822) (lf 3825377289) (lf 3825377289)) (lf 130306960629957) (lf 9150697582724241866934) (lf 16912449576)) (node (node (lf 11068532859376786292748) (lf 1949806) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1810525) (lf 3473729) (lf 9298059832039456702516)) (node (lf 3825655861) (lf 15638257863) (lf 963856087936163868) (lf 136355548954736)))) (node (node (node (node (lf 1204363) (lf 78074452492296) (lf 1204363) (lf 1204363)) (lf 516147) (lf 1117024664621465828) (lf 12080930868)) (node (node (lf 3288457229) (lf 9002947933666353479692) (lf 3288457229) (lf 3288457229)) (lf 1035945575395639430) (lf 135256306770130) (lf 7822320292945868685340)) (node (node (lf 1835200) (lf 101166210285606) (lf 1835200) (lf 1835200)) (lf 14295916691) (lf 139104597410012) (lf 116559775957036)) (node (lf 3288719401) (lf 1040479) (lf 3359067) (lf 138550679928886))) (node (node (node (lf 1543626759) (lf 90169080578056) (lf 1543626759) (lf 1543626759)) (lf 8523358271) (lf 68726792233005) (lf 1144019866924638272)) (node (node (lf 3557007381) (lf 96766553096206) (lf 3557007381) (lf 3557007381)) (lf 114912455614601) (lf 136905641074869) (lf 864786790262095912)) (node (node (lf 1035927981531652258) (lf 1441840) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 990909030104334484) (lf 3457297) (lf 109962840309806)) (node (lf 131953275027628) (lf 1892515) (lf 3277173) (lf 9371864833728054919240))) (node (node (node (lf 4899282953) (lf 107761266884616) (lf 4899282953) (lf 4899282953)) (lf 12953526449) (lf 13503521126143666995246) (lf 16643981347)) (node (node (lf 5838659591) (lf 134150351650836) (lf 5838659591) (lf 5838659591)) (lf 59928820162635) (lf 140204444672183) (lf 1116998268757737512)) (node (node (lf 57727649128485) (lf 114362363281476) (lf 57727649128485) (lf 57727649128485)) (lf 778333) (lf 3309861) (lf 7379517383576880857140)) (node (lf 65424633159703) (lf 15906676901) (lf 3383707) (lf 136353133035596))) (node (node (node (lf 112711552835723) (lf 6493920523659648335884) (lf 112711552835723) (lf 112711552835723)) (lf 125908377247941) (lf 62129722695761) (lf 6715389547731715719196)) (node (node (lf 153935386148872) (lf 91270471270436) (lf 153935386148872) (lf 153935386148872)) (lf 8707800064226900869260) (lf 66528440393833) (lf 7527055302971760164908)) (node (lf 15906250925) (lf 8389369933) (lf 3195205) (lf 116560312827956)) (node (lf 35737953542185) (lf 16040911015) (lf 98966985670696) (lf 139654620758136)))) (node (node (node (node (lf 1089541) (lf 6051198663690790535176) (lf 1089541) (lf 1089541)) (lf 1581229) (lf 1117024664621449416) (lf 864791194952532022)) (node (node (lf 5436219407) (lf 135249326424076) (lf 5436219407) (lf 5436219407)) (lf 40136939708425) (lf 68727597867061) (lf 116558702215196)) (node (node (lf 29140078370853) (lf 127554489745446) (lf 29140078370853) (lf 29140078370853)) (lf 1744981) (lf 1720444884026638398) (lf 138550008840236)) (node (lf 4362477613) (lf 1843297) (lf 3318163) (lf 7822320312737077985344))) (node (node (node (lf 10134560903) (lf 91268592222216) (lf 10134560903) (lf 10134560903)) (lf 516143) (lf 132507057823949) (lf 1144024264971190339)) (node (node (lf 117108525670547) (lf 101164599672846) (lf 117108525670547) (lf 117108525670547)) (lf 128106595131529) (lf 9298262528114529304756) (lf 864790088797028392)) (node (node (lf 26940786663461) (lf 135251742343216) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3375389) (lf 9371846805035894243374)) (node (lf 1482805) (lf 8929278100447367282850) (lf 3424633) (lf 136352864600136))) (node (node (node (lf 13422895238) (lf 8560226073697495678984) (lf 13422895238) (lf 13422895238)) (lf 680003) (lf 132507192058031) (lf 17046986878)) (node (node (lf 100065692762246) (lf 7674638250666331865110) (lf 100065692762246) (lf 100065692762246)) (lf 59928820162573) (lf 140204310421719) (lf 963880277192015912)) (node (node (lf 31339370061833) (lf 127556637229126) (lf 31339370061833) (lf 31339370061833)) (lf 1558297154291384394) (lf 3424565) (lf 105565196386356)) (node (lf 135802102669463) (lf 7047274567) (lf 89620666974236) (lf 131955623329876))) (node (node (node (lf 774704907278172292) (lf 82472767504396) (lf 774704907278172292) (lf 774704907278172292)) (lf 8412634141899923931268) (lf 132507192074449) (lf 7527055294175667142684)) (node (node (lf 156136825397268) (lf 96768029491236) (lf 156136825397268) (lf 156136825397268)) (lf 5436448841) (lf 136905775456441) (lf 7896017206044386557996)) (node (lf 91276186993368266130636814) (lf 15101305037) (lf 3375437) (lf 138550545711156)) (node (lf 8120639541) (lf 9076870068535266164902) (lf 116553870237736) (lf 5239505895649074839560))))) (node (node (node (node (node (lf 1204357) (lf 76974940848136) (lf 1204357) (lf 1204357)) (lf 106115288719541) (lf 136905372803303) (lf 11677319203)) (node (node (lf 1171471) (lf 6789194529629104635916) (lf 1171471) (lf 1171471)) (lf 118210990497927) (lf 8892402629997261095088) (lf 7527082315773431414812)) (node (node (lf 157234323701774) (lf 127554355527716) (lf 157234323701774) (lf 157234323701774)) (lf 132505178579145) (lf 136905708339384) (lf 9298023798844391161900)) (node (lf 96768768655502) (lf 14832803997) (lf 3391829) (lf 7896107283534492270646))) (node (node (node (lf 11074084997) (lf 9002677715489687502856) (lf 11074084997) (lf 11074084997)) (lf 2072757) (lf 1941613) (lf 12886237248)) (node (node (lf 1225005487863463944) (lf 82472901722126) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 44535120437257) (lf 112434528969722038816768052) (lf 139648446742556)) (node (node (lf 1026915284114751620) (lf 8560172052492199690288) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12544308438262509764628) (lf 3187075) (lf 98967723868206)) (node (lf 7583703081) (lf 106994141370981130044981282) (lf 3260771) (lf 117660629778496))) (node (node (node (lf 13355835527) (lf 7305703361494888349704) (lf 13355835527) (lf 13355835527)) (lf 1441187619047669808) (lf 9298240007368016167084) (lf 14362001443)) (node (node (lf 954862087519248530) (lf 8707601874500905631764) (lf 954862087519248530) (lf 954862087519248530)) (lf 1044949476249747592) (lf 69826975162455) (lf 1116991671687872552)) (node (node (lf 26940786663433) (lf 135252279214136) (lf 26940786663433) (lf 26940786663433)) (lf 135804653068487) (lf 3522845) (lf 136351119769646)) (node (lf 11363716797751741530132) (lf 6778560549) (lf 3391869) (lf 9298122893429356281928))) (node (node (node (lf 111060205011083) (lf 127552476479496) (lf 111060205011083) (lf 111060205011083)) (lf 1613893) (lf 1080995317913796782) (lf 774704900767809564)) (node (node (lf 1543675913) (lf 108861718052886) (lf 1543675913) (lf 1543675913)) (lf 112713566560397) (lf 140204310192311) (lf 14362001448)) (node (node (lf 59926672416805) (lf 127557308317776) (lf 59926672416805) (lf 59926672416805)) (lf 1827019) (lf 3391803) (lf 7822320306140008218676)) (node (lf 135252212498582) (lf 6912794663) (lf 10469531676) (lf 136353804124246)))) (node (node (node (node (lf 1204359) (lf 6124958618387998687240) (lf 1204359) (lf 1204359)) (lf 105565532897460) (lf 132506789388489) (lf 864790095440904244)) (node (node (lf 11678113930) (lf 7674728317161321299980) (lf 11678113930) (lf 11678113930)) (lf 963880284776317062) (lf 7986913395) (lf 105563585773596)) (node (node (lf 15101075613) (lf 8560081975002093977638) (lf 15101075613) (lf 15101075613)) (lf 5839167571) (lf 208915598835804) (lf 112161729380396)) (node (lf 130853629116558) (lf 794719) (lf 3408215) (lf 117659958689846))) (node (node (node (lf 13221601413) (lf 6789140484234552836104) (lf 13221601413) (lf 13221601413)) (lf 4362592311) (lf 68727060930605) (lf 1080969471201927232)) (node (node (lf 1543675923) (lf 6494001589552452780046) (lf 1543675923) (lf 1543675923)) (lf 128106595147973) (lf 139104933028053) (lf 918828887084204072)) (node (node (lf 56628540153895) (lf 114361021104176) (lf 56628540153895) (lf 56628540153895)) (lf 121510330671253) (lf 3514795) (lf 8855301942174068244526)) (node (lf 132504104607919) (lf 1876131) (lf 3408241) (lf 139650862661696))) (node (node (node (lf 1122313) (lf 96766150443016) (lf 1122313) (lf 1122313)) (lf 175926222979120) (lf 1957999) (lf 15033983072)) (node (node (lf 1237015) (lf 96766955749396) (lf 1237015) (lf 1237015)) (lf 1053954476615417994) (lf 136905775538359) (lf 900825483422728232)) (node (node (lf 57727112241161) (lf 130854232637496) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553951382) (lf 3473695) (lf 8855401021365870575662)) (node (lf 1098979476296204436) (lf 15638241445) (lf 3506557) (lf 116561923440716))) (node (node (node (lf 5167751181) (lf 78074720927756) (lf 5167751181) (lf 5167751181)) (lf 125907840344261) (lf 1974385) (lf 10469310492)) (node (node (lf 153933104447496) (lf 6494001601647080685604) (lf 153933104447496) (lf 153933104447496)) (lf 130305886822541) (lf 9372063017957162926262) (lf 17046683688)) (node (node (lf 11068532859376786243596) (lf 1998964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 8389402717) (lf 3522881) (lf 9371846808334429126708)) (node (lf 35737953558569) (lf 15638257831) (lf 1116978477548462108) (lf 138554572243056)))) (node (node (node (node (lf 1335435) (lf 8559928836122088685576) (lf 1335435) (lf 1335435)) (lf 516139) (lf 1080992019110461640) (lf 954862087988478004)) (node (node (lf 5435940877) (lf 9076734909961325903884) (lf 5435940877) (lf 5435940877)) (lf 1646665) (lf 2007157) (lf 112160655638556)) (node (node (lf 303139) (lf 8560226090190170095654) (lf 303139) (lf 303139)) (lf 16309215443) (lf 2089087) (lf 117659287601196)) (node (lf 4362477615) (lf 15101321431) (lf 3391835) (lf 8855401025763917086774))) (node (node (node (lf 4764852231) (lf 6494001586253917896712) (lf 4764852231) (lf 4764852231)) (lf 4228309039) (lf 132507057873101) (lf 13422362691)) (node (node (lf 5704491029) (lf 8560081961807954444302) (lf 5704491029) (lf 5704491029)) (lf 128106595147913) (lf 9298276040563618513108) (lf 900815587817930792)) (node (node (lf 1035923583015338118) (lf 127555160834096) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1098999269653364884) (lf 3375385) (lf 7822320302841473335342)) (node (lf 131954281685166) (lf 1990891) (lf 3309941) (lf 117661166649416))) (node (node (node (lf 9195012228) (lf 108860778528776) (lf 9195012228) (lf 9195012228)) (lf 565315) (lf 140203907735787) (lf 16643981379)) (node (node (lf 5838659603) (lf 1212436) (lf 5838659603) (lf 5838659603)) (lf 44535388921869) (lf 136905775440087) (lf 1144019866924613672)) (node (node (lf 31338833158153) (lf 127556503011396) (lf 31338833158153) (lf 31338833158153)) (lf 761931) (lf 3457321) (lf 100067638165556)) (node (lf 93696104730989123407855638) (lf 16443547845) (lf 3408255) (lf 138552156323916))) (node (node (node (lf 112710479093893) (lf 6789068428839538032652) (lf 112710479093893) (lf 112710479093893)) (lf 117111747289221) (lf 13577312605488510795824) (lf 7379472334386467536924)) (node (node (lf 1286173) (lf 6789194542823244169252) (lf 1286173) (lf 1286173)) (lf 8707854109071898132620) (lf 1693419988130267192) (lf 8855220876281263800364)) (node (lf 130304007577741) (lf 6241755165) (lf 3293509) (lf 117659824472116)) (node (lf 4362543157) (lf 16577781959) (lf 105564055535656) (lf 139654889193596)))) (node (node (node (node (lf 4630618117) (lf 6124985639985762959368) (lf 4630618117) (lf 4630618117)) (lf 1581213) (lf 7449976939) (lf 12215148598)) (node (node (lf 3288440841) (lf 1146892) (lf 3288440841) (lf 3288440841)) (lf 57729796874311) (lf 66528305913909) (lf 117658213859356)) (node (node (lf 29139809902597) (lf 101166881374256) (lf 29139809902597) (lf 29139809902597)) (lf 64327135043605) (lf 140204243271902) (lf 139649520484396)) (node (lf 62126769446957) (lf 193520556818524) (lf 3408225) (lf 8855337980866691924032))) (node (node (node (lf 11208302727) (lf 8560036922513145774088) (lf 11208302727) (lf 11208302727)) (lf 8523341871) (lf 132507057823917) (lf 13690830915)) (node (node (lf 117108525670533) (lf 114358739402766) (lf 117108525670533) (lf 117108525670533)) (lf 128107132035209) (lf 9298276040562678857908) (lf 900818886352863272)) (node (node (lf 31338833174565) (lf 107764488110136) (lf 31338833174565) (lf 31338833174565)) (lf 65426780905495) (lf 3391773) (lf 112161863598126)) (node (lf 64324987412517) (lf 1876069) (lf 3449251) (lf 138551887888456))) (node (node (node (lf 13422895236) (lf 9076734907762302648328) (lf 13422895236) (lf 13422895236)) (lf 1614019) (lf 140203907735727) (lf 17046683715)) (node (node (lf 117657878806662) (lf 96767089967126) (lf 117657878806662) (lf 117657878806662)) (lf 100344827939109294114947140) (lf 140204310421687) (lf 1080973869248479272)) (node (node (lf 57727649128457) (lf 1622086) (lf 57727649128457) (lf 57727649128457)) (lf 1827037) (lf 3506485) (lf 8855301945472603127860)) (node (lf 135801968320663) (lf 7047274535) (lf 774708756574732316) (lf 136353669906516))) (node (node (node (lf 918820095354028164) (lf 6493992581253686394892) (lf 918820095354028164) (lf 918820095354028164)) (lf 8412670170696942895236) (lf 132507057856721) (lf 95667980976156)) (node (node (lf 156136825397260) (lf 101166076067876) (lf 156136825397260) (lf 156136825397260)) (lf 7583965261) (lf 136905641238713) (lf 7527091331768779194412)) (node (lf 91277957943850287122169870) (lf 16980386013) (lf 3457357) (lf 139650057355316)) (node (lf 4362543145) (lf 66528037642313) (lf 138549404860456) (lf 6051162634893771505672))))))
set_option maxRecDepth 524288 in
private def p15207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x146a2e5c5cb05c1266e4cd83e9082d172e2bf85428a570fdc4ff44f78b9614ac27b4a3184c60daa517c04b051d28b629a854e8b4b0adc2d240438086037a515c3990a4128a602389fa8b4f01142d342eb87b60baa065c02b019528661ed80331431289e1ed803305010bae019827e855b0ab401782ea944b012c4d94a23878e09aa50ec3ed143928861658424943f0fb420b4a1d85660cb22d4c3fb026d101613585a90809286e2c4859487b30f640944a198252088c0934a1787b604a250ac483082d0a461ed812682e305c4093412580820a42013c02702490be6013805685eb0bd41b182f88b4f06142d345bf8b7e16ea509c4b509660a02508c331050116b61f885ac941f12d41994a0d879210522e0c03d0b81282e1ce8112941300f42774a0787e626922e0c5c100ad278e1bd833481af035c00045bb803e16ea4edc0d301a21e1a4e6c3cd04f926ae014804100b1267619a836905e51756020828e8b4b01042d24067859a019a2e4c03d139e170600380de8b7f16a42df43dd87ba0a122dfc3c1080916ee16d89cc8b67142424885068b5b267427445a787ea04da149c3fb052516961f682928b430fc44d542eb84be0baa2cdc03b00ad15c612f89e28aa715c42a945478ae2151a29dc5a10a7515fe2d9857e8aaf16cc2ab45358b6614d22aec5bf0ab914962e485248433172410c45678baa159a2b0c5d50ac116662d685ba8003170400043a78b4e0e9a2cbc5a5074d0d762cd835c8b2b16641ae45678b2a0d72292c59706b908662b3821880031494000433b87e60a3201bc0370675270e01e89e6865b09844ed431b84be270a176c25f05d90b3e12f832c826f046c09b4135823604d2131c263059d04a608c8128824f0464093427b84be09ea140c25f05010a4e130829284cb099418d41258232049213ec25f04f909e612f827883bf01240ef434987ee0d220ecc04903b104ee026813a85d70bac13e4a0586220d2a501c49109e1280601f811b030204da4ffc041136127f60618015802a01f24fdc3f3136127e601f805693ef084c4fac223037127ce01e805683b700fc0ed49f1859a0bda046c057000a02324d5c25f0922278c23084f083bf046c0ef89aa9333266402b41db8236076a2c3c5c90b0d0cbe0bb81b886570cbc19549ef8202030a4d1c0471349076e1fc81da868f01344d14345868e0d121a4c26100960d2414945b9848604422d5c5b90b5515962ea8565043127b624884e886770f8c142429184c20fb415b829081cb046c072433986720d8419d427f84be09fa4f5c02500ad27a61f5841493cf008c02b4577820204421a2c34506d504e608d81388a5314a42bb4083802a020a0edc1db027115ee23d89ae8aeb14fc2a540cb820a032a0ecc3ef03b113b62ba857a89d713ac27683f106850ede1b382f086a70fc427883b708d90d461a8836506a526b602689ac93cb0c441a749e389220f5c1de446984be11a24f0c007000603724efc00301bd277624884fb09d90a36130828c93b7011c148497789a61354070459d92ee042a072c04d0b390386072800f01c112fe10281ff0ec112ee05880c2889b12fc1d684ba889311341d5844893b30c141be82f882db0dd40378477086a05b44ebc5cd0ab316cc2ac432b86560daa032c06500f9275624883d7097113be05880de89d713ac1d984ee93a7097c1bd837d0501158e2df856286270c4c24a49d180ca022a142c259050916d62d685b48b0715e42c145898b7e16222dec3e90829048e08b8555024514ae29585bc84d7095c13545798b8215e2090c1170241273e01e8058939b095c1e082a504d5124e249836a810b02c406240818102001404249cb870609b417944e78736139c29049c98472034408549c788260c1c24649c58462092a23bc4350a210d0e1cc8522819b0dd42168476818f0d0c2c8854c80bf031c00380cc80bb017c001805c938700c413d49c1802a003c045429580960a5229cc5bf0a710a56130834907ee0a52196c3cd04f1076608d81d902710ca6194832d06d526fe10f8112937b04541c0811093770e0c17b45b786220daa176c3d305da0a02294c5290b6d26e615689b0936f120c0db49b5856626ce1f689b0851f098414749b184c20a424d6c261135926be2108464935b0fec14849ab87f204e205fc0bf017a006a4d4c3b70971269e1c18334934b098414a49a384c20fec14a413b82360fec09d49a186fa0c14179499f892212da2e1c37d05e515d62e185748b3b0fec09c458d8baa16322c8c52b0b2115562bb859d0aa916a62ba85c30b51107621084468837106c1d4841c933b0ecc1db846493370ea41d584648b6314bc2e7452d8a5a16c2386c1a9033a1c324ccc0050115265e1bc8995893a143a4c9c56f049126462b5853f8b9214fa4c7c56f048d2636131826506d5262e187832493130c3c1a149878352092a4c2c0b3092e0cda4c1c42f02d926061bc842f0a2125fe1bc80fc8b4707e424e82470a1a15be2e3856a88d70de4287446987ae09fa048c469076211aa047c08f001a0242298c5310add149e29385a3074d156e2ea855a8b5f0c4419b447788ee14442d785c78b92171a4bec24b12f704344bcc5690a9317542a449778bb215462d085508ba717542e945458ba617542b4452f8a5e1512299c53f0b9214ca4bac2cb05e109360f8822f0499) (q (ReplayFast.packedGroup 6 0x124c25e4a6b802e004453544238846119a0ebc1ed03ad2c2e04a8a7c95ff090457f49d7846a275a501c50714061422584c8c31262026443048eb81ce23aa54cc197158914560fb89911471070e2eb85db03862a62256c1f90491110e2a485d314fa298404384ac87130e2422144ad889e063a221c443095a1452257c4af0a2910d621a854093fb00ac4fe455f960a2a4a29dc53b0abd26a61e889a88a07125c2814129879e04a2189c4a906252c1e4d3836913952c162a385d1132d2a4e1bc8a3881fb0dcc05d80fc845f08bc1244a5d804a030a2d8c0cb0b622972524c2391525285e0198a16838714fc2e3897f038611aa06dc0db0726075c524810a90d7001c0078056896312c41de446386f221ac082446188c2118a062c00301892c0e45f88930126216a580c3950482042a53ec24114f92bf614b8a228803100457e8a34939f27844e74aff849225e45684afd893613da033c07300cd2bee18889a784da269a57cc3d1088d275e561851c93070684217898313ae1432535c08b14d52bde01d89d095eb12cc255813295e70c44444c38304da0cca2dbc3830b6d20464f38023001a01f2401c8031022024c04d888886330c641b54af18a9a10d629c80f082df01bc21a816e95df17642a88a1095db08d41254aeb840a014407a4ae988261422573c56f049528ce2b7846a864f0dcc05b832685e30e0c178455b8a8214e407743f5816e28ca0bfc23d0a92156c086817f071a0fd2435c54710d52b6641c882b02b220fa4c8c9910491031e1878393018d2a2e29980ac921f0dcc54548fb93ce008c56c48ef91de23ec487884c91df2b9c0a7815b11dd24464278911028223f2573c82d028620da089c22d022510564f58025001e03121f7c3ef08292b9603680fa955b0c5c26684ab0929167612083950b3a2982527caad0a990b8e17f82e28a5f01a429748b386f2293a096c195025a20da435c5d10a252046408886b014222ca401c8111006025c4244ae38a7e0412519c97f0a8e28ca570c0d311512b7e2a885d90a3508ee1c982410476036c2ce4add9296219e56d814d0296219a56dc9151082055c47a452f8a5e0412046c03b0119148e4a488ed01d621921fac44f0a4504e60c5818707ea00fc09c4ac991162b244254ad9801a01fa56bc24302292b564f089f295a703440eb4ad1872a272216ec37505ba1442567c05110a52b3611781f104912b1e0598ac69597033c0854ac9812622e2563c06901f12b1655d80ca95872a642ed4a4f8a2216c4082456586be293a0bec5490ab605f42b24aa3872a2a8a4bec39312f92ace24b8ab2958308f40864abf86f22afc07e4a97811208f454b4abf8b6211aa55ec3070882121209bc049026d074e0b181d306b52aee4c8824a95730e0c54d4ab792f2092a55ac233040629e45084ab3884e1432558c26f153d2abe54f8aab050129661c1826d15220cca0e9ca590a7905f60be81d3020d2ab629c80f295572a7c0018029134a0b1a554c02f059101160228138954f01440554171833a05c2552c41309152a8e044810c954327cc0f3424592f2091254fc2c9058201044d24a9d812e223254dc26d05e1118e23183bc938b065c4e24a998a62092254bc39302192a56068810682e311dc0b685d1042e14c4125402d805a05c2549c0db0726042a548c36905e129762168a5c9507068c541435b86f20d6a4c0c98106f216c41ad4a8383fe093a099c3bd13fe04cc0f149ff899e13641de435788b211741de42d386ae0b4a1c3c387150504261c981088a370e5428d423b847627fa511c0211445294e1b88a52916f0f5c45b429180660a42149c04d05252a3e12085490ba60e5428d810b0982033c1a74a6f86ee29ba28dc2410a352a361b88a8b816e03f24ffc39113fd2a2626784d914d92a1e1be830907492a161b9835a81970ddc0654a8381822a0625a8336818f031c0854a7f821a28b40554a118726034c085410586f203fa065c06d01fd020e01581050106032a45bc031142122be53f88b702be053c45748b7916e051c4584a7f901e20440a488168aab000c4d843c784da0b22090c3c7004204820bcc3ef082d048613585550241049e016812682e700cc0b9412787aa05e40934a5f89fa27a22dfc4810792287a233c3f108cd05ce0b98a5e87cb0f9423982a5028616fa53ec395021929ee1bc851094f325e412445a9809a16a2357c06d0d5d29de0e28614935326a42234a75806212ea384c3b10895048e091826a8cef19dc036870894e708cc124410981a60422538c0c1041d29be03880fe94db10dc21e83bc8847108c1b54a6b8236061a534c2c905860fb44d2435b80d603fa169c35b05a60c8a533c4d307361482532c45f0a45091e12385458a8a146a1fcc49d093e1f0a09ac3f90269298e1b0834e94c309041ca851c94bf0f540934a5d86ea144252dc4d50a4129662ad817e88ef0dd423b4439887e10e41de4a57846a29061c88a4094ab08d428d4a338ba228ca529c4a30a1d29460fa81a5048d293e1b382f6949b0f4c13f498f931e143a525c56f0a2129262b1854c948f0f5c13e4a4587ea04d2487c141121d162e2a3858a9487171c2874a418986146a51fc3110699033617f80cc947b126c24e876694770fdc1464a39816a03f251bc311066528d61b8849b0a1d28ce24d846a8643162419049ff8992) (ReplayFast.packedGroup 6 0x147a31ec1a7154d081e10381e28017002c4df463b840e079231cc2411421172e028819b14fd169620985068af3240458c88488a8b054c09e8155107d149e005864e828f23c447b8147105d0b4e18780b705a6159a28cc245158112d60cd811d10fd126606988ec885308cc4c3422f83ee08ba1f3cac112f229ca1dfc23d15450c9607e858b06490e8e0fb824882cf21dc43a88730382059c28943898ade29ca1c2c20703c10d36209848c8693088408841f586fe07ae1cc83a48017002c31c81eb03e90bae1cb834a853712f42844261872e0d3212fc37f01070e5c1d24013867e21f2005c00b04be0984041400b852e004c0058058848f01b42e541eb874607aa10cc5410b120c8a0fac25f04c20b0c009800b00ad07be03488b283d70e844c641d189fe12e20e7c0231551070e15f8483083506fe05c80b50ce1069636180b70cd1052e41e829a826b0cd45238336825f264c53d4123896a1422021c9c1008504861758305144d047e1848081113d04360b3888081db0f5c2d740e5816e10d448740838106257a06cc86501da235a06bcadb029604fc41a408390ca0a744ac407185960bda031c2bd00b9011626d80dc807f0afc50a4037964600861e6895910ca13f4208802106922522010c03f0dda0f241e78411004200dc3d086cf045a089c1c2822b07121a343ad879d0e021e6405d811d00e210c44638083110500de010803f0792104401b86e104560e2435680450db100de27e8411079200fc010803703ea104427e805d159d00de03182271292073c37081ef006e089c26084db09aa1f1c3e6839103fe08d412340638eda08ac1c486f90ec60116218896a806f1e241138754804300fc37683cd07920f3c20883bf09fa048c3cd8063006e1afc01081ef0ea900de03184f909fa10441e783c9079a1bb401f879b077e130402281f5006e24fc4a8894d11fe08d412b8499085a10a408b8a51144615a42b985d30a4e114c28c40458d9207ac49f894d11fe10b42178120806f018c01f83eb09f213f420883cf07920f34376879b077e06940fa8921127e25444a688ff04ae12642168429022e288c2b985790a4e00dc48a812f01ae0cf42a24037808a039409a88bd1286060c01b894e81af05041f388530b4a250a031c4d509b600fc27e8411079e0f241e686ed02461e6c26080630ede1afc3b481a500b5018e20884d509b6074427c84fd079e0f241e686ed007e1e6c26081c30dc6151431e863b034a07d41198393049e24fc4a8894d11fe15a42b5842d023e06fc2a48a230432042c086857300c6036406b41c3846a070c36e81ff1586146a0e1c05b0386067c0d282290d59070e11a839100b629540d281c30cd5048e09182230e0210bc4b54123837a0efc0e7802103e207fc26086c909b6135436e805b0dc5008649f894d11fe10b42178021024515162a284db09aa1f222a2c78709a61e2a0e7c19f034a088c356405b846a0e442a28aec807f1bb42068411164e00fc36f81ff0f3d00fe1e68959007e2c9c36283cf081a1bb4482815113ea24d201fcb27082200fc1a48864807f103437686d3164e13f427c83cf0d8a073c208802503e200fc0ff86cc807f016c01e803f03c11b1620686ed16521d7c36281ff164d2cae5618a54965313f459481fb12912ca620686ed0da607dc593c4fd12910d8e1b4836306652c961b283a49647104402e46ed8dda0f3c20884fd00ba2524482815710c91bb61e683c9081a0f3c20886ed164a0b4459140c5801e0312591c05d16462c9c4324b2380ba25644b58905085e2c8c0904b2780a61b7a1a4c29d01d6257c1a488ec964b2c9436f86d9085a25aa592c05d164528de1bd8a368ddb08843764b2380a62192590c37d076e0e922d7c37b0b5d15d64bf857502152c7e51c857514212c760cf824a95cb067c2178a4b9496092a491c3ed051920f641e82a90546248a488c37715c920c641889109637136c1a5490d90aa0a944314849909205044864919879a2462564c3d705012b061198a1092570124277492781122b02402c8030132025404e88048ffb029405187fc922f0034001807c90df028c04e80a50ff9213656488479636205404f886e908b056c0a08916907b249c14e892a82bf057c431814910790a6e42688450536211a58dc0950132201a58cc13d02a620ea56ec2a912a92466017827e91f3247c425815711f1057e0a3815f1231244e1e6827e83ab238c4a381d5122523ce2f9819d0bed20c6479883d027a20c2479c153028e23ca56cc3af0772112a384c3a90e1125ee119824a8e5725ec0d181950e5525ee35b81970d9d240e4ad89610546216a433c23312f51bce56e88670de6050c0ad8ad88de720bc0a788f08d571aac379814302b620f2379c831029e23ca355c90310c6050448c44b189621bcc0ca81930d551bce379819b0d6912de1d983a9096d2b9e573850e9577264c51a4a6f923e212c07688ce896306740cb81a30d5112a625484b0895f2aec5374385870a12ba578c0d315e228424ccc9bf022910761e4841c807700ec4cc4b17800a000c0454b158032004406f81e681b708e406d4b1387a212f242ec14310b92a8e0448a7e847f08fc5514b118a922842569c42f15a52c3e21785a295df02e44c54ad3893a143229dc1bb03da2b4a0e3c53b038d29061208aef14812c360f681c68927))) (q (q (ReplayFast.packedGroup 6 0x2d405c8694827b1a1405b8766807f0fac01f803703850026004813c876300241d8400b8012002a221c00908cd10e60048460877b002436443bb801210e2099c00902650d5e00483568773002436343af80121b1205fc009017d0e7e00485a082a300242b8414580120ef200dc009003501f603e8369134d00460a28151105500260048011126909361cb89a482fb27244bc824c81af035c48a88ff0282214a08dc13f123904664a58915028623fa022c3751495004608c801102fa064408d8233049615a4221865c802f0e5c543401182fa011408d845f031e004400b808a8233094c31340459332094c1cf862707720ebc2dc8229044a111c02281030c0a194432c83af077612e408c842f12e6242453b88d882fb05f410e862702a605f2202c37b0eb505f61298627032205f4202852082fb064428b8233049615a40be86088a4308cc12585690a9229f432e417d8a922a5c044865d0c0a19240b1817d09ce187a27bc48b0842123226ec4cf03c911fe1b3836513962b1c4d342f1860a0bc2071c1fd093a13dc5694007800e000c071446784121b3203ec38300f90e2e1c586ce81f70dcc07d41d187960742041c37b0105107623d841c876b00944f9402b80561af211bc43b144105f611b817c833f067c587439b847214ea09ec39b09ba148200cc2330a4d002600c821d076a17dc08d80090022014402b8467027a2102233c11910690ed600c8153845216e200cc19100320ed20a3c147027a054c41c4405811218221dac8f30346066c301439f845a08842dc8626849f02241274167892e059a1c4ca6307490c761cc8a86854b0e6453242498982031a0f0c1f9071226520e0ca33049105ae43288ed01ce235a0b4c36f073d059e05985ae829701ac07c410d8612123203ec307153500661108605043e006403e811902960434446814b823205ac0b488fc80fb002400b807c8293052441940db854a1012064c147108605044854019843e086c00480190232005c03e80db0192030c0a586f90bba17d42ff85f3020a0de405a85470ba209440b3414b80320024061811b0232066c2ef8051103a04f440f40db87720ed41d78009002224e42238ad901b611fc17483071362016408d811911de052c2fc40db843e002400b807d0436046c08c80c904a2036c43f8885110e04fc2ee85f50bfe070423140db8236046437c85790142210c416813f106d0326004801100ad01160648253008a006400480c9021e030c08d80110232036c30b85e104a217d402b80511046207409f881e81b70114064810f04a20ebc1dd8755097a006400480c30022015c0f085e90bba178406d41e18012004402b80b501b617fc2fd80b50946235206dc11b023207ec0a388cb027a2322022c0190012032408780c30c2a094c00880170116011408780090022016400b821d00fa2132022c04506f6094406d41d586162a9206dc0110032037c1dc80db073228ac1a183a50616119c1298a6a81b7036c08d81e081b70ed408d83bb09e2187c0f681d4808b0dec1cb8311008a0e9418e83348193032406d83970c02185c1bd85628c03189c0fb80db072e03243aa83af002200641dd89bd0c0212f41d2860b0cc2135426980dd0a0226d41a8460b823619ac539860b088615a2300c0db072e26f42b1c045074a0c441cb83b9076a004400b89b1060a28c2022c3970022006451f804509510c761da80111371075e4d381011395036e00c801101be036c3078619158215242a885690bb2075c18e851b0c350c7630784d5159a18320ebc60f0982075c515861a83af046c2648a730c1a07a40f040db82361d8c31680d301b618cc1208b010a9a15442b185d903ae187428d84c11629075e26481d681b71d8c316839909aa187430081bb01b6130429040c98ede002400c831d01920ebc1dd8755097a004430a87870c62128c02b85f700a2209a3c3c7870cb11c0611a87008f0f08cc380c70114a51dbe05c86148ed30dec1d245e1816e02e42f047638ce219223afc30507491d6e18583a48eab08b41a447018ba214c41d1460183da07c430745df8c0202d42ef424f90ce093a37cc5f300d617720ebc1bb03ad027e40188050ffa204c04f886c8cf701bc036867a80ff0034001807e8ddb10d44bf46e394f2042a2edc3710a49138e1198197156e249a07fc2330bae17642ed853f0aa214c407f8a7d012a092a26ec4e309ba0ef22c1c98b0b062842370c23507451b7e19b8a75066514561bc85148dbb14fc2e3897f130a143a192c991121d02ee1b980bb0649031e06980c68b0716242a643dd87320242181c29f0606160c1ee43b1876208241d983a90265135626a8a2a8db3011c14746d588261402367c27100ee0bca2b7ca350ade2b32254c3971409002e00584a88d9b002c57a446180161182364c00b151110e600584388267002c099435780160d5a363c00b13fd1b160058a6c817f002c05f43bd80160ef200dc00b00351b0e4d883b104c50cbe240832e8a3f0e6c269851e8d7f00a413d46bd816227ba356c1f115fd1a361d484e887f30fe451e876c8ce307dc1f340fb816e03ea335c9c512f208fa010c41b07d6008420b41bf837e07f40fb86d4837f1af410186c6834b06fc0d24669800e277a100c2010346093a293c19d0495002e005852688f306a423c400b873a002c08a464f8732) (ReplayFast.packedGroup 6 0xc5405e403f80a207ec07940218a0a142401f8020825702d40a54107848a041a00ac0150fd101f61ca8233008a0dd45258ae7049610cc21585690ba6295453083e1091e06ba00ac16902de058c00a899903de08cc38b819d049615a42b5856d0a92174c29f85c70aae0d6c3f5869f02fa1f9c1018a3502fe1f941ca810b14fa159c28d87db019e021c260806703ce1b9c095813100a2058405f84f5080614343db842700f905fe0ce8233049615ac29f835b0d3e171c193417d833a08cc1258569047e113c2a487eb0ada155c2b585c70ba605f43f28309072a042c2b3851b019e13040f384d10dce017409582930f6e01440ff886102c20a7c42c417d89e60674119824b0ad208fc2b5853f06b61a7c3f585c70ba610bc2288453072a05f428d86470a1a08942478777099612840bf41ef8e2e06744bd856b0a7e07bc1ad869e83df0a943f28717033a25ec2b585c703de0c9e11287e715a61dda0f7c19d054a13543f2842f03dd0b8620f83e1091e10cc0d7c4550b5606ba11fc5d314c21faa0c2c4a70b6a06120f7c23314960d540be878e836308a4088417f8b3206120b1c01502de1d0c0d88197138a15a438b8163011205fa0b7c16f002906c633587ea82d300540b787d102e21c5a000c169000106be0b48596830b05a41d3416f84860b84114869e823b07c41224049861607aa00ac9990a2e14ec34f811d088e05bc00a821d00920a9410e81af0436104c4e381d5036210f429e83570a9216cc1058566802b1a7c10e801500930de402485470ba2086c1c74049843606c200ac999023a111c0b781af06120874152869f06f2086c0d8853d0a8e15242e88567041607bc206805d047e122422c8357077213740f18669030a012404f801501bd08fe20e83bd0316010c0f241ef891a109c1de832683630de451c835b0df905be08e8999088e1a7c1b7841903de0c740b7855906b614f42a4823f0a8505be18481b1011e144c0b788c31172152c0518ae28ab31c8c1fa872088330dbc18e8563061206c42208489091a0fa423683ab08310dbe2ac852103de0dbc289816f0a9614fc1ad8a8d0e410dbe0d8836e8ab3156410e85638a2605bc2a5853f06b61c5a2acc3991456296c4bb808f00ba144c2b14447843a111a2a1c7fb07ea1fe20b7ca7d0fd504763e8869f0436032c2a18559043a1c5c08e86e7033605ba2b3c7eb15a21e3a171c42d05c5158e454881b00a6276a2a9c30b069914ee28b81108a6302dc2ba452186fa0c140f541ef860a07ba28bc999021e1e9a289c0890e85140e53e8a2d0151134620986d51566121224fc44100f61592233c0a310e1118616083f7153d07b613681ec888f1a7c3f289810e2d0e3e3f389950eed0476373811d0eed08fe10d823f0d021ca42af875086df11044e342078c7624ac103436389a2193a193c5030a2502f605e89a685bb103c246425d84622a6203bc58b064d01ce03980770035075e1b182f282d305a432d822103ad05a60b482dc84b7116c28f4169871e096c12e836f0a4a167c0b441d783ae045216ec1d70c99095e165814482cf171c29f897f02ce11aa0ebc1d70c6e014c0eb825684b30e5c4f2425784ae096416e436d851a0a3c1d4800304f90b7e13e8a3685bb21944ac89ab12bd091e50d83228177127c05d41ef84da111c24b8a5906c6109c0f789ca83af075c16f81f505f60c1431f82dd04ae096c0658377048d0b7e16f865e85c303dc08842df85be0b84182863e85c3075c1bf82e086bb245c53442df83ae0dfc16f830b05c30e941cb84670c950b7e32981d705be088431442df848206a456282dd845a179a0ebc25704ba096c32d81d705f60c1418582dd0ac6197c120863f06ea14ec2b3835d0ad215f42a9824b16160b8216ec1d7060a18fc0eb830b060a0bec32d825704b60dd416e83930ca615e421682df0b0214c42a380cb0bce043c566862885bb0dd412e825b0a760d741198553142227242bc41d785ba075c32d836d06f60e941cc865e86db0db432584610bd60de42c744618726097412d85db08c10db61c0810f074a0e341cc86630cca18d41b880d3046616520ebc2dd03ae034c32541d7872a090432d859506f2075c2f343218082279a0ebc39505ba196c120859506f20dd41b683a506ca0d9c1908521021e075c28b86248a4317b40eb86428a2f19c411286108643196c1ca82410b2a2c042a4856906e20de428b85eb021e148216ec397074a0e041be836d06c2020c19e865b0b420b742b185e70c8a195c2bc80b703e6034437642dd84ba096c2b3853d0b8a0c842f58641020a0b744b2432184ba096c2b3853d151a0c842f745a1872e196c12e825b14ce158c2b3835d0a7a154c4e485a109b60d3c0678b010cc62a342f845a18bc62a34311459584ba096c1ae85530215164e06085ae8b1f097412d83930a4a11862c78460808b06a402245798c96139c310457186fa1d7a29dc25704ba096c1ba85670afa0b7c216862f021e14ea2b1c3950cbd14ee29d837906ea179229dc25d04b60d742a3863f0196179a297c49715e51486331862b0bfa068c5764467872611842c985530c710c8612b825d04b6126c190859488c3097412c80d3068103d602881fb01e9117e0448744888f0e0c55f846b0166173c297899c83db104c18382c8838707b40f88760808b10b4022413d827a)) (q (ReplayFast.packedGroup 6 0x166422a43558db60e5435681ff07ce1e1422a8355019e13040f389ad06a113d64b7896909ea25c22d0c2250221080610086b68b3f08a43494599819e130412c814a8ac708843cd413d821e04f21f3c1ff04860f9c0a5455b816e156c487453b84f209fc2b18a8686c30d845924389872e0e22236c14f0d0d0dfe040846d10f5044e1bf81128a3f14ec54f446d88da19da269c22d0f7d096e12180f381e613441c9814a83e31354121838103d607c4269851f04b611f4107850683e30e64532816f09aa1e140f882430e56137a292c4d50f0a07c4533816f04521c3426f42f58f7e1eec17a870a89a3139c26844dd89aa134608387848947090c0a58233158215242b4898681db09f4076827a822b134408a446980ae017402082c082a311a41eb815106520b2c13e42d986ee161c05b830f05b21492023c047140d0fae3ef877b09461fca16ec4dd06ae0faa14fc90305ba0a7c42b43ad875a1a322cbcadf0c7103d605c80f4883f059420f446d82ca053c03586908237046c36a42df88421c24236415b82b60b7a2cac3f911b5056e51b80310b5d03a607488ec829f01b403786788283053c40b88b1028222b20a7c14f101e050c406414f82b6053a14fc29f10c5164e480884510ba20ea16ec2ab05b914ce0fe8af086ab08d459541c194e611541aa856a830b1c2c3df8ad30ec904be119897c823b0474524405b846a0e440ff81a3064a04bc4eb81c1030a016a298c3950482293c08540f9815a14cc07c446788ce01ac33e44b3844e1de2247c9af0965107e33d806b0d350d561aa8a4287a70f341e9848c87870fec50043038726034c2984185883e123c1e18184843f087c181458f843e1ee2083c1f101a208cc0cb8089020d12fe120839502ce175c2a5851b0216130425f458d953e0a1c160458b92da16b44b84247816e0dcc1878393048d13be06284ee8b131624333806f0cd9162603586ae8a8b15142c48961054e255a2c4c2ab15b91256212814483db133c24a40bf8a9218e205ec3af060e0bda039c413060e07b413680bd0582010403989cb017e2c1a2c0c1990342069c35440df807a037a250ca490f250e7602e884c85af0b5c250427384e62a7a1b8c371073915f6119857c864f0dc419344a189421a2a25cc3d1097115f6120823d0e61071643c81c5112915e6381842d0e0d159e1fb89a289cb0ea42724563805e15922acc1a3033a1ac21d8c70909090b5e03682d682670d5c10483b102660ebc51044b392ea1192221c3b1096612ac22183af06ae288216ec2a112b905a61838489075e0b740b4455791d20cfc4ad40e9929203a446b44f191da257c19f897088af0eb41d484f087eb0fd435042d585aa176a12dcaad09a6096c28f845708a60514206850081cf01b403586fa81b30364073451991c224b419f893c89cb103c5584435886a243a16ec30705b90fd63f687dd07ea1fba0bbcab902ee272a189c4cf0625137e119851884af139426f83af04ad053e0a788aa85eb08cc1bc8ae484af0bd44dd827504ad1516486885a8a8700c413e453b95562b220f0c37503c10fc61f881448a2f001c25d45138482130c06341f386221b7a072c0d103e60392270c10b0a9215a458e40bb861e02ea26ec40d087e1232268c9bd03d5132e265828c86c7116c1b144cb8db20fcc4d6818c83f312740fc81c0898f125c2c944bf819e0962253c0d3094e28e2169c2d3147112b6256868701721a62256c0b5016e1dca21ac4ad0a790b5e03586fe85a702d40fe8434848f0b4c07d82db05ae091a256c58d13110b4e29e82d30a81129e05a843485a71624169439d89462bba16cc2d9064506162638184843f282c1ce821f0229128603786748913117424441bf837e07ec25f43198632006a07ec7c301fa1db2073c0e710a5035e12a80d689131024245446780da01bc33942e386ea0b8a0a6c14d08350bc613682f087830ac44d540db8782036a22ac2330dc5114e55684b302891146014828083c713840f1400988ae0022073c0e711c9111e0448746862f0fcc215424596120c5c052809d10350566122815908ce22e21dbc35f076d111616382c3079a16f2075c0eb11d100961888025088a0162012c029004a0cd2222c03d008228fa21ec0890e910d3e044874a86970d2c1a7443b823614220acc2451185046e160811b058d053626b8037082d046e0148ac88233046408d814d02b223d208dc11b120d0d2e512834a8867287c1a8414980a20522215c48b09ee11b214dc5b3053505264778545029220aa20ec8cf123e03a446f441991a623ac42d41bb837602d458644078622283a201c2c100520b1a1f5c48b0912101c1dd43e186c22a421dec4b3081a1422042c9e101090e9e1fb83eb058d0e3e0d4819703461aea1b7c1970e950c9e24d8ae6863f02243964317926222e404d884e862b0b1c16183cd05010a4e11984ac849f02243a04093912e217c04988c083870a4c0e1824f0f050a4e0e1820303ee1d62127c1fd0ea5070e0f981c28497111421d8144817f0b3405f41298252285c1624245848a027404a8898848b2a74498423f881610440a241ef862e0d3a0d7c6c306d5039e07388d082ff03644a4417d821e26620b7c0150442052a0b4c3570911058e44a888f063e21e20b0c30504da0b0a0a5c111045a0052098c13103cd03ce0cb824e817b) (ReplayFast.packedGroup 6 0x1d5a003c399047203440038747020e1eaa003c053011e22ec42888e3084200f4003405982222664185806d09ce0174185805304a60d0c10e830900b2047a036c16f03820c2c17d805300da04242a78535015208740a7406d83822664044867f00da087408f423d914e172440a41c193320d0c227822106121a5c39f87d7047a02240e0821d0e1d007e1b980b7061e0e4406982410c722c7c06385830a961534262853f0b0e14e42c880fb064603bc1a082d9078a007c134826b0a521292117c241060504b61a381bc80b3162411782d7148a04b2003c37b00b20094003443586fa27c2216c3e90836105c4cd8037145510a602983be884310f418f8abb049d107e432895904d2257a1a2c95510b609a44ad432b868a28ea131c543065600361d48263001a26c2208ca8f0fb1100655b8ac087ff034c1c98435098228aa1fcc4710b390fc647388e9052620a2139c3a9082209ca1ddc4a10fcd09d6217842d0e1d098e1d5827504c50ed64b4825b12c90e6e4ac8965053a21921c7c925125e0a74425413d936604f44d8438386162a9214cc86512be0a644b4437f85ca0caa1b4c25712cd075e1c181d686ab0eec24a430b861626621a5c39716350cfe570809d066b155c4b14307874e13f44d181bc8603287423e818c85fb01ec08842f580ba014c43241d58eaa0a940ea841315d212242a98459140616cc229800b1625066e2ac86d103361c120ccc38f0331064e2c081930dee066c35d41938326065435942dd872e16da130c36104c10b26001827e858b238c4a0833f128d04e63bc80b3150100ee01d8138855711a40e942a9950e266200bc0171331078e284850703c6122a153c1d515d2154c21081e30b4904c614f825708f1015e02b89f302610a8e18289ca852f01740de41e389220fc209ac37b026903ae1cb80eb147d066614b81e303321ad214bc1e30da509ae14b826a850b0a5c14240f3855203ca150c2fd01e50a7e18080f2853b0a9c0794299854603ca149c2a101e509a614e80f284bb0a64079425b855603ca12bc3ff01e507e633d81f8840f06b416e41f3860e13920f7c3790db9035e06b883082a3175449181d281d70dec1cb8259062216bc1fb83351362000c0a840dd81d62512058c4cd03dd021604283b503e602c416281bd060a22da058c0b1052a012c283820b01b907ce284820b041a095a042c20709f2043c04284db018719a4058821b0185021608781f301c202141bd80830572101a12bc10f03e7017c28b837b03e5081e087820704ae086c02f425781060acc25442078cd2081a126c0890d71081e05880e1021e081c061405380a603ca117c467029e1bd2100c3fb009a09320fcc41f0e25039e073846c83e32084412809d1015078e0d181a7032a1cba075c0eb10b5074e2a282c901e507060c981d28237104c08d4133888608241b083bd03da04ca02ac05501e506f6163829f01e506ee0258a06830b09a407940fd84ae28aa079c0f301f905e62208309164103ce110821b0eca03cc0c2869315261efa079c0f304361d9209ec4b709e903ce29e85490b1e03cc1178221002a292431c878509aa1f02079c1850d2615042ae80f30f0a04f43de81bb093a07e209eca6701e607043c240f38b1e0e5c0f881bd027a082c26d85050a0e0f2c079837d05260da41888221092503ce10584db0a0e14141e581bd02f2136c28385050796078c079830d010503ce0798563097904f60de8201030a017c2c7813d0f7a0884226859484030c44273858f072e14f454787c083e3061434985470ba2163c0f881f904b609741cb831104020a4e10584db0696141a12ec1f90a1600540f8858f0a7a152412e87bd09aa18e43e0425d830a1a4c58281f884b707e4285858f037a061409e805f04b61ef4226849d11a9096e12d81f10b1e13543e081f90a16005405f853c84b706f40c2805f0b1e04f410e801706fd08be0c2869303f2151c2e88201932e1ef20fcc2210f7d07c63c2858f0a7a15840e08a2b09820e6a0e0c53d0a922b443e0418581fa043c2c7411d840a100207ec79b01e70d543e085b901e611bc56b85250f7a080c12d80fd0e6903ce07e8ad7023a0a4c079831d0e7103ce121818505261ef410180f2823b06143de824303e21a4c08e8ab50295047611987bd040603f41aa81f903821cf43da8197023a08b43e6411d8f7a2b5c2858375023a131c4c741c1840603f456b822d09ce13443c2873b01a215bc0e084c70e6d07e61aa87c101fa08b426887330e76078439241f1830a1ef407e87b3019614fc2b5825d040106162dc829301fa07c40c2873883e30a4c26e8ad6830b07c456b411d81fa0d5439e87cd0f8a08c419340fd95ae0a4c15280fd02ca07e4285811d05ea1a4a08ecad705260a9407e81650e1a08cc1218185029608bc08e8784845f0a4c56b84d5156a1ef20c2c23301fa07e41498ad714ce1ef4293856b0b8e142c15281650f7608940c241f989a616e207ec70b0b3e2b5c149822b054a090c11980fd0296088c11785690a9229243c284d50f7a128c3e581f90ed503f6115822315ae299c3de82a5045e15ac29f85c708520fe423580fc88532b5c1528455045f10a4117877888ab2b5c2b581670f7d0a4e1aa87c0845f2b5c11782930f7a13543c2407d872a138c03e43e7846a0e8c2b485d303ee090c1ca86710a36)))) (q (q (q (ReplayFast.packedGroup 6 0x91e12989bc84330d4c1c1830b0826098c230845703de13ec1b089bd02220b5c0fa83a71556086455e81b284330a04538833683eb0d840d9820f093e0e1c22841ef88260c2c28381ef0652115c1a9810f04c605d60d98175090907be209850706160c14134843b04d60fdc0fc842a828f0f5c1bd83d902e600b417b8a12825f11fc54287e282372ba428384d90a3d028644988910526201a049c89d0126025c0508818820b0cac01fc03f022200fc10e80c681ff1a7435286a3093625bc10d844c818f0204073889e807f00fc135830905f60b5a01fc17d02de0e4417d80e501fe1e8c150810506c218e406982410a9a14e42c880c7070e1d7401f86d0818f034c3d2830f018e0d0426082830235041652087aa81ff05bc1c880e508de03fc0698ac10a9615442e385d914ae1f5432a8105022708b43f940ff81ca05bc17d86390a9215a41b0823501fe0e1c08983a30ee1044e31c85510bb215242b4854b0b8e034c3aa8235072211bc1d186130efa04161ba866b0a22143c2ce82e114a903fe31c854b0eaa03fc08281130fc21f3c0b882230e29044e17d86390a9a1644069823507220c3c063834109820a0c08d843304ba2562082c5c707221dc43be877506ea144418782d481ff18e42a485690dc1039607280ff020a08b4350410581fe0bec0728113020a0ca43f2410581fe1f4c1bb82fb01ca07d43f88241163e12ca07fc2ff01ca0bec07f869702fa1164113825f0ee219c43e840ff81ee0d22072c0ff05fe041407f82fb0d42032c29e854901ca005412386390fba1fc418281ea81cb03fc3f781050d42032c29e854905f603943f883dd15a22c040978791019e136c1c440e594ce139c3f680830f2203943ee410585f609ac082817d08b22b042a4856914e607fc0a3412f81fe0bfc1fa40ff81fe11643eb812f0faa05f434b855f04361dc2097c7d705f605f41b08697025e1f3c182808303d600543ec81ef0c7104be487853d0a9204bc00a810901a6026c2ad412f8612299c20840ff8fa60bec0d480ff04d608cc4bd85690a922844082c329002903fe3e987d703521a5c07f823312f615ac29f8105012e04bc00a8a6702ce119c19387ce828f051c37240ff85fe06a411986970fae1f641bc8395149603fc238851c81f70c3c05b80fb06e60862068c0d301a21e5a195c2a10fb10b363d487ad085e1c12145c3e90af5006e16582cd028a0a2c00d432986120b5a13dc24b072d022e0458b1704f5022e58b89d10116293421a4279831e06da086c2530219098e129848a82b71c6c38b8ab50e0901fe135826900fd00161b6830904c603b4002800313621b0c1d482790652056a18dc269079a248c4d98309000609fc16e82e505ad0b2613482e50655098e131831a851f0a3c14683a905910846108892e88db2594432829312bd10660ec84fd07110316062841888d719a40b54469859e0a621c2c385142d09f61848135937a0b5a006c43306da0c44184830506d6003413e8543000604d2219c2cf04f21afc13d83a90aaa06f20c2c18512a90096184830500490bce13482f306ce0b5a1a2c05d053b0d1414e885504ba215a212c6ef09921b2a14ec34505260a744a941af828a0d5c212414d8836053401b8432826b0c1409a8005035d119e3ea87f30fda16c435144598f460bfc3d4445587a2267a1e5c31108a505062c98141012e026c40487ff0286200211cc4b1047100de1e580370a0907060e0899887ff0ffc4cc4435886a2662216c42d133103f607e899884c309844cc417982f22662153c2a713310a8e1518998826b04d44cc445393c6266216ec2dd13310d2e1a5899883ab07544cc413382662662100c20113310216042899881d703ac4cc43e787ce2662221c5c3133111062b8899886c30d844cc44218a762662076c0ed1331056e0ad899887130e244cc44058ed2266212fc25f13310436086899887bb12fc4cc436386c62662024c04913310f16290899882cf059c4cc41eb83d6266212cc25913310bc61788998877b10144cc431d863a26621d2c4d513310e862548998873b0f744cc41f583ea26621ccc5af13310e5e5908998824304844cc4381945626621bec4eb13310dee4e98998869b27644cc434386862662191c9a113310c261cb8998860b0dec4cc430387322662175c30913310b66182899885af0e944cc42a587422662135c381133109a61be89988107020c4cc423d93320df41f4848e82c30bac4cc415d8aee03620abc041140d051e17f86e8827f05844cc40c988e624ea008c01111fa04fc0644011828e0574008413f827e055c41b41ef83de152a11cc1d3052223ba108c84b052624a2052c30b06990266052809901362332052c8a5014a228a0fcc2530221078e0298a7e83c32a2c08240f390ca256407989688387126c12741c184a608341de82a6823f08cc270410f89ee078a073c14f0e1e01ac34b406d84a62664036808702fa0c2c184821d01020e72036c21d133205f4036811e815308e454a406d82fa2664184800705f608740fc822114fa152c29f8241072a053c10d80e70b12172c33c8a930e21001e0038059854a266201ec0d31051001e02c822513320164087808f0616014c003816f01a608f4044831f0e4e2b040fb8a4e800f26641848059021e0c2c53384e7045a070c10880070f021e543c9878d03c2) (ReplayFast.packedGroup 6 0x1a5c219803f030900c6005817d00a6034c07785370a9218e454b86a700b219fa013c0310f56009c0be86a2804f009c01d854b016a14fc3bd82270fe60d6c111871a807700c43d580270a9614fc4bf82210fe5009e002802701061f9c31c81090fea016422340278fbe243c29e85490076009c3fa83ff09ce1f9a013c0310f561f7c024871b00d603dc129890f0a7a152410d805f0ef602dc0028a7d010e02640f886eb1022009c25a4049806208743d5403b8f260eec56880a906121fd45328446806300c43fa80590e8e08c401d87df0092041c3c9404989ce0e0412487e6807700c43fa80590e8e002400280830fce2b041c9854f0a6a111c02981970852041c05382a10f2601a407e87d48063090c088811300621dec38083e70fbd00c600280310d4609ac11a82430446066c2008329029500c637582350a2a19540ff8a8300b60c942b587e702ce1f7a003cab514821eba002c06d000a00ec003830b006203cc18589ad09060c02018c30b083d0016002803100910016175830b000a0db401d89cd05310126002803b08d50016175830b009203b4088803b044a08b4002846906220e6407583a113c20d2c4ea404982060442003c00700920d3c036830b00a60bec02b80ab0f5e1d2c29a856d1389015e003804900da0dbc3d74049800e01b42be82eb0616014c04782fb072a015c039850303c601a402440738456022418f843d0c0e1cfc03e81a30499015e1ca800700da15f4175830b00a60bec25883bf03c6181c18f873f00fa1d5421e404986160174423403b86160172006c1d3001a06f2019c3090029008602e803b006610b4010841f04aa26dc4d68a1d031d00ee07984ff029a289420f403380ba03ca017c05f02fd0026185830305ae26f410d8303077a05f401d805f00b2023c017800b0702088422a834308f6116c129830b063a0b5c256803300120f4c21f8081029e222c462824f013a058a01dc303077a05f402f8059011e00bc00583810442115446d83eb118a070c21e402f86060c2c09a83030076103c0048059077a0c2c129834302fa0b5c047815904d201fc47d8a0714d200bc18a400980120d0a01dc30b091a094c08a400b8616104c005830314ce0d8c02484050066091c052403395560bb454f400b801600cc129820b014a2ba41e882a6806700cc185811100e6002c041831304e600ec1ab82290eaa06cc16f80a480770c2c202811100e60d9c189808304e6104c1c1803b02ea015c0c0804303cd015e2098755061608a40ab8aab00ae04b40c7403b8616104c1c184d915560d540e481b3031e27e409640338066002c20987550616024c1d4803b15d21b540f484db002a2a7c1e9819109bd00ee04983a90076104c18589bd0652147a049c03b0016104c3aa830b137a0b5c04983b309b21b5428382090979024e1848aae8077002c20987550616005c15481f306ce00ec08840338016104c3aa830b022209ac19482d7002a0d9c01981f30077127c1c5803b01261b5425e83b3017e06f44fc8aa0817f08044d2804b03cd024e26784d9077205840d984f6807709ac16b849f041204cc0d9810e80670c2c13583290016104c3aa87ad00661ebc3d2875d06e202fc2c240338412046a005c093001600cc0b5830b065209ac041805f03820442019c03b01260c2c005801700660c240588207065209ac040841301ce226a01dc0930616002c00b8033061202c4103832904d602040fc80a507060d5c1ea803b11fa2404051888080770c2c01980930016005c194826b061202c410381f903aa039c185838909f609841588017061202c4103832904d602041438083082600ec10d82ab13d62c5c44581550d8206940e2809d10d100ee185827c8017024c01984130616002c22b8461027609b401d82530b421d540d7829a8393159c2cd81bc8077104c185800b08c2029408782ef02b200ec1834095812a028c45f413b88260c2c01980930016118422b8361027607040e4848915560a041c38110839304ec209830b0066024c005846108ae0d843aa81ad02ae280c4ee8aab06f60a040e4833682af11741d8413b88260c2c01980930016118422b8755027606b40d78ae914060e7c1d8413b88260c2c3aa80a509ee112c086c22900270874088400b88260c2c36a850702760f5c0ab8aab06f60b5c1b380131592284c00581af09ed004e0ab86d507ae104c2838755002a0c2c0b084ab021a0bbc0d783830396011c19a85190146227400988908397027c158833f0a3106be129820e821b104c086820e82c30ebc0d741578826141c36a830b08ba098c0e5820e8277104c3aa830b03a60b0454f804102ae0ecc242820713ce1c2415483670645024e07084130616024c14a840313e606f2049c30b0826024c56a81d281270c2c36a8083002e2784564403388260c2c0f7821904ba05840de828304a600cc13e80e080670c2c10c808f07121d5400a8413061607bc10c825d02c206f4141813b03ea073c01980930d561092141c41306160c5c1c141f58616086436a825d03de094c08881b304a60f5c1bd82d7093e284c10741618daa0f5c18583610eaa0ac4014816106f6005416b80e1011e0cfc28c825303ea044212ec1ef08260c2c160825d07e6098c2d0820e84bb104c18582c103a6010421589a504a609f210cc4130616086419484d70856)) (q (ReplayFast.packedGroup 6 0x1740118031001209a400d82c1080609b4137804d10d627e406f8265004e0444031803d036a00b412a8237028a046402d83fc80c70e7416b402784d205bc0be81b703321464013839d084500b620182c1036e09540168509028e0462026c04910d6037c011845f003601740048031011a0b041368267009a22d40da822b15c2005202dc38506f901360cc81950e9e1d3404a817d01f61a0a01ec1a7004d006e031803105e600f401180491386013440881b5003605f40808a5f03321072026c07b0025006e4e18023001205bc40881b502fa006a01ec063006200f2024c3090091008e011805d0062016c031804d00ca00b42214065865e0e5a026c063004601740d5802d0099016e011805b00ba00c400482c1080627e403381ab00c9019e004802300b600c402e82c1080627e403381b10371019e0d680658522046202dc02304aa0444114802304aa016600381b8809b0c8c0be8810805309a41944023804600a44fc859b030d008e02e800900620b040188063004500c616c805c804700c4011818b15ee110c1b3804988820172018c05d07920edc220402386ae10e411e401b83321462007c1bd05b20a62004c00f0062008c0048049003601341e082d908820c2410089a30281013600780310782008c004804900360fec3798059001e00c4011800900920f0400d83fb022208a402d404987da0abc191834d059608fc50640098046003c16c8009055e0bca004c023001e00c4137803f07f6002201fc269028a0b2c05e4009801e002c00480310782006c37985a1042500c60078023064600b61b3844080470c840078023009200fc01882d9005a06cc0e9826f05de0d5c242402d8046012401f8031001e0b640e9826f05de121c1ab85a90471008e00782d9007e006c01880490046074c17381cf04d2016c1a3804d005a2744033811080b706e40cd88ee80470b64158802305550126190804880b309540a4400985b20024131825307e605a421540498036003c220820101ad00fe018800f05b209a409282af007e05f4194835c807f003c15783ed0062006c16c8269007e05144ba843703720124100844080930494418403f855e0b6401ec3c9072d00c600782d9006200f41f6827a807b0c84018800f05b2074a018c3c10036003c157826900f201d4173802d068e1aaa016c309050e0c62010c269028a092c038401b9432003c01082d900360a2417c81d28037003c16c801b004205141ea834d0b1a00fa00dc2690035008616c826907da0abc1e7814500370b2c4ba81270885003e02e800f01e6003c4d68923024a0fb4184802d079e006c002841b10620014010402d8552105a00dc00f003616fc1cb401b824a26b4418400f86360f044d686ab001e0b9409082dd078228bc0b780550079003e0078269003600c41ed802d0aca0b5a018c3c1135a1aaa00dc3c1135a05cc355400f801e0ba4018400f801e006c018c9ad078200c200dca1900360ab41728005078226b40bd80490996063418485b7162e09fa024c19311dd006e4d683c107b620c2007c9ad078228a4457800f07560f6c477801b013a164a00dc3f3000a0b241c08464801f27ec001800f06760c2413f801b0b6d00c60af8031126500fe4f381d280770b0c14e403383ee137a018c84b04b624ba013c931019224da00bc0f1042a071a006ca410295001e0028007002e00140068009004e099c019803b0106097c01886a70fc61fdc24d8077151900ee019800d0012005c01d803f0d4e1f643f5877f06ee07f4253403f806600c201dc21b022100ce013800d0012001400b826904da0ca40888221002a290410d86a70fc602ec3bf4027800a009c003c26b02fa0ca40a5817d001a00240038016804f0034013800504d20aa40bc832906ce0c8c48b89e714d1009e0028111001a00241b08017004e0c14041833308a600cc01887d90fd60ddc06982d304361dfa019c00d0012005c27980050d4e1a7c01f80d3098623a44b18a09074e27b2013c00502220034004801709e6009c353869d01fe144c12f869e804f009c018c005007e2592013c00d0012005c3f187d9016e24442a0853915d61bba006c017004e0c241548005010610cc16b826b04be26f41298345006200341c783ed136600ec196807f10dd00c627980410a5604f2013c0271246001402e846c804f0014013826306760a5a013c005002e13cc088802706760a3451d8485076613d411682250971009e0028296802f0014013800b006203dc00b803312460cec13181108067009c01880f7002e0124005800500b2103402e80331232244c21080030902022c04f4033804e002c01880f7002e012402e8005060a07ac08882530422014c42d810504ee0914051821d00ca028200bc00b000a020c533801708660414019803b00ba003201dc0051366049451280c48067002c00283448063009c3aa8005006209ac16b8033004e002c002833d0076009c02b833d0016016c4918a3b0a020cc42ea8a2f02d5016e005805d000a002c2364057867a002c024828f00ae0166002800b052d015e005805d067a01240028923122619a406983f08093002c002803b82a20d12018c111000a0d84005875502fa014c01d801501a600c405980490d3a0c140f58a810d4e1a2429881fb0cdd012605c821b0d1100ee00580050106299c00b869d0d4e) (ReplayFast.packedGroup 6 0xcc0be8022806700ac001822902fa08b43d18007089200c438281a100b224e2018c4310af100ae0158110805f0b6417a402b8006001c110800508cd00a600d8171003d000e0008002804f00a417a4021800e0b3200fc0070e31007600386a08037001c3f74017800e1fb2006c0070835002e0fe853301a6005a002c251000205f4006801b001603844f080050882273c0008405060a05fc1bf840709750016000801b080a0014006800b01c20c3404283cb057605fa00dc01b001a007456a817e803b03a400dc2f5010a05f401a400d801a136c283803702fa001c00d821b00ba105c1f683a1005d006e00684db0a0e006c042801d06c20d2c092817e803b003426d85070036021415f817e8037001c1a8838905660532006c00d001703a40be852300161052006c5c102fe05f4061400b8002101402e886b057e048c52e400388820bd2000c30902de001c152896501ca006c000817d003a0a7c00686390a9615342e385390006007c34e800b0cde03d4344401f80020d9c1b2822105e2222455986a48007003431c854b0b8e14fc069829f0042000c00f402187f229ea00fc00d0c72152c29f84f3003e1f8411582270e2a04ac3ba401d89e6003435080d30c72152c29f8021003a1f72010c00d048200041c6835f06ca08843f78a93027215d200dc00d12ca006c52087ec803700341848303053e006c261858b12e211cc1d689e912d1006e000817d001a1a8c31c854b0a7e006c3ef801d845e007a00dc00102fa1a8c06580030fa9003600683030023001c3f8400d860600340d386ee801b0c0c00083090fd605f435382a501a6004400d801d001a19a410d877f097602d4466401d860600040be86a708de0d9c1af836501ca0a7c15189a704da0bc40348333084e125c23187f70456089c4fe401b8606000418487eb02fa1a9c06987e3016e237c27788ce80230c0c00083090fd605f435382a508de0d9c00880e5053e006c084854b0a7e007438f822b02ee1fdc54687e2803b0c0c000817d0d4e0a94097401b80020c0c18487eb02fa1a9c069836706be0d941a7809b0356156c3f182a3134e09b44fe81cd06650046181800102fa1a9c008834f03561bbc38f805100d603e40f080b50fee089c3bf401186060c243f581090a9e14d431e86ee801b0a9446e400b84360002001c2d908fd0006003800d0006002c0008309029608ec3c9400380160c240a580030b2d003600583090019000e00180cf00160c240a584c300020e343d587ed023e06a4019871b04461dea001c4c100060792005c00b060600040088203004d0046005830300021ec410286d680172524001c111000208941094001800600440058001054a0bd41e3801a80170044001830906ce0d7c1b283ed024a248c15789a500160acc199804b09fe057406e89cb01c9004600180110003000418485c080230c240a58057054a000c1008011008606ec13c824480230c240184003854a000c00e80030612052c278800309fa0044291400382220c242e0800305ea002c184804301c219a40158039062a06f4137840b004213fc114800b0612010c0dc819b013e15dc537402186ca07b401081b9048900e616c8039159214040ee850880570a9401d4003854a000c18485c106120384189822d06ca0e1c1af802b066e0a9416381d102fd00ae005813f01ca0d941c3830900860a940158b02803b06f400e896480070c242e48002807b001c3e9403985720b3a01ac4150a4500c624c814a802300444b2401b85ea002c00d402580a6095c012841b10c500b600386e8804f1bc40ff87b08047001c3d4401191da00044af803905ea007415e8959000e03941688441072e0d9c181828b064625b409383e30022241200ec2f50002100c2cd800105ea0b044768969118a00d44af800701ca0b4410f809708ea227c177896a8003000402089eb01d1000617a82b712d20ac44ac82b512ca008c02088ed13d60aac17c89e711ae0074482889f015e045c2dd80a30ae624d412a814b01aa000403088c5008e0f0c4b683e51235008e17a82b500820ac415b8029071227ac15582f913ce25a400e80e903b625944ac8905113e246c07282db07be050c23780da803703944b2400388da0e6c00183b510c9000e4d989230006020c489401195fa13b4142400f800e0392004c0090036003c008802705b200ec0de83cd005a11141f78023007a062404782fd013d00b600d8009004e0b640de800f00760f342058011005a00c401d81b9007b0a44418403180420442016c009001e0044013801b05b206f401d83cd006208fc016803d046e02440c185a7048900f60dc819b052223e2018c40b05b2297c20c81d902960444018802180f60082018c1b903361462016c3c5004d004600d8009002200142364011800a09a4194800f0b420aa400d8009000a00ec1388129001e002c0df8213063a06f420484e9079a00fc173816102de0444162849f026e06cc008400f800e00b4013801b00120b6401d8271001e0f3409f817d0062088401e80e10092017c0b54049841a148a01ec21b041605f4094805f097a036428281df04a60042018c0270012006c00782d9007609c401d83cd07de086c09480d6805b009c014c2d90051009e02a801b10c9003e00d8009001d008e4fb8051004607fc10287aa8047214c00dc0070092))) (q (q (ReplayFast.packedGroup 4 0x13c1ac8acb02d5002e002801702220434001850b0036002c1888011000d002e002801b0026000c285810d00421c140b7802f0b421d74071849d0016095c01280b300d22c1a012c50d1306171410b8b108037001400980030f4a04743684013800a04440868003046606a44bd83270ad615b42e3852d00261c540cf82250ee9004e0028017002604c4217800702b5004e00b850b05b209b400985770182075c014834c802709b416c89a706722acc1f0400380260034352800304521c72009c003001a08b411586788007004c001801a80332ad4002400380060034116868e800708b40b280030102039c01a401184da2bcc57d80110aee00641a6401b80261eb400d81a902ca016449a4013801a05f411086a4801b003407b8003018d003607b80128003005c0028001005e003414f8368802f13cc0024009802e00c44504005800a002401581a90486009449a401184d60b2c008402584520162003c0070049000600084408053001c4d44019800e2be200bc00708910046000836a8013001400b8153000200a411982430066007c0088019072a15a42a48ac10216052c06780b1001200b2014c0070fa600dc1168028806f08cc00f801d033a12ba01ac2430ab201644464033800e299c1d280e101a223b2002c033006a001400b40358222) (ReplayFast.packedGroup 2 0x1c23b850d0a5e1a5a005c0050ba615245208b010a36005406784c104b1002608680030012007c0118171003200f4013814a80130014088810d0006002c13a8009046606a402285a3044a1dc2004c1110016003c08680030a161c143d181a108ee01bc0b680090b8a173410b81010a9214d42bf80ad05c6)) (q (ReplayFast.packedGroup 1 0x4743374001801a0434004817d0cf2068400180070d4e0d0c22780cd00021a5a003c005002e000c006810d001205f433c842f0a16290400580150b8a) (ReplayFast.packedGroup 0 0x1a0024000817d003900060028009000600340be80010d3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15207 : (runProg 6 (evenMask 217) (s15207,get4 s15207 0) p15207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s15207 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6718,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1431,Z2646,Z4318⟩,⟨⟨(R Z297 u72 72),(R (R Z6952 u44 44) u108 108),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1763,Z2879,Z5109⟩,⟨⟨(R u80 Z708 80),(R (R Z7545 u64 64) u128 128),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u8 Z2049 8),(R (R Z3099 u108 108) u128 128),Z5454⟩,⟨Z1180,(R u109 Z2359 109),Z3679,(R (R Z5655 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6752,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 (R u93 Z1530 93) 94),(R u113 Z2708 113),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R u8 Z366 8),(R (R Z7030 u64 64) u128 128),(R u8 Z366 8),(R u8 Z366 8)⟩,Z1825,Z2964,(R (R Z5168 u39 39) u103 103)⟩,⟨⟨Z906,(R (R Z7642 u64 64) u128 128),Z906,Z906⟩,(R Z2157 u44 44),(R (R (R Z3260 u95 95) u125 125) u128 128),Z5488⟩,⟨(R u8 Z1217 8),(R u80 Z2470 80),Z3763,Z5715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6817 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 (R u15 Z1569 15) 29),Z2776,Z4595⟩,⟨⟨Z504,Z7150,Z504,Z504⟩,(R Z1865 u108 108),Z2999,(R (R (R Z5344 u39 39) u84 84) u103 103)⟩,⟨⟨Z992,(R (R Z7698 u44 44) u108 108),Z992,Z992⟩,(R Z2211 u44 44),Z3454,(R (R Z5559 u39 39) u103 103)⟩,⟨Z1322,(R u49 Z2525 49),Z3866,(R (R Z5767 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6862 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1701 65) 113),Z2828,Z4670⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z7342 u64 64) u128 128),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1946,Z3041,(R Z5380 u84 84)⟩,⟨⟨Z1014,(R (R Z7797 u44 44) u108 108),Z1014,Z1014⟩,(R u109 Z2314 109),Z3572,Z5605⟩,⟨(R (R Z1407 u89 89) u95 95),(R u49 Z2586 49),Z4138,(R (R Z5821 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6725,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1443,Z2660,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z6974,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,Z1801,(R Z2890 u128 128),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z7560 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,Z2070,(R (R Z3104 u108 108) u128 128),Z5464⟩,⟨(R (R Z1196 u85 85) u95 95),(R u109 Z2363 109),Z3710,Z5670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6772 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u93 Z1534 93) 94),Z2736,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z7067 u64 64) u128 128),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,Z1834,Z2975,(R Z5313 u84 84)⟩,⟨⟨(R Z933 u84 84),(R (R Z7653 u44 44) u108 108),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2170,Z3326,Z5515⟩,⟨(R u8 Z1221 8),(R u113 Z2506 113),Z3794,(R (R Z5728 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6821,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2784,(R (R Z4626 u39 39) u103 103)⟩,⟨⟨(R Z509 u76 76),Z7216,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1870 u108 108),Z3018,(R Z5353 u84 84)⟩,⟨⟨Z996,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z996,Z996⟩,Z2235,Z3460,(R (R Z5564 u39 39) u103 103)⟩,⟨(R u94 Z1345 94),(R u113 Z2549 113),Z3875,Z5778⟩⟩,⟨⟨⟨Z247,Z6884,Z247,Z247⟩,Z1723,(R Z2837 u103 103),(R Z5075 u84 84)⟩,⟨⟨(R u12 Z568 12),(R (R Z7370 u44 44) u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1962,Z3046,(R (R (R Z5393 u39 39) u84 84) u103 103)⟩,⟨⟨Z1111,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z1111,Z1111⟩,(R u109 Z2322 109),Z3614,Z5611⟩,⟨Z1413,(R u113 Z2602 113),Z4162,(R (R Z5826 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6736,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1462 u76 76),Z2668,Z4435⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z7002 u44 44) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R Z1814 u103 103),(R u113 Z2921 113),Z5148⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z7577 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,(R u109 Z2110 109),(R (R (R Z3182 u30 30) u61 61) u64 64),Z5479⟩,⟨Z1201,(R u45 Z2394 45),Z3719,(R (R Z5683 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6799 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1555 29),Z2750,Z4546⟩,⟨⟨(R u65 Z434 65),Z7101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1848,Z2986,(R (R (R Z5319 u39 39) u84 84) u103 103)⟩,⟨⟨Z979,(R (R Z7666 u64 64) u128 128),Z979,Z979⟩,Z2182,Z3339,Z5541⟩,⟨Z1242,(R u113 Z2511 113),Z3829,Z5751⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z6832 u44 44) u108 108),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,(R u94 (R u80 Z1644 80) 94),Z2789,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7247 u64 64) u128 128),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1924,Z3030,(R (R (R Z5365 u39 39) u84 84) u103 103)⟩,⟨⟨Z1000,(R (R Z7731 u64 64) u128 128),Z1000,Z1000⟩,(R Z2239 u108 108),Z3465,Z5574⟩,⟨Z1360,(R u113 Z2553 113),Z3879,(R (R Z5790 u39 39) u103 103)⟩⟩,⟨⟨⟨Z267,(R (R Z6900 u64 64) u128 128),Z267,Z267⟩,Z1751,Z2843,(R Z5081 u84 84)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z7490,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1971,Z3051,(R Z5416 u84 84)⟩,⟨⟨Z1133,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z1133,Z1133⟩,(R u45 Z2335 45),Z3620,(R (R Z5617 u39 39) u103 103)⟩,⟨(R u12 Z1419 12),(R u113 Z2612 113),Z4187,(R (R Z5834 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R Z2678 u84 84),Z4446⟩,⟨⟨(R u8 Z359 8),(R (R Z7015 u64 64) u128 128),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1819,Z2953,Z5158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7612 u44 44) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2122 109),(R (R Z3233 u61 61) u64 64),(R (R Z5484 u39 39) u103 103)⟩,⟨(R u8 Z1211 8),(R u109 Z2411 109),Z3737,Z5708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6807,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 (R u15 Z1565 15) 29),Z2764,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R u12 Z475 12),(R (R Z7117 u64 64) u128 128),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1856,Z2994,(R (R (R Z5332 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z986 u84 84),(R (R Z7681 u64 64) u128 128),(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z2186 u108 108),Z3434,Z5547⟩,⟨(R (R Z1253 u72 72) u84 84),(R u113 Z2517 113),Z3854,(R (R Z5763 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z6855 u64 64) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u49 (R u1 Z1675 1) 49),Z2817,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨(R u15 Z530 15),(R (R Z7286 u64 64) u128 128),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1931,Z3034,(R Z5373 u84 84)⟩,⟨⟨Z1004,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z1004,Z1004⟩,(R u45 Z2303 45),Z3531,Z5595⟩,⟨Z1394,(R u113 Z2557 113),Z3885,(R (R Z5795 u39 39) u103 103)⟩⟩,⟨⟨⟨Z292,Z6909,Z292,Z292⟩,Z1759,(R Z2866 u64 64),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R (R Z7505 u44 44) u108 108),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,Z1976,Z3080,Z5433⟩,⟨Z1140,(R u45 Z2339 45),Z3642,(R (R Z5628 u39 39) u103 103)⟩,⟨Z1426,(R u113 Z2616 113),(R Z4274 u84 84),Z5842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6719,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u12 Z1432 12),Z2648,Z4326⟩,⟨⟨Z298,Z6954,Z298,Z298⟩,Z1765,Z2885,Z5111⟩,⟨⟨(R u94 (R u80 Z709 80) 94),(R (R Z7546 u44 44) u108 108),(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R Z2051 u39 39),(R Z3100 u128 128),Z5455⟩,⟨Z1181,(R u109 Z2360 109),Z3689,Z5660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6753,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 (R u93 Z1531 93) 94),(R u113 Z2719 113),Z4487⟩,⟨⟨(R u8 Z369 8),Z7041,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1828,Z2965,(R (R Z5169 u39 39) u103 103)⟩,⟨⟨Z908,Z7643,Z908,Z908⟩,(R Z2158 u44 44),(R (R (R Z3261 u95 95) u125 125) u128 128),Z5496⟩,⟨(R u8 Z1218 8),(R u80 Z2476 80),Z3765,(R (R Z5717 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6818,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1606,Z2777,Z4599⟩,⟨⟨(R Z506 u76 76),(R (R Z7151 u64 64) u128 128),(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1866 u108 108),Z3005,(R Z5345 u84 84)⟩,⟨⟨Z993,(R (R Z7704 u64 64) u128 128),Z993,Z993⟩,(R Z2212 u44 44),Z3455,(R (R Z5560 u39 39) u103 103)⟩,⟨Z1323,(R u49 Z2527 49),Z3868,Z5772⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6863 u44 44) u108 108),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u113 (R u65 Z1704 65) 113),Z2831,Z4671⟩,⟨⟨(R Z562 u76 76),(R (R Z7346 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1948,Z3042,(R Z5381 u84 84)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7801 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2315 109),Z3575,Z5608⟩,⟨(R (R Z1408 u89 89) u95 95),(R u49 Z2587 49),Z4143,(R (R Z5822 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6731,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1446,Z2662,Z4394⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z6975 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1811,(R Z2891 u128 128),Z5129⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z7567,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,Z2073,Z3158,(R (R Z5465 u39 39) u103 103)⟩,⟨(R (R Z1198 u85 85) u95 95),(R u109 Z2364 109),Z3715,Z5671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6793,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R u93 Z1535 93) 94),Z2742,Z4527⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z7082,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1837,Z2976,(R Z5316 u84 84)⟩,⟨⟨Z936,Z7654,Z936,Z936⟩,Z2171,Z3333,Z5532⟩,⟨Z1229,(R u113 Z2507 113),Z3821,(R (R Z5729 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6822 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2785,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z510,Z7227,Z510,Z510⟩,(R u109 Z1905 109),Z3023,(R (R (R Z5355 u39 39) u84 84) u103 103)⟩,⟨⟨Z997,(R (R Z7722 u64 64) u128 128),Z997,Z997⟩,(R Z2236 u108 108),Z3462,(R (R Z5565 u39 39) u103 103)⟩,⟨(R u94 Z1346 94),(R u113 Z2550 113),Z3876,Z5784⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6889,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1735,(R Z2838 u103 103),(R Z5078 u84 84)⟩,⟨⟨(R u12 Z573 12),(R (R Z7376 u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1963,Z3048,(R (R (R Z5394 u39 39) u84 84) u103 103)⟩,⟨⟨Z1114,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z1114,Z1114⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3615,Z5613⟩,⟨Z1414,(R u113 Z2603 113),Z4163,(R (R Z5827 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6740,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1465 u76 76) u84 84),Z2671,(R (R Z4437 u39 39) u103 103)⟩,⟨⟨(R u8 Z354 8),(R (R Z7009 u44 44) u108 108),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1815,(R u113 Z2927 113),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z7581 u44 44) u108 108),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,(R u109 Z2115 109),(R (R Z3183 u30 30) u61 61),Z5480⟩,⟨(R u8 Z1204 8),(R u45 (R u15 Z2395 15) 45),Z3724,(R (R Z5684 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6800,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 (R u15 Z1556 15) 29),Z2751,Z4550⟩,⟨⟨Z459,Z7110,Z459,Z459⟩,Z1850,Z2987,(R Z5323 u84 84)⟩,⟨⟨Z980,(R (R Z7667 u44 44) u108 108),Z980,Z980⟩,(R Z2183 u108 108),Z3393,Z5542⟩,⟨(R (R Z1248 u72 72) u84 84),(R u113 Z2512 113),Z3830,(R (R Z5753 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z6838 u64 64) u128 128),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,(R u94 (R u80 Z1646 80) 94),Z2792,(R (R Z4635 u39 39) u103 103)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7265 u44 44) u108 108),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1925,Z3031,(R Z5369 u84 84)⟩,⟨⟨Z1001,(R (R Z7734 u44 44) u108 108),Z1001,Z1001⟩,(R Z2240 u108 108),Z3467,Z5587⟩,⟨Z1374,(R u113 Z2554 113),Z3880,(R (R Z5792 u39 39) u103 103)⟩⟩,⟨⟨⟨Z282,Z6903,Z282,Z282⟩,Z1752,Z2846,Z5088⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z7494 u44 44) u108 108),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1972,Z3052,Z5420⟩,⟨⟨Z1134,(R (R Z7847 u64 64) u128 128),Z1134,Z1134⟩,(R u45 Z2336 45),Z3632,Z5618⟩,⟨(R u12 Z1423 12),(R u113 Z2613 113),(R Z4254 u84 84),(R (R Z5835 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6747 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u94 (R u93 Z1527 93) 94),(R Z2679 u84 84),Z4466⟩,⟨⟨(R u8 Z360 8),(R (R Z7016 u44 44) u108 108),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1821,Z2958,Z5164⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2133,(R (R Z3234 u61 61) u64 64),(R (R Z5485 u39 39) u103 103)⟩,⟨(R u8 Z1213 8),(R u109 Z2420 109),Z3741,(R (R Z5709 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6810,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1566 29),Z2770,Z4585⟩,⟨⟨Z478,(R (R Z7121 u44 44) u108 108),Z478,Z478⟩,Z1857,Z2995,(R Z5336 u84 84)⟩,⟨⟨Z988,(R (R Z7684 u64 64) u128 128),Z988,Z988⟩,(R Z2188 u108 108),Z3437,Z5549⟩,⟨(R u29 Z1255 29),(R u113 Z2519 113),Z3855,(R (R Z5764 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z6856 u44 44) u108 108),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u49 (R u1 Z1678 1) 49),Z2818,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨(R u15 Z531 15),(R (R Z7291 u64 64) u128 128),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1937,Z3035,(R (R (R Z5374 u39 39) u84 84) u103 103)⟩,⟨⟨Z1005,(R (R Z7769 u44 44) u108 108),Z1005,Z1005⟩,(R u45 Z2306 45),Z3536,Z5598⟩,⟨Z1395,(R u113 Z2558 113),Z3886,(R (R Z5817 u39 39) u103 103)⟩⟩,⟨⟨⟨Z293,(R (R Z6910 u44 44) u108 108),Z293,Z293⟩,Z1760,Z2867,Z5101⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z7506,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z2030,Z3082,Z5434⟩,⟨(R Z1144 u85 85),(R u109 Z2356 109),Z3644,(R (R Z5629 u39 39) u103 103)⟩,⟨(R u12 Z1427 12),(R u113 Z2617 113),(R Z4286 u84 84),Z5861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6723,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u12 Z1433 12),Z2651,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R Z299 u72 72),Z6959,(R Z299 u72 72),(R Z299 u72 72)⟩,(R Z1788 u39 39),(R Z2887 u128 128),Z5117⟩,⟨⟨(R u94 Z714 94),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u94 Z714 94),(R u94 Z714 94)⟩,Z2067,(R (R Z3101 u108 108) u128 128),(R (R Z5456 u39 39) u103 103)⟩,⟨Z1193,(R u109 Z2361 109),Z3707,(R (R Z5664 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u93 Z1532 93) 94),(R (R Z2731 u85 85) u125 125),Z4519⟩,⟨⟨(R u8 Z372 8),Z7045,(R u8 Z372 8),(R u8 Z372 8)⟩,Z1830,Z2968,(R (R Z5170 u39 39) u103 103)⟩,⟨⟨(R Z930 u84 84),(R (R Z7645 u44 44) u108 108),(R Z930 u84 84),(R Z930 u84 84)⟩,(R Z2159 u44 44),Z3317,Z5511⟩,⟨Z1219,(R (R Z2482 u108 108) u128 128),Z3769,(R (R Z5725 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6819,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1627 u16 16) u30 30),Z2779,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1868 u108 108),Z3011,(R Z5348 u84 84)⟩,⟨⟨Z994,(R (R Z7705 u44 44) u108 108),Z994,Z994⟩,Z2229,Z3456,(R (R Z5562 u39 39) u103 103)⟩,⟨Z1327,(R u49 Z2530 49),Z3873,Z5773⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2834 u103 103),Z4691⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z7352 u64 64) u128 128),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1951,Z3043,(R (R (R Z5382 u39 39) u84 84) u103 103)⟩,⟨⟨Z1095,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z1095,Z1095⟩,(R u109 Z2318 109),Z3589,(R (R Z5609 u39 39) u103 103)⟩,⟨(R (R Z1409 u89 89) u95 95),(R u49 Z2588 49),Z4155,(R (R Z5824 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6734,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1452,Z2665,Z4422⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6981 u64 64) u128 128),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1812 u103 103),(R Z2892 u128 128),Z5138⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z7570,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,(R (R Z2079 u72 72) u103 103),(R (R (R Z3180 u30 30) u61 61) u64 64),Z5469⟩,⟨(R Z1199 u95 95),Z2382,Z3716,(R (R Z5672 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6794,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 (R u93 Z1536 93) 94),Z2748,Z4530⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z7089,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,Z1845,Z2983,(R Z5317 u84 84)⟩,⟨⟨Z941,(R (R Z7659 u64 64) u128 128),Z941,Z941⟩,Z2179,Z3335,(R (R Z5534 u39 39) u103 103)⟩,⟨Z1231,(R u113 Z2508 113),Z3823,(R (R Z5730 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6823,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1631 u16 16) u64 64),Z2786,(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R Z511 u76 76),Z7230,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u109 Z1906 109),Z3028,(R Z5359 u84 84)⟩,⟨⟨Z998,(R (R Z7726 u64 64) u128 128),Z998,Z998⟩,(R Z2237 u108 108),Z3463,Z5568⟩,⟨(R u94 Z1352 94),(R u113 Z2551 113),Z3877,Z5788⟩⟩,⟨⟨⟨(R u8 Z262 8),Z6893,(R u8 Z262 8),(R u8 Z262 8)⟩,Z1749,(R Z2839 u103 103),(R Z5079 u84 84)⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1967,Z3049,(R (R (R Z5395 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z1119 u30 30),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2329,Z3617,Z5615⟩,⟨(R u12 Z1416 12),(R u113 Z2604 113),Z4167,(R (R Z5832 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6741 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1473 29),(R Z2676 u84 84),(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R u8 Z356 8),Z7013,(R u8 Z356 8),(R u8 Z356 8)⟩,(R Z1817 u103 103),(R (R Z2942 u89 89) u125 125),Z5150⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z7587 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,(R u109 Z2116 109),(R (R Z3205 u125 125) u128 128),(R (R Z5481 u39 39) u103 103)⟩,⟨(R u8 Z1207 8),(R u45 (R u15 Z2398 15) 45),Z3733,(R (R Z5685 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6805 u64 64) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1557 29),Z2754,Z4551⟩,⟨⟨(R u12 Z471 12),(R (R Z7111 u44 44) u108 108),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1851,Z2988,(R Z5329 u84 84)⟩,⟨⟨(R Z984 u84 84),(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z2184 u108 108),Z3395,(R (R Z5543 u39 39) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),(R u113 Z2514 113),Z3847,Z5760⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z6841 u44 44) u108 108),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u80 Z1649 80),(R Z2810 u39 39),(R (R Z4637 u39 39) u103 103)⟩,⟨⟨(R u12 Z521 12),(R (R Z7275 u44 44) u108 108),(R u12 Z521 12),(R u12 Z521 12)⟩,Z1927,Z3032,(R Z5370 u84 84)⟩,⟨⟨Z1002,(R (R Z7741 u44 44) u108 108),Z1002,Z1002⟩,(R u45 Z2297 45),Z3495,Z5588⟩,⟨Z1380,(R u113 Z2555 113),Z3881,(R (R Z5793 u39 39) u103 103)⟩⟩,⟨⟨⟨Z283,Z6905,Z283,Z283⟩,Z1755,Z2852,Z5090⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z7500 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1973,Z3054,Z5422⟩,⟨(R u94 Z1136 94),(R u45 Z2337 45),Z3633,(R (R Z5625 u39 39) u103 103)⟩,⟨Z1424,(R u113 Z2614 113),(R Z4262 u84 84),(R (R Z5836 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6750,Z35,Z35⟩,(R u94 (R u93 Z1528 93) 94),(R Z2680 u84 84),Z4470⟩,⟨⟨(R u8 Z363 8),(R (R Z7020 u44 44) u108 108),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1822,Z2959,(R (R Z5165 u39 39) u103 103)⟩,⟨⟨Z894,(R (R Z7622 u64 64) u128 128),Z894,Z894⟩,Z2136,(R (R Z3235 u61 61) u64 64),(R (R Z5486 u39 39) u103 103)⟩,⟨(R u8 Z1215 8),Z2435,Z3756,Z5710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6811 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 (R u15 Z1567 15) 29),Z2772,Z4587⟩,⟨⟨Z492,(R (R Z7127 u64 64) u128 128),Z492,Z492⟩,Z1860,Z2997,(R Z5341 u84 84)⟩,⟨⟨Z990,(R (R Z7687 u64 64) u128 128),Z990,Z990⟩,Z2189,Z3451,Z5550⟩,⟨Z1307,(R u113 Z2521 113),Z3860,(R (R Z5765 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6857,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,(R u49 (R u1 Z1679 1) 49),Z2820,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z7335,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1940,Z3037,(R Z5376 u84 84)⟩,⟨⟨Z1006,(R (R Z7776 u44 44) u108 108),Z1006,Z1006⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3566,(R (R Z5600 u39 39) u103 103)⟩,⟨Z1396,(R u49 Z2578 49),(R Z4126 u84 84),(R (R Z5819 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z6925 u44 44) u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1761,Z2872,Z5106⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),(R (R Z7511 u64 64) u128 128),(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,(R u8 Z2043 8),Z3087,Z5437⟩,⟨Z1169,(R u109 Z2357 109),Z3671,(R (R Z5630 u39 39) u103 103)⟩,⟨(R u12 Z1429 12),Z2626,(R Z4287 u84 84),Z6713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6724 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1440,Z2659,(R (R Z4389 u39 39) u103 103)⟩,⟨⟨Z300,Z6971,Z300,Z300⟩,Z1800,Z2889,Z5118⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z7556 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,Z2068,(R (R Z3103 u108 108) u128 128),Z5462⟩,⟨(R (R Z1195 u85 85) u95 95),(R u109 Z2362 109),Z3708,Z5666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6761,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 (R u93 Z1533 93) 94),Z2734,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z7061 u44 44) u108 108),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,Z1831,Z2970,(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R Z932 u84 84),Z7646,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z2162 u44 44),Z3318,(R (R Z5513 u39 39) u103 103)⟩,⟨(R u8 Z1220 8),(R u49 Z2505 49),Z3771,(R (R Z5726 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6820,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1628 u30 30) u64 64),Z2782,(R (R Z4625 u39 39) u103 103)⟩,⟨⟨(R Z508 u76 76),Z7210,(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1869 u108 108),Z3016,(R Z5349 u84 84)⟩,⟨⟨Z995,(R (R Z7716 u44 44) u108 108),Z995,Z995⟩,Z2232,Z3458,(R (R Z5563 u39 39) u103 103)⟩,⟨(R Z1330 u30 30),(R u49 Z2532 49),Z3874,Z5777⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z6873 u64 64) u128 128),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1712,(R Z2836 u103 103),(R Z5073 u84 84)⟩,⟨⟨(R u12 Z567 12),(R (R Z7363 u44 44) u108 108),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1957,Z3044,(R (R (R Z5391 u39 39) u84 84) u103 103)⟩,⟨⟨Z1108,(R (R Z7807 u64 64) u128 128),Z1108,Z1108⟩,(R u109 Z2319 109),Z3591,Z5610⟩,⟨(R (R Z1412 u89 89) u95 95),(R u49 Z2591 49),(R (R Z4159 u39 39) u103 103),(R (R Z5825 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1460 u76 76) u84 84),Z2666,Z4426⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6993,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R Z1813 u103 103),(R u49 Z2895 49),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨(R u80 Z819 80),Z7572,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u45 Z2084 45),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R Z5473 u39 39) u103 103)⟩,⟨(R (R Z1200 u85 85) u95 95),(R u45 (R u15 Z2386 15) 45),Z3718,(R (R Z5681 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6795,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1554 29),Z2749,Z4539⟩,⟨⟨(R u1 Z408 1),Z7095,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1847,Z2984,(R Z5318 u84 84)⟩,⟨⟨Z945,(R (R Z7660 u44 44) u108 108),Z945,Z945⟩,Z2180,Z3337,Z5538⟩,⟨Z1236,(R u113 Z2510 113),Z3827,(R (R Z5731 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z6828 u64 64) u128 128),Z141,Z141⟩,(R (R (R Z1632 u16 16) u30 30) u64 64),Z2787,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z512,(R (R Z7231 u44 44) u108 108),Z512,Z512⟩,(R Z1920 u103 103),Z3029,(R Z5363 u84 84)⟩,⟨⟨Z999,(R (R Z7729 u64 64) u128 128),Z999,Z999⟩,(R Z2238 u108 108),Z3464,Z5573⟩,⟨(R Z1357 u89 89),(R u113 Z2552 113),Z3878,(R (R Z5789 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z6894 u44 44) u108 108),(R u8 Z263 8),(R u8 Z263 8)⟩,Z1750,Z2840,(R (R (R Z5080 u39 39) u84 84) u103 103)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z7489,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1969,Z3050,(R (R (R Z5396 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z1121 u30 30),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u45 Z2332 45),Z3619,Z5616⟩,⟨Z1418,(R u113 Z2605 113),Z4179,(R (R Z5833 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6742,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1474 29),(R Z2677 u84 84),Z4442⟩,⟨⟨(R u8 Z357 8),Z7014,(R u8 Z357 8),(R u8 Z357 8)⟩,Z1818,Z2946,(R (R Z5157 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2121 109),Z3211,(R (R Z5482 u39 39) u103 103)⟩,⟨(R u8 Z1209 8),(R u109 Z2409 109),Z3735,Z5694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6806,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1564 29),Z2763,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R u12 Z472 12),Z7112,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1854,Z2993,(R Z5330 u84 84)⟩,⟨⟨(R Z985 u84 84),(R (R Z7677 u64 64) u128 128),(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z2185 u108 108),Z3432,Z5544⟩,⟨(R (R Z1252 u72 72) u84 84),(R u113 Z2515 113),Z3848,(R (R Z5762 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z6849 u44 44) u108 108),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u49 (R u1 Z1669 1) 49),Z2815,(R (R Z4639 u39 39) u103 103)⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1928,Z3033,(R Z5372 u84 84)⟩,⟨⟨Z1003,(R (R Z7748 u44 44) u108 108),Z1003,Z1003⟩,(R u45 Z2299 45),Z3512,(R (R Z5590 u39 39) u103 103)⟩,⟨Z1383,(R u113 Z2556 113),Z3882,(R (R Z5794 u39 39) u103 103)⟩⟩,⟨⟨⟨Z291,Z6906,Z291,Z291⟩,Z1756,(R Z2864 u64 64),Z5092⟩,⟨⟨Z671,Z7501,Z671,Z671⟩,Z1974,(R (R Z3078 u44 44) u64 64),Z5427⟩,⟨Z1137,(R u45 Z2338 45),Z3639,(R (R Z5626 u39 39) u103 103)⟩,⟨(R u12 Z1425 12),(R u113 Z2615 113),(R Z4270 u84 84),(R (R Z5837 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6751,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u93 Z1529 93) 94),(R u49 Z2682 49),(R (R Z4482 u39 39) u103 103)⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1824,Z2962,(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z897,(R (R Z7636 u44 44) u108 108),Z897,Z897⟩,Z2156,(R (R Z3258 u125 125) u128 128),(R (R Z5487 u39 39) u103 103)⟩,⟨Z1216,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759,Z5713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6812,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1568 29),Z2773,(R (R Z4591 u39 39) u103 103)⟩,⟨⟨Z503,(R (R Z7145 u44 44) u108 108),Z503,Z503⟩,Z1863,Z2998,(R Z5342 u84 84)⟩,⟨⟨Z991,(R (R Z7696 u64 64) u128 128),Z991,Z991⟩,Z2209,Z3452,(R (R Z5551 u39 39) u103 103)⟩,⟨Z1316,Z2522,Z3861,(R (R Z5766 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z6861,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,(R u113 (R u65 Z1695 65) 113),Z2822,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z7336 u44 44) u108 108),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1945,Z3038,(R Z5378 u84 84)⟩,⟨⟨Z1008,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z1008,Z1008⟩,(R u109 Z2313 109),Z3569,Z5604⟩,⟨Z1406,(R u49 Z2579 49),Z4130,(R (R Z5820 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z6947,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1762,Z2878,(R (R Z5107 u39 39) u103 103)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),(R (R Z7521 u64 64) u128 128),(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,(R u8 Z2046 8),Z3093,Z5445⟩,⟨Z1172,(R u109 Z2358 109),Z3675,(R (R Z5631 u39 39) u103 103)⟩,⟨(R u12 Z1430 12),Z2645,(R Z4306 u84 84),Z6717⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15207 ok15207)
