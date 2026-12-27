import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s42355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563659344150720) (lf 1153035864822644772) (lf 57349)) (node (lf 128105521160359) (lf 92369446043676) (lf 128105521160359) (lf 128105521160359)) (node (lf 127007083520135) (lf 9298122893429356281928) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876133) (lf 1062977065811017832) (lf 1876133) (lf 1876133))) (node (node (lf 11342520453) (lf 3473723) (lf 1071986461069115440) (lf 11342520453)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 1130531059214909452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 8560181037701221892104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 3539321) (lf 9003056061838852423768) (lf 12013723795)) (node (lf 105015777091751) (lf 6641602578033813061672) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 140747555692566) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549875) (lf 140747018207246) (lf 16980549875) (lf 16980549875))) (node (node (lf 352291) (lf 783718705078321192) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 135250333057072) (lf 2072797) (lf 2072797)) (node (lf 141303956283609) (lf 140747555078166) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 729663413244969092) (lf 3457291) (lf 1107976775717486630) (lf 729663413244969092)) (node (lf 11745468587) (lf 7895963154052764991516) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 16844718107) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1130537662861443182) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3391821) (lf 140751448506448) (lf 42333143932939)) (node (lf 3691405331) (lf 138550143057966) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 138001058480142) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 675616913140924428) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9297942731852075089960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1130533259848810532) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511223) (lf 9076861011850404134926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229469349) (lf 1008900885470511148) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 7896107279136445759534) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 138004682702958) (lf 1843297) (lf 1843297)) (node (lf 1007723) (lf 9076734915458884042774) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1220741) (lf 3440925) (lf 8707908129171172032550) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 7896026204447548293148) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027399305) (lf 936833943771676680) (lf 14027399305) (lf 14027399305)) (node (lf 136904835899593) (lf 8781316786604770230280) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11611119757) (lf 3318163) (lf 1108019661100728436) (lf 11611119757)) (node (lf 101716973740197) (lf 136351656640566) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449555) (lf 738675560972320788) (lf 16443449555) (lf 16443449555)) (node (lf 7449944113) (lf 8560181039900245147660) (lf 7449944113) (lf 7449944113))) (node (node (lf 5972877333) (lf 11274838056) (lf 5972877333) (lf 5972877333)) (node (lf 1116998273120780456) (lf 9150485872852442087464) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1007709) (lf 1130517866820010022) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 891813891221798932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100617059377319) (lf 864791194952532022) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702576) (lf 7896071253637961613364) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 1071965573368102982) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 7674593222366639472676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 1062958370958917680) (lf 13355786375)) (node (lf 61026184060967) (lf 9372062967922403770396) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1130484879725854732) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1153012773199069192) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171597) (lf 3342697) (lf 8560262142076933308496) (lf 1171597)) (node (lf 9002857885867424645268) (lf 117661435084876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 747682760361295894) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 738668407435853838) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 13690830883) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 12349300784) (lf 1728667) (lf 1728667)) (node (lf 66528306077785) (lf 828752501456273430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26940786663461) (lf 1117002669690388552) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 9372080995515052818484) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1107999867945271376) (lf 1876069) (lf 1876069)) (node (lf 9445881521099197104318) (lf 1044936279626416164) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 90119) (lf 3293443) (lf 8707908128071660404772) (lf 90119)) (node (lf 128104447385737) (lf 100066027552796) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457260597382) (lf 9150548943038434689100) (lf 126457260597382) (lf 126457260597382)) (node (lf 7047274535) (lf 1099005862830047336) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 3408193) (lf 140753461166128) (lf 900812293645844612)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375923727) (lf 1130534357749841932) (lf 6375923727) (lf 6375923727)) (node (lf 139104127393965) (lf 1153035862943596552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1946329107) (lf 3391869) (lf 9076861052532334362712) (lf 1946329107)) (node (lf 135802102669479) (lf 7895981175048344272936) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 90170355744804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 7674737325460087685134) (lf 16980582645) (lf 16980582645))) (node (node (lf 1466531) (lf 1008898686447255592) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 9150548925446248644652) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 17181925424) (lf 16980353181) (lf 16980353181)) (node (lf 136905641107641) (lf 1044936278686892054) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 1044936279760633894) (lf 2483101701)) (node (lf 15772016811) (lf 9371702679952213475356) (lf 15772016811) (lf 15772016811)) (node (lf 14027399367) (lf 698136016694919176) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 140753864188020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 1108004267937939544) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 109963242962996) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1130517865209397262) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 7305649320498383061004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659591) (lf 10469531676) (lf 5838659591) (lf 5838659591)) (node (lf 101717107974313) (lf 8264952085320225423400) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 1107975678689460260) (lf 14564384969) (lf 14564384969)) (node (lf 65428660084791) (lf 828744804740546580) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125906229436549) (lf 810743601377476654) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 8265105211006091182126) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 135252279517302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 8781623039076013375510) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 108863999754288) (lf 1543577607)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 1044920334828765192) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 7305586267904576503816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 3473761) (lf 8707800060372300988486) (lf 112710479093893)) (node (lf 134702859493557) (lf 112163071557696) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810649) (lf 101165472841748) (lf 1810649) (lf 1810649)) (node (lf 7315529777) (lf 8707800028486463782924) (lf 7315529777) (lf 7315529777))) (node (node (lf 153937533648916) (lf 11678277678) (lf 153937533648916) (lf 153937533648916)) (node (lf 499755) (lf 9298077839840896450600) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 1130531060959739942) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 1071957876316946452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875314855) (lf 1116992774085738550) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028272) (lf 9371846808334429126708) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 140750777180230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 891802890870849572) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 1044949469739221040) (lf 11208417415)) (node (lf 34637770711055) (lf 100066832859176) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432139) (lf 747682759690207244) (lf 14027432139) (lf 14027432139)) (node (lf 9224444023324234301610) (lf 972852292208689160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1712271) (lf 3408241) (lf 9076770976141740277840) (lf 1712271)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 137998776008726) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867123) (lf 7969732108252646506510) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12684861581) (lf 14362001475) (lf 12684861581) (lf 12684861581)) (node (lf 2056383) (lf 9150395803058917769260) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 114359611818032) (lf 1810525) (lf 1810525)) (node (lf 1693419988264484952) (lf 828753600967917590) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727649128487) (lf 963882481382768716) (lf 57727649128487) (lf 57727649128487)) (node (lf 1876169) (lf 9298167919530025418806) (lf 1876169) (lf 1876169)) (node (lf 7852630117) (lf 1044953871208480856) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002305) (lf 140749837729828) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1153051257985663012) (lf 1204357)) (node (lf 1044928033423917192) (lf 117658213859356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 9372081008709192351820) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3522881) (lf 1071965575314260038) (lf 9597722763)) (node (lf 4362477615) (lf 98967723868206) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879407054862) (lf 140747891376140) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1135037413930401964) (lf 1153040260990173192) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626131) (lf 3506557) (lf 9076861061328427384936) (lf 99516339626131)) (node (lf 135801968418967) (lf 9371720700947792756776) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 891802896575283236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 7969930266636251168782) (lf 16712114357) (lf 16712114357))) (node (node (lf 88253503491431971867082756) (lf 783720904101576748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 138002669437008) (lf 8523620447) (lf 8523620447)) (node (lf 136904835801273) (lf 1107986673470193686) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9463472261) (lf 3391763) (lf 8560181054193896308774) (lf 9463472261)) (node (lf 26941055131685) (lf 9297933718055750565916) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013063) (lf 747682759421771784) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121032777) (lf 5534653800828964536328) (lf 8121032777) (lf 8121032777))) (node (node (lf 11610988683) (lf 3424599) (lf 1099005864776204392) (lf 11610988683)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 1062934733740933134) (lf 5839151123) (lf 5839151123)) (node (lf 131407344877742) (lf 101164465389580) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 810737553593761820) (lf 118209782145159) (lf 118209782145159)) (node (lf 136901614297257) (lf 7896026211044618059816) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272265) (lf 91262686642203) (lf 15101272265) (lf 15101272265)) (node (lf 113038991888536552793096246) (lf 738671705970737172) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 936857584546742342) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675216444) (lf 1153049058022850582) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 129754720993328) (lf 2617368583)) (node (lf 846771849111306380) (lf 8265060165114212745244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 630859) (lf 1071941932593037320) (lf 630859) (lf 630859)) (node (lf 1117020816129196200) (lf 1153003977105915912) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 3195235) (lf 8707836089169320017990) (lf 1171471)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777813) (lf 1130512368053829652) (lf 1777813) (lf 1777813)) (node (lf 1657385143260282928) (lf 9076861010750892507148) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 516123) (lf 9371909852132142661672) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968232630) (lf 7969930269934786052116) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005338427527) (lf 963875884313002048) (lf 127005338427527) (lf 127005338427527)) (node (lf 17248559295) (lf 9371864822732938641460) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 1044949473161969744) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 1062939679261065252) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3506485) (lf 1044953867785797680) (lf 1122313)) (node (lf 96218744414351) (lf 117659019165736) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 138001058463756) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501029) (lf 936849886690279432) (lf 8389501029) (lf 8389501029))) (node (node (lf 1712265) (lf 3195253) (lf 9003056057440805912656) (lf 1712265)) (node (lf 11437512784544503578662) (lf 139652339056726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 936833944711200790) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 9002749776382260445198) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1581213) (lf 16643981347) (lf 1581213) (lf 1581213)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 127553751547952) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554745) (lf 891795194289455126) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112224777) (lf 1144026463994478659) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017413252) (lf 7896125303430559924288) (lf 125358017413252) (lf 125358017413252)) (node (lf 16443580645) (lf 1071975468972752984) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751809) (lf 8781541981979301953572) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 972868784883105830) (lf 1335431)) (node (lf 1400875) (lf 139648446742556) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 9372062999808240975958) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1108015258960576620) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3260743) (lf 1044949475108126800) (lf 13624500363)) (node (lf 4362477609) (lf 112161863598126) (lf 4362477609) (lf 4362477609)) (node (lf 663629) (lf 747682759824424974) (lf 663629) (lf 663629)) (node (lf 909419) (lf 1153052355618258952) (lf 909419) (lf 909419))) (node (node (lf 10537312389) (lf 3408255) (lf 1153052362329145452) (lf 10537312389)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 972867689868099620) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443547829) (lf 8560262105793049591822) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413531813) (lf 864785697394393132) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 138004280049768) (lf 15101321431) (lf 15101321431)) (node (lf 9445854497302006923448) (lf 8560181045397803286550) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 1153035864956862502) (lf 10000375941)) (node (lf 59926672416805) (lf 7527082315773431414812) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 101165472743432) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751456828358694338600) (lf 666607514862911496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 3359067) (lf 1099008063799459948) (lf 112711552835723)) (node (lf 11363716799950764785700) (lf 109963377180726) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309215443) (lf 1107970730014720014) (lf 16309215443) (lf 16309215443)) (node (lf 7449976937) (lf 140746883989516) (lf 7449976937) (lf 7449976937))) (node (node (lf 963870385950048390) (lf 1008895937198424092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 7896071247040891846696) (lf 136902151184553) (lf 136902151184553)) (node (lf 1117015867454570696) (lf 138001058676774) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672215) (lf 101165002260500) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 17248821465) (lf 1044943975603830854) (lf 17248821465) (lf 17248821465)) (node (lf 141304224653533) (lf 1153055655092715542) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 17181376560) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 9150548916650155622428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 140747891343368) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 1153011673687425032) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222795) (lf 3178857) (lf 1153049061244076102) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 123158724870216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2007189) (lf 1062934734143586324) (lf 2007189) (lf 2007189)) (node (lf 7986913395) (lf 675618012652552206) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 6641611587432091074604) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1153049057888632852) (lf 2039929) (lf 2039929))) (node (node (lf 8486285992611741450374) (lf 1135012667535679552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 9371909858729212428340) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1071971070926241872) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 140748494602276) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4899282953) (lf 3506487) (lf 140751984590896) (lf 4899282953)) (node (lf 131403384938639) (lf 139649252048936) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1130517865075179532) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1071957875511640072) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 3309943) (lf 1153051260938453072) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1071941933532561430) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724918087124272316468) (lf 7969741115451901263886) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15033958556) (lf 16912449603) (lf 15033958556) (lf 15033958556)) (node (lf 4362575925) (lf 9150449846254446313516) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 130852286480432) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 1062931982679670806) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101716168335525) (lf 1144037461594194016) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912925767) (lf 9150548936441364922432) (lf 6912925767) (lf 6912925767)) (node (lf 1941733) (lf 1130538760896692312) (lf 1941733) (lf 1941733)) (node (lf 1157564759124410560) (lf 8707800041680603316260) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 8560262117887677497380) (lf 90117)) (node (lf 128104447402121) (lf 94568469331996) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 9371909869724328706120) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3522875) (lf 1108015258624950320) (lf 13490004101)) (node (lf 1071961176664227982) (lf 109962706092076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747527) (lf 1062934733606715404) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590605) (lf 1153030365385375752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 3187075) (lf 9076843038133824847960) (lf 14161207443)) (node (lf 105015777091735) (lf 6715389554328785485864) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 140754333909014) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 936849887092932622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 819747502097350696) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 9150503889449974857772) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 138005219033136) (lf 1810589) (lf 1810589)) (node (lf 141303956283577) (lf 891813891356016662) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1089541) (lf 3178765) (lf 140748628820006) (lf 1089541)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 10402881584) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1108016360619688046) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3457357) (lf 1044953873154637912) (lf 42334217805837)) (node (lf 12282405043) (lf 139649654702126) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 891797947900542990) (lf 6510223437) (lf 6510223437)) (node (lf 909359) (lf 828744804203675660) (lf 909359) (lf 909359))) (node (node (lf 3691175955) (lf 98966985793588) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 9371729708147047514152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1071946881670430756) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 1153052356020912142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413499013) (lf 1116987276527599660) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 9150485876150976970798) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 134152767889524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1351813) (lf 3473693) (lf 1153049059096592422) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 7379562406379015110684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 1130517864806744072) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 1153002877594271752) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758603405) (lf 3375457) (lf 140753864425588) (lf 13758603405)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352149) (lf 1130494775867523092) (lf 14564352149) (lf 14564352149)) (node (lf 7449747505) (lf 8707754992490189996044) (lf 7449747505) (lf 7449747505))) (node (node (lf 5972877321) (lf 11543085091) (lf 5972877321) (lf 5972877321)) (node (lf 1116998273120764072) (lf 9298059825442386935848) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 761883) (lf 972868789379727398) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 936849887495585812) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96218610196615) (lf 900819991971561526) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702576) (lf 8265006135112823734324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 827459) (lf 1130534361642156102) (lf 827459) (lf 827459)) (node (lf 9445872513899808129212) (lf 7969741127546529169444) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 1107994367903711280) (lf 10134610055)) (node (lf 61026184060943) (lf 94569274638376) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802504266) (lf 698140415009931276) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943819) (lf 101164196954120) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026924173) (lf 3359083) (lf 8707836094666878156880) (lf 14026924173)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 82466593529878) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 828752500919402510) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 13691543628) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 16845832240) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583272) (lf 7674584207470803320854) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 22542605918217) (lf 1135017068199903304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679561) (lf 9150485880549023481910) (lf 1679561) (lf 1679561)) (node (lf 7315726437) (lf 1130538760359821392) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 1062950678135930916) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 105563585773596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789254) (lf 9298167931624653324364) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927751) (lf 1108013062084804712) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3440961) (lf 140753863868464) (lf 1006739467)) (node (lf 3288719405) (lf 136350985551916) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 1098963530625744908) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413930598604) (lf 8560262102494514708488) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3556941843) (lf 3416479) (lf 1153051261475323992) (lf 3556941843)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 137999715532836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 7969885230639977381902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 1116985077504344104) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 9371909854331165917228) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 108864000450630) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 1062950677196406806) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 1062950678270148646) (lf 1409392645)) (node (lf 15771984011) (lf 6641602571436743295004) (lf 15771984011) (lf 15771984011)) (node (lf 14564270279) (lf 698139315229851656) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 140754334679156) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121271134789642) (lf 3408207) (lf 140751985377368) (lf 9887797121271134789642)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 972862741193359374) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 9150395800859894513704) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885015) (lf 140748494503963) (lf 16711885015) (lf 16711885015)) (node (lf 69826975162455) (lf 7674521155976508391444) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6641602578041397330052) (lf 819750800632234030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 9150548926545760272430) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 138005219573878) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 1153040261929697302) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 114361557975088) (lf 2617319431)) (node (lf 103915460010125) (lf 9298059818845317169180) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906121) (lf 1130531058946473992) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425576) (lf 7674521149379438624776) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112711552835717) (lf 3490145) (lf 9076734941847163109446) (lf 112711552835717)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482329) (lf 101165002874900) (lf 16443482329) (lf 16443482329)) (node (lf 7047094321) (lf 1153035863212032012) (lf 7047094321) (lf 7047094321))) (node (node (lf 153937533648904) (lf 11677491246) (lf 153937533648904) (lf 153937533648904)) (node (lf 499739) (lf 8265105207707556298792) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 140749837598740) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127004935774343) (lf 1135007172595253302) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223011888) (lf 7896125296833490157620) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892581) (lf 140754334302278) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529086) (lf 936838887815643172) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 1062963868517138480) (lf 13355901063)) (node (lf 61026049777679) (lf 105564391079976) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 85221546786828) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1044909887320358920) (lf 1941613) (lf 1941613))) (node (node (lf 1155209) (lf 3457393) (lf 1153040265822011472) (lf 1155209)) (node (lf 65425170161703) (lf 123159664394326) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 101165472858134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306159669) (lf 8560027918612425900046) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14832345229) (lf 15033172003) (lf 14832345229) (lf 14832345229)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 138002668585008) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988130267224) (lf 8781397859094644441110) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 57727112241161) (lf 1117004868713644108) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646725) (lf 9371954895824997842998) (lf 1646725) (lf 1646725)) (node (lf 7315693605) (lf 1130531064315183192) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 7674737337554715590692) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1153052357497307172) (lf 1335429)) (node (lf 8560118005452542083208) (lf 123155772080156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1099008061853302892) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3547567) (lf 1107994372333289542) (lf 11476770955)) (node (lf 35737416605737) (lf 100067235512366) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920488879407022094) (lf 140754333827084) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298226494919463764140) (lf 1153049057083326472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312403) (lf 3539325) (lf 1153051262549065832) (lf 10537312403)) (node (lf 105015642742935) (lf 6641611585233067819048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1130512369127571492) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 8560226076996030562318) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274378863047984037892) (lf 810742501865848876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 9372062976718496792620) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 118759605100632) (lf 778327) (lf 778327)) (node (lf 9445854497302812360920) (lf 140749837615126) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10000343173) (lf 3424531) (lf 7969930279830390702118) (lf 10000343173)) (node (lf 24741897609229) (lf 6641611578635998052380) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1130494775062216712) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032745) (lf 7969624018563054534664) (lf 8121032745) (lf 8121032745))) (node (node (lf 13758472331) (lf 3490135) (lf 1108013064030961768) (lf 13758472331)) (node (lf 64324987412517) (lf 138550545711156) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761491) (lf 1071941932995690510) (lf 1761491) (lf 1761491)) (node (lf 139654017663150) (lf 891789696731316236) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 100065692762246) (lf 819744752848519196) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288703145) (lf 8264961092519480180776) (lf 106115288703145) (lf 106115288703145)) (node (lf 16711950553) (lf 91269867372582) (lf 16711950553) (lf 16711950553)) (node (lf 140204444672243) (lf 828752501322055700) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9371954891426951331886) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1130517868967493702) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050138345532) (lf 9076861016248450646038) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 130854232637488) (lf 4764852231)) (node (lf 1062952877763674276) (lf 9150503880653881835548) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 1130534357481406472) (lf 7181279307) (lf 7181279307)) (node (lf 1117020815994978472) (lf 738665108900970504) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3154239499) (lf 3260771) (lf 8781623065464292442182) (lf 3154239499)) (node (lf 134702859460773) (lf 139650862661696) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443449493) (lf 936833944576983060) (lf 16443449493) (lf 16443449493)) (node (lf 1657385142991847472) (lf 1153052355886694412) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 1007679) (lf 9150593959243499175976) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587)) (node (lf 9150697582724241866934) (lf 1153035863748902932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875298439) (lf 1008911880586788928) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559225) (lf 8265105214304626065460) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1130531063778312272) (lf 1925351) (lf 1925351)) (node (lf 141304358953199) (lf 1071946878650023972) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4899020807) (lf 3359031) (lf 1062968266563715120) (lf 4899020807)) (node (lf 131403384971431) (lf 123156577386536) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832771277) (lf 891797947766325260) (lf 14832771277) (lf 14832771277)) (node (lf 7315693645) (lf 972878683709308936) (lf 7315693645) (lf 7315693645))) (node (node (lf 114358739894408) (lf 3277173) (lf 1153049061915164752) (lf 114358739894408)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 1044920335768289302) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306044981) (lf 9076536752677232869390) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1843357) (lf 16644333688) (lf 1843357) (lf 1843357)) (node (lf 2056363) (lf 7379562415175108132908) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 138004279394352) (lf 6241755165) (lf 6241755165)) (node (lf 141303956300009) (lf 936831191234248726) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727649128457) (lf 1117010366271782998) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 1130534362850115672) (lf 1908965) (lf 1908965)) (node (lf 141304224555201) (lf 1153030367264423972) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1044926379994775590) (lf 1204363)) (node (lf 3154485291) (lf 6420223628153316507676) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 140753327317100) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 1062963873617641552) (lf 7453250302387237781643)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 85221681004558) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 5534689831825006821388) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147990677) (lf 3441023) (lf 9076897092324469669996) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 7527055300772736909352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1044925283906158628) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513076) (lf 8781623034677966864398) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95119098552453) (lf 900814494413422636) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 129754721378412) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 1153030366324899862) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 59926672416781) (lf 7896017197248293535772) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 138001058430984) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 828743704423596040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537246853) (lf 3391835) (lf 1108015263054217324) (lf 10537246853)) (node (lf 11363716799950764785684) (lf 112162400469046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430134419) (lf 140747891392526) (lf 14430134419) (lf 14430134419)) (node (lf 7449976913) (lf 1062950676525318156) (lf 7449976913) (lf 7449976913))) (node (node (lf 117659959222406) (lf 1116982328255512604) (lf 117659959222406) (lf 117659959222406)) (node (lf 864792845495992488) (lf 8265006128515753967656) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 891803996086911014) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 972858889278455828) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 7896026217641687826484) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 1130531063107223622) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653501) (lf 1153056754604359702) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 936857579513495600) (lf 9597689991)) (node (lf 1062952877763625100) (lf 9298122869240100470812) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 140754333794312) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 747672308155727880) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222791) (lf 3211625) (lf 9076861042636729712710) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 136352864600136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 1071941933398343700) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577896691) (lf 8781325797102559870990) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 13422362659) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 7379481350381815316524) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 140748628738075) (lf 1826971) (lf 1826971)) (node (lf 66528440393833) (lf 9076861015148939018260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322021408760414342) (lf 1144019869408149568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 9150593965840568942644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130534362313244752) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106334) (lf 891813892295540772) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 1062977062656868400) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 95669054717996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906611405) (lf 972862741059141644) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 140749837500424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82814444134824463330082835) (lf 3342711) (lf 1153052360450097232) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1130534358420930582) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 1153012773601722382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 17046986878) (lf 1335331) (lf 1335331)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 138004682096688) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 1071939182068629526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 92919941079177) (lf 1135043456478969976) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 9298122889031309770816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 140751985139800) (lf 15906676901) (lf 15906676901)) (node (lf 9482770506747171569856) (lf 8781587017975575740452) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8707836070477622345764) (lf 286725)) (node (lf 101716168319113) (lf 95667980976156) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200129735) (lf 9150593976835685220424) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986815079) (lf 1071984265065775208) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 3350935) (lf 140753326932016) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436399631) (lf 1130533258238197772) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590573) (lf 7969930263337716285448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 1153049062452035672) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 7379472340983537303592) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 747687708499165220) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 1062950676659535886) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368227) (lf 900812295390167080) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 9298077842039919706156) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 17180262427) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 936849887629803542) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 872488965) (lf 3195149) (lf 936849888703545382) (lf 872488965)) (node (lf 15772000427) (lf 9150341751067296202780) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098593321030) (lf 129752774959212) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577781927) (lf 1130538762373087342) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 3490125) (lf 1071975470918910040) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130512367651176462) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 1153003977374351372) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838659603) (lf 136350381572163) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 6715425583125804515368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 1130534359360454692) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69826975260759) (lf 6124994653782087483412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 9371846805035894243374) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 138005085356148) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089211) (lf 8560262110191096102934) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3490077) (lf 9076861025044543668262) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 7527136358968959959068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270217) (lf 972862740790706184) (lf 14564270217) (lf 14564270217)) (node (lf 128108474212521) (lf 675614714117668872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758734477) (lf 3408225) (lf 7969930297422576746566) (lf 13758734477)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (node (lf 2007251) (lf 85222083657748) (lf 2007251) (lf 2007251)) (node (lf 7315726417) (lf 7969930265536739541004) (lf 7315726417) (lf 7315726417))) (node (node (lf 5972860937) (lf 11544059948) (lf 5972860937) (lf 5972860937)) (node (lf 516157) (lf 9371846801737359360040) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1130522264866586662) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 972878684514615316) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005338443943) (lf 963870386754863158) (lf 127005338443943) (lf 127005338443943)) (node (lf 175926223028284) (lf 9150485879449511854132) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 1130537660177088582) (lf 827427) (lf 827427)) (node (lf 9335178535360133824700) (lf 1153012775078117412) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 140750776483888) (lf 11208351879)) (node (lf 25841409253391) (lf 95668786282536) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458444) (lf 738675560435449868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943787) (lf 891787497708060680) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171593) (lf 3285391) (lf 8781623070961850581072) (lf 1171593)) (node (lf 30239992635415) (lf 136353133035596) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 85222217875478) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 7305649321597894688782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312397) (lf 13690830915) (lf 10537312397) (lf 10537312397)) (node (lf 1564843) (lf 7896017206044386557996) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 108862053597232) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583256) (lf 1153011674626949142) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 57727112241189) (lf 1144024267454660680) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609417) (lf 8265105215404137693238) (lf 15369609417) (lf 15369609417)) (node (lf 7852597349) (lf 140751448268880) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002361) (lf 1098979475154960420) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1153049058962374692) (lf 1106053)) (node (lf 828755251310133384) (lf 109961632350236) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200121478) (lf 9371954907919625748556) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927719) (lf 1130538761970434152) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3473729) (lf 140753998102576) (lf 2885787659)) (node (lf 35737416622121) (lf 138550008840236) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322920488879407054918) (lf 1130537656284774412) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413930598572) (lf 8707836055084459556872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946329093) (lf 3441021) (lf 1153052360986968152) (lf 1946329093)) (node (lf 100617327796375) (lf 9150359772062875484200) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 101166076878884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 8560181040999756775438) (lf 16712114405) (lf 16712114405))) (node (node (lf 29140078370853) (lf 1134999476013858856) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 9150593961442522431532) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 138001998348358) (lf 6510338135) (lf 6510338135)) (node (lf 141303956185273) (lf 1071957876451164182) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 1107986674543935526) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 698140414741495816) (lf 15638012103) (lf 15638012103)) (node (lf 7047274569) (lf 140754334695542) (lf 7047274569) (lf 7047274569))) (node (node (lf 9887797121271134789636) (lf 3457359) (lf 1062977067757174888) (lf 9887797121271134789636)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 1044920335231418382) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 7969732107153134878732) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47832446984211) (lf 774708756574732316) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719529) (lf 9297969753449839362088) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 140748495478820) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 8781325800401094754324) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412526040113757855906) (lf 864786796906020910) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 9298122879135705120814) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 17181376667) (lf 15101321433) (lf 15101321433)) (node (lf 14020088513050675347548) (lf 8781695096670051434518) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 118759604551728) (lf 4764803079)) (node (lf 130304812884133) (lf 9371846795140289593372) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 1062934733338279944) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 7969669054559328321544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552966797) (lf 3514795) (lf 1153035867104346182) (lf 112711552966797)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832836757) (lf 138001058529300) (lf 14832836757) (lf 14832836757)) (node (lf 1657385143260479568) (lf 8560262104693537964044) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 153937533632520) (lf 12080930868) (lf 153937533632520) (lf 153937533632520)) (node (lf 1007677) (lf 9150548923247225389096) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363734) (lf 8781541973183208931348) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 8265060178308352278580) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 972891879123910736) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 972867685371478052) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 1071971067906097200) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 109962437656616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480331) (lf 137998104920076) (lf 15906480331) (lf 15906480331)) (node (lf 8389501035) (lf 140746615554056) (lf 8389501035) (lf 8389501035))) (node (node (lf 14026907785) (lf 3482023) (lf 8707908152260916215888) (lf 14026907785)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 138001058545686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 8707601871202370748430) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14832607389) (lf 15033720928) (lf 14832607389) (lf 14832607389)) (node (lf 1466523) (lf 7527091331768779194412) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 118757658394672) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300021) (lf 1153012774138593302) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 26940786647049) (lf 1135019267223158860) (lf 26940786647049) (lf 26940786647049)) (node (lf 1876173) (lf 8265042170506912530496) (lf 1876173) (lf 1876173)) (node (lf 7852564517) (lf 1062968269717995608) (lf 7852564517) (lf 7852564517)) (node (lf 141304358969537) (lf 8560181053094384680996) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 101166210220070) (lf 1138823)) (node (lf 1044936279962468488) (lf 136349911810076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 9371954913417183887446) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1130537662727225452) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3162439) (lf 140750777417798) (lf 13624254603)) (node (lf 3288703017) (lf 105564793733166) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 698140415144149006) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 9076861008551869251592) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147925139) (lf 3359103) (lf 1153052362060709992) (lf 12147925139)) (node (lf 135802505322663) (lf 6715398561528040243240) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 936838892849070116) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664461493) (lf 8781587005880947834894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414891845003001860) (lf 819749701120606252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 138003206307928) (lf 8523604055) (lf 8523604055)) (node (lf 9445854497302812229816) (lf 7674737329858134196246) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 33538393350181) (lf 9150368772665060474908) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 85221278351368) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 5534689829625983565832) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049483) (lf 3539287) (lf 140753059119208) (lf 95118293049483)) (node (lf 64324987297813) (lf 139650057355316) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1130534357884059662) (lf 1990867) (lf 1990867)) (node (lf 139654017630382) (lf 936825693676109836) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117657878806662) (lf 864780749122306076) (lf 117657878806662) (lf 117657878806662)) (node (lf 136902151184565) (lf 9297978760649094119464) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885001) (lf 137999849750566) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538359) (lf 7674584206371291693076) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368103) (lf 1135002774548742190) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 9298276001523035996206) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 972886381565771846) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224719085) (lf 1153051257046138902) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 134152767569968) (lf 2617434119)) (node (lf 1062944631225090188) (lf 9298077833243826683932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 614411) (lf 1098963530357309448) (lf 614411) (lf 614411)) (node (lf 1925227) (lf 828752500516749320) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3309923) (lf 1153040265150922822) (lf 3154239495)) (node (lf 134702322458773) (lf 112163608428616) (lf 134702322458773) (lf 134702322458773)) (node (lf 2007261) (lf 1044920335634071572) (lf 2007261) (lf 2007261)) (node (lf 1657384043480219696) (lf 6051207674188580175886) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1286299) (lf 12885426211) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 9298167911833444024360) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027)) (node (lf 9372063017957162926262) (lf 1153040261795479572) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6715398561535624495238) (lf 1116998271643877440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 141300197728441) (lf 9150548929844295155764) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 1062963871671484496) (lf 1990887) (lf 1990887)) (node (lf 141304358953183) (lf 1098968476816900132) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2751537157) (lf 3408183) (lf 1071975465952673840) (lf 2751537157)) (node (lf 105015105872015) (lf 136350717116456) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906513101) (lf 1130512367516958732) (lf 15906513101) (lf 15906513101)) (node (lf 8389501005) (lf 1044936277747367944) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 3252619) (lf 8781713142954398154832) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 138553498501216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415303) (lf 1130531059885998102) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300533) (lf 1153011674090078222) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075613) (lf 16643981379) (lf 15101075613) (lf 15101075613)) (node (lf 2056347) (lf 7896071249239915102252) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 129752774836272) (lf 8389369885) (lf 8389369885)) (node (lf 141303956299993) (lf 972859988790083606) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10920940892388331929636) (lf 1135024764781297750) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839069255) (lf 9298077853035035983936) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1130537661385048152) (lf 15638241445) (lf 15638241445)) (node (lf 141303956119745) (lf 7969930278730879074340) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 1062940778772693030) (lf 1335435)) (node (lf 7181033515) (lf 6715371533333206204444) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 9372063005305799114848) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 140754334613612) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3342663) (lf 1071971072872398928) (lf 1155085)) (node (lf 3691421747) (lf 123156980039726) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 137998239137806) (lf 663625) (lf 663625)) (node (lf 909415) (lf 666609713886167052) (lf 909415) (lf 909415))) (node (node (lf 12147925125) (lf 3473791) (lf 1153056760375722092) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 7895990182247599030312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 1130531060825522212) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 1153040261392826382) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 918828892922937388) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 8265006131814288850990) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 138004548485228) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 7969930271034297679894) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3375389) (lf 8781623047872106397734) (lf 1155205)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335817) (lf 891797947497889800) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 7305577260705321746440) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11610988677) (lf 3490139) (lf 140753327554668) (lf 11610988677)) (node (lf 11363716796102272647188) (lf 117659958689846) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16309182611) (lf 140754333843470) (lf 16309182611) (lf 16309182611)) (node (lf 7449976881) (lf 140749837533196) (lf 7449976881) (lf 7449976881))) (node (node (lf 963870385950048390) (lf 1144003926019784732) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 7896107275837910876200) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761939) (lf 1130512369261789222) (lf 761939) (lf 761939)) (node (lf 136905775440055) (lf 1062930883168043028) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88859811120682653817520134) (lf 963869287243235380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656622) (lf 8264961099116549947444) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9445746397716005191888) (lf 1062958374113345606) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131228) (lf 747687701318516772) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 972886377069330480) (lf 10134560903)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 128656552321162) (lf 698136016963354636) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040960235) (lf 828753600028393480) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3260777) (lf 1153051260267364422) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 138551887888456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 140754333892628) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1153003977508569102) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 13423108168) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 7895990184446622285868) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 140748629696550) (lf 1728715) (lf 1728715)) (node (lf 66528440393817) (lf 6125057705276382412822) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8486322024707295297670) (lf 963880282359513160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1098992668690514000) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106302) (lf 936849888569327652) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11342520455) (lf 3391803) (lf 1071984262045827120) (lf 11342520455)) (node (lf 1071961176664260774) (lf 98967589650476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832738445) (lf 1130522263121756172) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639757) (lf 7674737322161552801800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3424633) (lf 8707908156658962727000) (lf 10134659219)) (node (lf 101717107957911) (lf 139654889193596) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 140747554906134) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 936826793187737614) (lf 16712114419) (lf 16712114419))) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 134150821412912) (lf 15101304989) (lf 15101304989)) (node (lf 136905775325369) (lf 1098960780235505686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 128104447402149) (lf 1144050653250650179) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 8265105225299742343240) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007269) (lf 140751984877656) (lf 2007269) (lf 2007269)) (node (lf 1157564759124213952) (lf 9002947946860493013028) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 1153040262869221412) (lf 548869)) (node (lf 128105521160357) (lf 98966515908636) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661167575174) (lf 9372062992111659581512) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490266249) (lf 3375425) (lf 1108016358136594480) (lf 13490266249)) (node (lf 26941189365801) (lf 117659287601196) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747471) (lf 1071941932861472780) (lf 7449747471) (lf 7449747471)) (node (lf 130307497500845) (lf 8560226073697495678984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 3375485) (lf 8781713147352444665944) (lf 1220629)) (node (lf 101717107859607) (lf 7527046293573482151976) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 140749837549582) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400995) (lf 918826693899681832) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 17181138992) (lf 14832738461) (lf 14832738461)) (node (lf 136905641238713) (lf 972878684648833046) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 972878685722574886) (lf 1409359877)) (node (lf 11745452171) (lf 9297915703657241051164) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098593320968) (lf 698134917183275016) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15503777959) (lf 140754334629998) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474035109892) (lf 3539277) (lf 1098997068683182168) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 936833944174329870) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 828752500785184780) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691175943) (lf 10940022812) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719541) (lf 7896017203845363302440) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 1098968479434702884) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260727) (lf 675621311187435540) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692565637) (lf 1144008874291871788) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592303) (lf 9298077843139431333934) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 135252279214107) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 8707836062781040951318) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1153052357631524902) (lf 1006706695)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 1130522262853320712) (lf 15638012041) (lf 15638012041)) (node (lf 136904835670185) (lf 828744803935240200) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293049477) (lf 3440993) (lf 8560226107782356140102) (lf 95118293049477)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728661) (lf 137998641790996) (lf 1728661) (lf 1728661)) (node (lf 7315726385) (lf 8560226075896518934540) (lf 7315726385) (lf 7315726385))) (node (node (lf 153933104447496) (lf 11543273516) (lf 153933104447496) (lf 153933104447496)) (node (lf 499763) (lf 8265060171711282511912) (lf 499763) (lf 499763)) (node (lf 778267) (lf 1044926383417786406) (lf 778267) (lf 778267)) (node (lf 140204310323383) (lf 1062950677062189076) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100616656707719) (lf 1008906383028650038) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 9298059832039456702516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843811) (lf 1107994370387132486) (lf 843811) (lf 843811)) (node (lf 2089087) (lf 101166076002340) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 972891874627551280) (lf 13355835527)) (node (lf 61026049810471) (lf 98967321215016) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 936823494652854280) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026924169) (lf 3375473) (lf 9002983999846767853648) (lf 14026924169)) (node (lf 65424633258023) (lf 138552156323916) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 82471626866710) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 12684861589) (lf 14362632278) (lf 12684861589) (lf 12684861589)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 138001997414448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 747680004737122326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 26940786663433) (lf 1144024264971190339) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758963845) (lf 9150548930943806783542) (lf 13758963845) (lf 13758963845)) (node (lf 7047258149) (lf 140754334384208) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002337) (lf 1107986674409717796) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 9076861023945032040484) (lf 1138821)) (node (lf 1044936279962468516) (lf 112160655638556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 140754334580840) (lf 7986798663) (lf 7986798663))) (node (node (lf 80396297311661228071944203) (lf 3506497) (lf 972886383511928902) (lf 80396297311661228071944203)) (node (lf 3288719401) (lf 139649520484396) (lf 3288719401) (lf 3288719401)) (node (lf 12322920481182422974478) (lf 1107970729880502284) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1067481769849749676) (lf 8781623031379431981064) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3557007381) (lf 3473789) (lf 8781713156148537688168) (lf 3557007381)) (node (lf 135801968418983) (lf 9297933724652820332584) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 138001058660388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 1153030365788028942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078338053) (lf 1144006675268616232) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 114361558589520) (lf 794719) (lf 794719)) (node (lf 141303956054201) (lf 1098979474215436310) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 140749837746214) (lf 2483200005)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 738675560167014408) (lf 13490512009) (lf 13490512009)) (node (lf 8121032805) (lf 5460866824533992112136) (lf 8121032805) (lf 8121032805))) (node (node (lf 10537246859) (lf 3359063) (lf 1071984267011932264) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 1153011673955860492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 783715955829489692) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 9371756729744811786280) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 140754334023716) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975031351) (lf 1153003977911222292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412490009117514285188) (lf 918829992434565166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 17181925560) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347516) (lf 9076843001849941131286) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 127555697705008) (lf 1543626759)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1130533257969762312) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 8781325793804024987656) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980775231620) (lf 3539297) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 136352327729216) (lf 134702591025301) (lf 134702591025301)) (node (lf 2007257) (lf 891797948303196180) (lf 2007257) (lf 2007257)) (node (lf 1657385143260479536) (lf 8707836057283482812428) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 9298122875837170237480) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 1153030366190682132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 9150503893848021368884) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 1130522267685158992) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 1044925280483147812) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 140751447654448) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 112161460944936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 101165472776204) (lf 13758980237) (lf 13758980237)) (node (lf 7315742797) (lf 891813890416492552) (lf 7315742797) (lf 7315742797))) (node (node (lf 1712269) (lf 3178869) (lf 8781695128555888640080) (lf 1712269)) (node (lf 11437260579116744491030) (lf 138552827412566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415315) (lf 891797948437413910) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867109) (lf 8781388847497343172622) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 7896026213243641315372) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 138003205521456) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 101165136478230) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727649128485) (lf 1144026466477916236) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679493) (lf 9150485886046581620800) (lf 1679493) (lf 1679493)) (node (lf 15906709733) (lf 1130533263338471512) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751841) (lf 8707755005684329529380) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 936839987327270950) (lf 1204359)) (node (lf 1044936279962452104) (lf 138548935098396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 9298276023513268551766) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1108015258624950299) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3211591) (lf 972891881070067792) (lf 13624270987)) (node (lf 4362477613) (lf 109962840309806) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 738675560569667598) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 1153051256106614792) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 3383707) (lf 9076870070726705397868) (lf 99516339626117)) (node (lf 135802505322647) (lf 7084333443002902364200) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 1130517866685792292) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414894044026257412) (lf 819749694678155308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 9297969756748374245422) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 127555698122856) (lf 1040479) (lf 1040479)) (node (lf 9187586568371679461560) (lf 7969885235038023893014) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1122437) (lf 3408153) (lf 8781587019075087368230) (lf 1122437)) (node (lf 26941055082509) (lf 9297942725255005323292) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 137997836484616) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 6124985639985762959368) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093899) (lf 3277145) (lf 1071986466035187820) (lf 112710479093899)) (node (lf 11363464594523139899412) (lf 105565330604086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728659) (lf 1098963530759962638) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983726) (lf 972854491231944716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117659959222418) (lf 963859940924637212) (lf 117659959222418) (lf 117659959222418)) (node (lf 136901614280873) (lf 9371765736944066543656) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 101166211096614) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672231) (lf 828753600833699860) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 9372062977818008420398) (lf 12819292335) (lf 12819292335)) (node (lf 15101272273) (lf 1130522267014070342) (lf 15101272273) (lf 15101272273)) (node (lf 141304224719037) (lf 1153052356557783062) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 135252279214128) (lf 4764917767)) (node (lf 1062952877763674252) (lf 9371864809538799108124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 1107970729612066824) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7674584199774221926408) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189164187654) (lf 3342691) (lf 9076843028238220197958) (lf 1215997189164187654)) (node (lf 6936804533563976614036) (lf 117661166649416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810581) (lf 1130531059751780372) (lf 1810581) (lf 1810581)) (node (lf 1990771) (lf 6124994650483552600078) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 9371954888128416448552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1107976778201088038) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 8781695095570539806740) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707362447522) (lf 1135012670153392192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559293) (lf 9298122882434240004148) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1130533262801600592) (lf 1892515) (lf 1892515)) (node (lf 141304358887647) (lf 1107975676205858852) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4899020805) (lf 3424567) (lf 1108004263508508720) (lf 4899020805)) (node (lf 131404458746023) (lf 138549740404776) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432077) (lf 936833944040112140) (lf 14027432077) (lf 14027432077)) (node (lf 8389500973) (lf 1062950676256882696) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422724115) (lf 3277175) (lf 9076861048134287851600) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 139653010145376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 1062934734277804054) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250681444) (lf 7674593210272011567118) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1843393) (lf 16912769148) (lf 1843393) (lf 1843393)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 138004547862576) (lf 1843421) (lf 1843421)) (node (lf 141303956299961) (lf 1044917583901753366) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10920940892388331913224) (lf 1135030262339436640) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6912811079) (lf 8265105220901695832128) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 1108004265991782488) (lf 16443613413) (lf 16443613413)) (node (lf 1157564759124410592) (lf 8560226089090658467876) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1071947978161651750) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7379454319987958022172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 9372081019704308629600) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1099009161364930670) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 3457353) (lf 1107999869891428432) (lf 24740957888523)) (node (lf 3557187603) (lf 136351119769646) (lf 3557187603) (lf 3557187603)) (node (lf 794705) (lf 101165472792590) (lf 794705) (lf 794705)) (node (lf 1040495) (lf 7969660049559096819724) (lf 1040495) (lf 1040495))) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 8264925063722461151272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1062939682415673380) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511255) (lf 1153049057485979662) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517145063557) (lf 963864889196724268) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091037) (lf 9371810776238875213870) (lf 16980091037) (lf 16980091037)) (node (lf 139653010940118) (lf 130854233006190) (lf 139653010940118) (lf 139653010940118)) (node (lf 1040507) (lf 8781587010278994346006) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 1153040263003439142) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 9297969746852769595420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 1130512367248523272) (lf 15638077641) (lf 15638077641)) (node (lf 128108608430249) (lf 7674512142180183867400) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13758472325) (lf 3539291) (lf 140753461772398) (lf 13758472325)) (node (lf 11363716799950764670996) (lf 123157516910646) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777875) (lf 698140415546802196) (lf 1777875) (lf 1777875)) (node (lf 7449944145) (lf 7969885229540465754124) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675913) (lf 11275624488) (lf 1543675913) (lf 1543675913)) (node (lf 1116994424628740264) (lf 8265042157312772997160) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761931) (lf 936839992360697894) (lf 761931) (lf 761931)) (node (lf 136905775308983) (lf 140747420860436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88859811120685952352403462) (lf 1116991674574110772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 828753601907441700) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 1044943972181000240) (lf 11208302727)) (node (lf 26941189316623) (lf 9371954881531346681884) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 698139315498287116) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 8781397851398063046664) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722761) (lf 3309929) (lf 1153052359779008582) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 139651399532616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 738675561106538518) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 6125057700878335901710) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 13422362691) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 66528440295513) (lf 738672805482364950) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1384489) (lf 1008916278633300040) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 1089999768121016482) (lf 1130537660848177232) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 9445881521099733975230) (lf 972878685588357156) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13490004103) (lf 3440955) (lf 140753058463792) (lf 13490004103)) (node (lf 1071952929991475342) (lf 100067101294636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480269) (lf 1044920335097200652) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639725) (lf 7969885227341442498568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 3449251) (lf 8781695132953935151192) (lf 12013707411)) (node (lf 135802102669491) (lf 6420241649148895789096) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 140747891458070) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 972855590743572494) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 774711505823563816) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7896107278036934131756) (lf 8389140541) (lf 8389140541)) (node (lf 1810637) (lf 138005084799024) (lf 1810637) (lf 1810637)) (node (lf 141303956283625) (lf 1107967979624464406) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101716168335497) (lf 1144052854756982908) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 9150548940839411433544) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 140754334449752) (lf 16443547813) (lf 16443547813)) (node (lf 1157564758855778496) (lf 9076734923155465437220) (lf 1157564758855778496) (lf 1157564758855778496)))))))
set_option maxRecDepth 524288 in
private def p42355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aae30e87d32556495a956c5e30c714aae2ec86b689e713cc2788566800f488446c400580d23f040358feb0c26018c7738001000a001c12f81bb10b6221444e83fb09ba138409b830b1ffd4aa60138f3501fa3f74953c30b02654a9613081baa5471f4c800450f8e9e1aa42ef450d8a1a155428752a180da469a94fc4b30a154a7636d85fd0bbd4a6e1769286a53300a40128eaaa52f183c27483faa52b230440e529380ba0222191c62300c2102a190c32106c60c8a948c5f10f0e193a947c04f0116002a943c17f250d23d612e86b2905f05fc12f81bb01ae215447a882ea51b13dc205528b802200340995289801a04d2943c60900aa06f2170c06708110b76170835b05b94636036918ca50b13d42025283887e04ee2f98648826f04ec00b8136a5031cec8f1469581fa047a348c6950b9a1a4293fc90f10c723b4431527d8c0e18e293dc21b04dd49e630081b2a4ef131c2b352758db61c6a939c6db060b17f438d42ff860a0bfc1bb5271876e0c6a937c0fd026949b684c909d0d72426a935c4bd0acd49a644288e0a4cf17e48bf419382fa00b411e8192a4cb046c16d47fb81fa024401047558f4a1e8c3fd47518ea217543aa5263a0d641b435c9068a4c306140eec62503b9497e1d99198a4bb2484441c3571126220a92dc2f324b3246c43bc8ff10ed495e30e87d30e9d49563a7874d06321422929c7d907661aba928c4b50dc9493e08f84daa49b225c48288f0a3d747ac827524b830e088c01052498032177a923c5bf0b8e064a860d0c10ec242a2922c3dd00b20fea479c8e511e5490e1518376a4831d74851523f86be0dc4128523d830a18842ef523b91222062915c415245548e60ff862100be076291bc07b1097212c482881aa467224446c522ba45648cc03d523580f62254919c903103148c62108413187d48be110827aa2671e74899522d8bbe1e9c36f8566a4570f740bf8851112a06f439183faa453110c32452278c2a192a484c3a707852036484880d118a1692912c3a7078923f64868765101f203c47e522386fe1eba910c9031129487e0be81928f5f1e743d7521d84f61ac290dc6150c914866413884ca42f1ac41108376a42b1f5c2628566a4271c5c3e0521188a215ac232520f8f4a16743a487dea3af0e9c8eb520d8e261c042ef520b8f3e1c7c3e45209871219ec3d952078b4e0f1c902c8cb119a223a901c7a30b021c243e25201876a1f823e1c5850f8547fe24f869f21f547f63d187c10f861b6c2fb85dea3f7060c01a85ff059a08140d851f98016201e4038804a3ef198c22e51ed80d647b28fac7a50e661f7c2aa86e4a3e7169c3e791f1a25e230a8f7c14d118e20e647f8838a3db1414311840ca3d741343af9056a3d30eec3f151e7830a0c1c10081daa3cb179c0c951e387721f728f0c4c509aa159a2e0c7310b8218e28efc2ab06ed47762bf8480a3b71c443cb51d985460c728ebc37f078d427e84b90990ebe427a8eac4f70819474e00d8134a3a3240c46c51cf81fa04e23f1c7a50fc547360c180430041472e2598566a39310b48dc51c7844209428e2ccb51966159a8e1d1bf11b54706300804307e146fe482884aa37b13dc2188406a37710cc8dcc619081146de27b8431081546d607f83768137056404d48b791ca22da8d9c61f2363189c13e51af803604f23d6c79d0f5944e600d8132915b44e445651ad8cba1ab28d5cf8107b23dba8d4c7a503ba188431287e2a34f189c20451a58c4a076a8d1c18503b946860808132a33f03f409948a99152245c461519d8232044c010519b8bb21c6a8ccc2210501465e8c485a6a32b189c2065193830a189c0ee482791ea209a8c8c9171151463e3d187c2a31b189c0ed48af922e22ba8c5c83f118921864858860a31344c446248b3919a22ca458c80f116121e645988cd10f1461e1c7916aa30b21b447f88408fbb1e943ee51838de20e143d85181a2ea45fe32e868c91cf239c368517d8c3a1ab28bdc22104f945e630b86488ca70884343819d04a5194632885cb0ca545de2ea85d90d5945d62e585cd0d5945ce4098910922b0274335916a91d718743a748e7922a245c4734811902223aa8a5c387229545c68978906a2df1e7c2cb869f0f9145861c19160850b0c941b58284a2db061c0c48376a2d31e7c2cb83a90d3e45a41e2516b8442095a892c79f224945a642287cea24b1a7c892516788b2159a8b2c7a3073a1a243e251638c661b4a89ec79d227945863ce85750de21ec28afd13f07894576444883f921620fa8add13f078545660cc9157872a09428aac2bb22a72224435c90b10d54546160914691d323a436a514f820e1b9c26d514d80d610228a5c5750cee1eca8a4c2a3228d292e1bf837d1495451e110839506ed45160a8857502c1450e0838148a2831e7437883c30f5e44fe8988888902f205c45784eaa27b15d43d8513b9092224648188508d6b21141e446b38d66174c35a4815902a224289cc8ed123921a6476886890cb245c432513781fa008289ac4b309b544ce36887b311d323a4898c90b121144be48b8914a25b027412b512b86b60c72894c39705b1449e1ca8252a24b0ea42cb87cf078e211648a8917110d204e4098844a247127c1e5c58f0b4d0f261e58345079144860a8856f06fa05822d5c2910d461b4a2d4c5ab0a7616a288fc3a50791) (q (ReplayFast.packedGroup 6 0x1d644158e5700ba017c02d8f631f823b9c0bf86131fba1e443bd87871fea3ffc7fe84e305da1b6439888f711ca215c0df825f1f954b9e983864c905713c47f580051fee10649738ff489e320ac72b8fdd09e23fda415c4c91fd600147fb84191fea134479a93210c2a3fec09f8f6300c6122c77344c99fd600142078ff709923f743c8882aa61f080c04444c99fd600142078ff71fba1324415cff508324c3c72b4655920620aa264cff7099213c61058005081e19447fb44c9800a103c7e58e571fee17cc99086151ff6134479a813f1ec64c8c00885d31a2e345409a84f1001e13241f7845d0ca94c8e68b8d1507e215fc25f865508da1af47fc53219fee0014207813a8cab13cc32a8566a5ff05fc97281bb05c6097409992fd80360372979c13f1ec521ee01980888b87245c43d8356800b170c9798004a5e31e4497852f380c2395c03592fca5c7190c2ef52bd8c324af2002c5c3008a3fdc7f58fdd000a017402f8f631f824b8c30987590f221dec3c38ff51ffe3ff427192bf0db20bb497952e380be3f0402d8ee71f96097c022805d1ec6184c0bf820b07ba4b8c7fa84e307f6226c4608859037e0bb47ff861725e94b8e02f8fc100b63b9c7e5805d1ec603ac755882d25ad4b6e1ec9000905b03d4015882c800b170c7f592db1f82184c72b8fdd25fe3f2c0318ee7008a079c96888511206206403d92e3000a3fd2968c17f03ce4b4297fce571ec6050c7fa92e325b63fac7e0804525fe01ec30983dd103e207444288c1113a21641fd812b25c94c7e36d874ca5b7395c0348f6325e201a496d531d8bde4b0a98dc5d90d614c660a08f62a62f186421d8408a62b06148c653098e624c2442d5313871e0942988c73f0a19170e2e18e571fee3f74223930f84164c3601b8088905b01640bf83dd0116097c9478805120a20b406b53078b9a1ac2981c36b04f54c060728ee6a5f30d7413d52f5888e4c0a962c03d25894bce44d93070e614bb61638342a5c313e496952df86160d02946c619086e4a32967c5d700414b361ee82ed252e4b94959d2b311354b262f7803d085a4b1623f83f088fb11f42378566a57b17cc95e44fb89f6159a32ac5ad0a71170e7fb865525da170c98085c303be17848f3c61b0c95170e97685c28e531ccc2ef45c5809a4afa2e1c5c50b7e479c2e192cf1fea1ca48f385c30c324be2394cfc100964b7a187c30f062a0dda2e1c5c50b7e3fac02685c30c36185430b8fc11ff64b24971807b103a230442c92f30375170e7f591e70e52170c96492f91f81170e02691e725c601ec2e18fc1258a3f2a2e1cfff009a170c971807b103e221444e929725c23d8a954c5b910011ca67f591e7259a3fd43948fc1009a3f2c962807b02864aa47b152c58b8a16fc40e88c110b206ec12e92c4a59b178491451e7a3923fe42f48ffd1fd6479c30d86171f82133c96451e7809a3fe42f48ffd099e3fd494c881f110a227495f8fff0db6479a94cc07b0286051401192991fba3d8c79a8165059e1a528f3c5c30b7e207c40e88851182227442c83fb259a137427192f51f8119567fb91e70ca94c2e216864ca613221447d48d1920a23442e45307918223e2982c18503b54c0e2f9864ea3cf3f748f393019f824bfe0f38fcaa3cf186c8f392fd9ec64b64978c1431fe919567fb91c90ca94bb69768fdca5bf4bc440e88c110b206ec12e86191f964b1613086a51ff54b0e32e868ea57b10b43244729830a3f7410086d78612076a32acff725863f0432a92e7257a4b22352c65d0d6119567f58fdd0caa009c9718f351fea4b249628143233e3d8a32ac61302fe01341ee807b1036207c40e8905110a2304468889d10b20fec97281bb04ba1b5c7ff87290b92195435292de8daf184c0bf81bb04ba0f7436b52fb89ba0b8c09c52c39fee186c9618fdd0f22479c9608ff4a5873fdc30d92c325f317bc97b8fdc8daf185c96685d90dae172435286b11ff54bde100864aa5eb1d4c18c8f62a5873fdc8e492c2a5e709847e552f18c32345c68a807b0286051401192991ec63cd421685f307e2102c25984d708de4bbe2808566a5db1e3480052eb84520dda974c17f0c220bb40de52cf8c3210dc20452c39ff23fdc7f592cf25854b960bf861303794b5630d91e6a5474a8c7fd52cf809a4b8c03d881f110a22741ee92d51f824b3c7ff929725ca3d8a973c78b20014b9630d92e1a3ce3f72967c04d25c601ec40f888525aa3f0444e8779259e0c247ee52cf8c363f2c80092cf25c2182c7fd87d322ed4b861ee83fb09ba1d443e986bd1ff54b5602692e300f64b5497052e3804e4b5a970cfff0c2605fc1ee881b103e207448288851182234444e885907f606f40dd872904ba172432a865725bf3fec96ec6150d614b5696a92db9ec64b6609f92d789a23cd296ac4f91fba4b4e1858136a5a3097c0dd52cf87ba1d4c92b84dd1ff6182c1fd52cd87ba05fc30981bd07f60b8c26e8752a5873fd47ee92c11fea4b0c7e092c906164b1e0a292c6a597097406e52c99fd6184c0bf8ff5009a3ffc95f889b118221640de82e305da05147b192c7a33e3cd2962c30b25814b0e7fa861b1fba479c960c1431ec54afe1ee860f09c20fea95ec77320014aee36c8730a57316e429c52afa55e14e295bc1451e694ad609583faa567230442c52b18f1e4002957c5b92001) (ReplayFast.packedGroup 6 0x345627f8f631a2a013c9804d1589fe23c40ff805f1ec6076c0a08f35085e21ea47cc42f081123c67b184ff1f8201540ed80611f9623c40ed842f09fd23c620492d900091eee03086378c3e1022191c43909ea0c8a0edc63703b61d640028fdd0f763fd43af87611ffe3ff4800830b0db6495a3ddcfcb03b600143dd8fff0eb64cd244ac65d0d151eee7ee863703b61d6400284f906161d4436092a28c6f076c3ac80051fd6181c1ee84ff1ec6225479a80f502823f747fa87bb0c6e133c7fe875b1ffe40049a78fc102fe03940758ee71d5600ac94788091f96230442c92868f773f2c7b188951e6a05047fa8fdd11e21eec7e048959f963fac0028895082e4b6a44acf63112a3f04478cfeb000a07a4966932d1ffd22560ed8fdd0eb213fc0ff934f26663ffa403c31702650f5630392fb23a249f20edc0051fd60f547fa841703b6181c68b8d151f9607a43608ffb1fba201c48188d90c724ab495b90010bc23fe47fe87b507b219743c1868b0ff211ec2369214900f0f547fa81db000a3f2c0f488071ec63fac20b817f0c0e0f7499c4807800a3fac1ea8ff5082e076c0a0885125e63cd21eacfcb09a20f5479a48058bf24b121eac4ff000a3fac40381db03d2133c7fe8fdd267e05fc30383dd01d603947558ee70056022c12f81bb10a64b844828fff100a1b64005810b07a9201e0ed800503d205fc7f5860707ba13fc7b180f501ca03ac7738eab04be00ac0dd928f100e214a428c17f0c0e0f7493e88d91206214444a92b503791cc61db914883b713fc7e0805f03b6103c01b808903fe3f721eac8f10df1076e27f8fc1000a3fac30381db1e6a3f749a7932f1ffe226c46088f925523fd427083d51f9613fc9a78fff03fe017c0c2800520021e0c7fe86d90e621b04171934b1ff50f567e584ff03fe001468b8d1520020f5491c9330a55313fc0ff80051a2e3454800878f07aa4d0c91cc1ff00be061491c862104e609dc9a343d587aa4bb20edc4ff1f82017c0c280051fba07fc9548ff5258e076c3109342a5533f047e587bba0021e3c27f81ff00be06140028d171a2a1b1c3608ff91ff648e4310827304ee076c17d837707aa1eec954532f89fe4d3c7ff80051fd6181c1ee83fb252e1374997533f800a179499a5287800a4a1c171933ea69f017c0ff86d6a65b00143608ffb0c3a4cb242dc88510b54d363e98750a5f705fc1ee8851112a06f497d83faa69718840ed534988b212029a3c1db268b0bec1bb5257800a495c9a1cffb26831b047e5533f82fe06ec12e826125563fea99ec0e509fd170630e85c0a67700dc2229292a673214444a81bd07f64c6617192d789ba04da963c30726314b062ce91e8a57348cc31c51a5830a0c648d252b182d2033a957c185061218940eb46d7830a1b5a94cc78f25714a163119284a4ef0f749584e5789ae49da27fc4ff1f9523ee0bf81bc8b831f4c3a641dd80d2061418c81dc89ff395c00281f309fe108c95784dd25323fac7ee92c725ae4b047e081431ec601ac2828fff0ebe051479a85c111c30b8c8cf45c18c1205fc0de885b110a238447d85c0a583463496052c79fba395c27f92af09ba4a647f580050c56084403681431ec60c1c9635299800a108c0f983dd0c0e01341fd889b112a230448188df10324adc94c8ffca5a7059408f52b78bca1d8493e52af800a395c27f842303e64adc7ee92d325ae050c7b1806b231a3f0430492af10b6221447081451e6a473c1858fff0ebe18e4979c5e509b23ff28c6c18523194abe002860903e64abc979840ca5a74adc002862b10ae084295bc0051cae13fc289862b1fd611347ee92b7042200140f98423167a13847ff84e325a63d8a99bc5770b794ade95b81431ec601a418391cea563138c1fd44ff9fea13fc9588fdca5e7189c30f8fc11ff64a960bf92a4a55f001403680671f8249a477344ff89fe3fd472b92db1e6a4abc27b92f2a55f3fd427f842b255d4b5e02592d7030a3f02999c0050eb63ff480082cf07b20d0a96dc4d11fe94b6630f9330a5af012c0248fc11ec64636183918ca4d31824968481d80ce103227fcff51cae00140f98feb083613fc7ee877d0f123ffc7fe933311be230440e92d689ff3f747f580051cae106c96c81f309fe3d8c2688f35004e4b6c7ff926926664cd62678ffca66717943ad927ca4d30134002841b24d14b6e96d92dea6631b047fd46d78c4a1b5a997d2f11ec54cb600286c70d823fe48008ffb265719743e986aca653197c2b352d9800a18ac10884ff1ec601a496c93258c4e475296cc0050c56085c27f8f630422395c96c8feaa5e30c1c09b52d9809a001420d860707ba0c1c09b84dd07f62254481881925af4b5c0268005083607cc013807aa4d307cc8a6c8df1fef230440e807a90af01b48ca44ffa5b2395a264d269103d00162648005081e3fdc30c914d1fba3fdc99487871ffa1dec7ff86d9264a18443c88ff50eb205fc2648005081e015427282ed0e6223dc4728857037a077c0a08f3509fe395c030887a89ff3f747fb92f1265113ee27f84faa51b01ac94653299fee17cc99444c38986159a8a6d14d1ec54ca6002840f1fee132430c8648a64f01ac282840aa64b3fdc2648619000a103c4158fc0a64715fc26d532180c210228f9c40f081120ae036840889e316448f944c99fee3fac264804509e2))) (q (ReplayFast.packedGroup 6 0x10d499d90bb2106077c102820b03fe403c88890450bce4ccc424889124124d1e79080e725f54d0e26e85b70a714cce0168237243d4b46267911aa58f17fc0d84435a6664b4421a9347258d4b46999806126864b44807934d806a02229a5c39522d54d1e96c9332a6874b44807820521754d0602f8088a67f1854326533d8bea06ba999d32f21b60394998c4851e414b46072932f26623ecc790805d2666121424392d121b54ce60758480a66303ac9985333a106111c99a533181e2062c8418ed104aa08dc99890f72666018401b90832176022410593358d964442999c1212212436c28684e308222dfa998d0831da208dc0c58255024244242178447010e436c286911109c607bc584532f81e243da996d0451ec642ea993c6c125a14c5e87b85f308ed4b1e9639110a603138c20883faa5f71b2c87b52f38c3617d4976d30503b206c439881aea5cb18040d852e186ca095a96dc601035d4b660309316a5ab00d40d552d18c6e445a966c5b522394b1e87b86cb210549de30481eb037521d610d83ab104221d417951a58fa646928b2c2790c42468a266c27922c9130e26684c2a353015c93b4ff38df6177a7f8c3b107b53fb62d2883311893f6e15182d69deb18940ec4ef385563fea777c2290bbd3bb62e9868a9dd71994771c093045922e645c80051de63b8436586c90d863bac7768ef51dde4ae43c68ee29dbf18748d448b9800a121400288b91de63b7c7f88fed1f923fcc7ed500b8caa035a7f9c6c91fde3fcc3c692b89dbf10ec030900b0d963b7a805c0611f9e1afc8058fd2a58b16840bc52bba2ea489a95cc615256f17bc32552ad8be2185c3b7864aa5470ee41bb5211a2ee1d5a907c5f90d15448641f9120a4170174937500b8c3e1032779c08711713bc63bb934c9dd31b6c3b685c09dcb197494e4edf890e103430f900a917322e402f92ad261a07fc7714ed5822a041245cd20b24220014907890b255a3b5476f8ee5230618549518ee325223bc445c92971dd122e6309805509c60fec44c88b90ca21d643bd8ef305da4aea956c005090a483c4858005255a3f6c7f9878d0ca14ab6242820b12163f6a907c005255a483a95ac12b07f54ab691c8005090a3fb2954c25f03754a8e1058ee2a52f1e44328528f806e4a1e2f983f0a4f3185c3bd864ea4d30aa408252579fc23efc0f48fc6a4ab0fc42fe84daa4a30a5c892524181ea00ac04591f89fe3121c2428ff0a4730184203490b80c2242a915c4590135344e6888d130acd0a161db8284a4533d841768fe6a4234844008921580ba04d2909c5ef0c99484602e8005080e4844044820b1dc612147ed521180ba101c0028fed090a483e77586cb1dc111be04a846f23ed482e24e8004a413014412f8609037548069598ffea25744ac1ed51e58f1614e28e8c5b91fb146f62fc83f0a36f190c3bc87850dca177a057c0af004146a68bb874ca34b45dc2e051938c2a46b28c1c48509063bba8b2c62103b13fb67e486cb1fd9452e3c588bca2930b8c09b49178c4e102a485c61908152416308922a8a1f187428749038c4a4952417c051105d23fe0c291a891ef105c95b48ed808e49a2472c04b25a1238e02c92cc91af0f7494b48d58eb64902469c17d23c923363ce920891971e8c90948c18b2a482a45fc497242122f62f9922882c305440b0419782fa065a0c8c17d032106560be819482c705440b1415d82a205720afc15102bd06fe0bf81be837305fc0dc43fb87ba0fea0ddc17f03751f2e3cf87ca8fa31e7c3e847cd8f3e1f323e4c79f0f9122ee3ce914a91271e748c147b18f3a1ec23d9c79d0f651f3e3cf87ce908f224c423485f919a217a452c8cd1195221646688a49077233441d480b910a202a40fc885103d202646088089137230444d4829918220a2047c8ed011d228e47688a2913f23b444f485d91da217207dc8ff01f521b647f886c9067242c419482192162082401c90b1005228648588a08cb7245c32d487d922e21f2439c91710e522e647288f6904b2414412400b9206002a32dc8e30cb5172646b85c8910323542e4487f91a617222a4c8bf0a9121f645c854890bf22f42a44833917615221abc87f06ad20c64408356904321f41ab421f90be087a07dc83301f5200e41880fa811f2084047400b9006002a404c8090015202e405800aa27b176434650018c3e10127ffc05925c9171620c85c49ffb060c93c4ffb8f4e49420c9c5eb03251f0e3d187c29ff31e949004ff580d646f27f5c06b236d04160ab81048dcb1e9c372422d830e08b23edc7a50fb51f7e3d287de8fc31e943f041d9830a07620ebc18503ad05be0aa816e8367060c0d941b1830606c20d6c183035906be0c181ae83ab06140ea46698f5219a23e0c7a30f811efe3d187be8f7b1e8c3de42af83120aba0d5c18303551f163d187c49fbb0e2c89e4fcb80d246927e0c623264d3d8e03492d49e6b0ee49074ee780da464a68bc58522c911de23b83f083b70dac1b2831c800b00147f581db00a6345a755c4b30a0d096e1588694800b13fc21784ff04b60174204861f000a3fea68bd33d1dcd00169a080049a2b1ffc38487fc91e307fc8c641bd8c1205fc95c81bc84b723c47ee425584aa0d7412d48f189fe23c402f8d151fea3aac68b81da9d5713fc68a8ff511e2017c7b180571fd6345e31384390811) (q (ReplayFast.packedGroup 6 0x219c145826e90eb0e0414e887490f303ec80785e72222445c2f085ed22364474415c6150efe192a26fc0e101ed13362cd87de891303dc88b84351d2a103c26490db0836122488844c980ce18da244d1170c2a4e6a07dd117086a3a5407d8489081e18dc86d841b222218542fa864c891312247ad803f0c0206c416590ba891303ec24490db222e187c20684351d2a051488484f726ad122685d911701ee03e4822861301f610d474a804b26620a849aa82cb1f663d6c97f84351d2a009c88b80f701f24114025933106af3fdc42c42a18c02010c0d840fb886a3a5488b80f701f241140259331001a019c03190db1f6603ec888841b21764d540d885e110a21d641a183d9223909a6300843d08ed03ee07b80631f6600342fa9355036103e603284cc81af022c06b40f781ee010407d80f926f103ee07b882b208a10d474a81e303d6403c85d9375222103e607d8ed101ee09a4888938321ee4dec07c4269886a3a5421180f981f203ec76880f7008210d474a8f21008e01ec0a180291f6642ec9c5900e81f320ac82284351d2a3c8440c889101f24444476908281f303ec7688f21086a3a549c190f7090a436c21680f881f703dc41590451e4210d474a80fb222207ac30484d922361794134910908461d849cb84c90c7109a626880f684cb175498d40fb9e42122486d80fb087e121487b40fb81ee134488484351d2a122486d84191056411430983dd0be6445c30a8f2101160094020810702fe011c70b8e1907e2117c32681df272e206c40c882523f2224491080a9014e06ec7ff91a907f60e1c13282690542137c07d8356891303dc21684d1221210d474a80f9a37201ac0a18fb281ef42ec7ad84351d2a4d7c21a8e95027e3c8498b9111086a3a540138047105641140f5932f00f62064448927702fe182428988fb04d203dc86d91170c3e3ecc03591d481ef009c023807b1032488440d83dd07f6122406991f901ea03e407b82f310f213aa997c4351d2a445c210841b21ee436c30f8feb26ad4c5e21a8e95004e20ac8228f21008e445c30a9317201e078c9ad814521b64424309879121064aa442c929500f6105494190f6a62f420c10385f5222e185421a8e95004e20ac8228f21008e079c9ad814521b64424309879111ca193c42c840f1fed20ae21a8e951056444485d8f631f664c5c99753a19096065298bc82b222242ec7b19316a70b00fc9ba53179f6610d474a84d1262d4d8601d80f2a5db07f40d852cd8c02010c976482ba59a445c3109385086a3a544159360a73b01a4183930490574b3488b862110564e160349305060e42ea415c82b259a10d474a8f212106011c7d984d9270a4e74011802925ca403a9cec4351d2a3c840239083105607cc03d881b237e4e74807939f1da203bc97d539d905610d474a8f21008e420c9668fb309b24e1401f92e4a70b446c2f284351d2a07cc15893a1103646fc9ce819527094e7621a939d1d294e8621a8e9500f64e760149385a6aa403a415d1170c4210d44158e94a64f00fc2ff82d503614b3696690db210601b4968d3270d9610a487b52cd886a3a549c29109273a4b342f292d0a59b10d474a841b0c0e3c84023908303e601ec40c922107f6137424290f7087a4a5446f92cd24f94e1621a8e950836181c79080472742206491091a91f6601a41fd84dd21760c1c8e79384a747140420653a183be10d474a807b273b00a49ce539f8bce4cca9ced391201d4e6e20793998be61932415c40f083620ac86d5397804a011c03d518d83f246329cac049004a45329c9d331086a01ec74a53178286442288bd117262e44443609082a72307e485d538f84d649da9c6c42908ed4e2e0b280fd27130b2c08f538789b2442447b911aa70b05147ad53838be610fc23b537f882a4dfa9c0c04325e54dc610090ba88ef00f423b5317a22e4dc486d931709064dfe07490f6a65b0124025932d1f654df62f69332a6f710d474a841f26f313448845371a62e019c8e452f383fa4bca99ac5f326a14a9630692a4a62f420c88b84351d2a3c8498b889126e24114243848b21ee436c03691baa62f42ec9bb84351d2a420c0239331222e2064411807b262e3b4404593351eb64d6c24590daa66b4c5c768840f26ee17cc020937507e2403c22f823701514c5e20784351d2a4cd486d935b1eb600e42689109083e4c5a9bbc4351d2a008c0148027201e3d6c9bac2070bea4dce16581b0a6e31834472536f8be21dfc324536d80d646e29b2c60d004a4d929b5c78722354da622b8668a6cf0a8c18f5335807a4cd29b2c26b26c701ec9a9d23b03754cc69989353222210d474a908303ce07b482290bb201e3d8c01f9361a65e3eca9afc14522114d763c884490ca14d6e21a8e95027e05147d9928d22114d663c8864aa6af04fc7d95355886a3a5409f90bb05963d6a9a9c4351d2a07cc8415351885a0fc29a3c62703b14cc621a8e952662403c0f69082a66b10d474a840f082a4c5a998c4351d2a42ec998904503ce420a998c1df086a3a5484181f3222217d47b181b11f660b2c997c13f1eb510d60758434a59b1d649668538886b10d40ef90bb03fe411484193511f66015410591110c1208148078ed1005a08dc469884911224aa49a34435a65e10d48419331006e4cd4044533180c2016c99890daa66b112c99a53519da2) (ReplayFast.packedGroup 6 0x5640c28020a89f1b1c63f544d82ae05644c88020a89708e463248cb8b020e6446552cd8c4e01b496654498146058aa23c4970ad6028c0b190db286951162b6915f0f65510e3d486630acd51060c3818504f550fe2b7935ea87b16443cf81510ade20caa1dc4b30a2150e60e48210a86f089c14054358ad6119aa19c7030e2a177aa18c591226e47c42d25137875a44da1a4c4d902dd0326064816e848b15742ab850a848309141a48240a85f1644569542d8b061fbc3849426a79f1e749e7542b8cbe1172a14c325063e07041a15427873e1f029f7c58927dd090e1bd828904854ebe1ae835903864ebaa12c3bb26eb1ce4141c59d0fbd09fe141836504fd23362b593751199090e10d8242a847070419053cfa79e1ecaa10c3b7283f0704a0ec1db04f94f9633b829727c9506e2fa81b2a833166c3f5941787761f8215cc6f1071219dc3d7890d121e21b443182b8a82b21143e654078af6501aa09c697036a0ecc13e54118c4a075aa07c56d112550361c9918ea81718cc14a907ea81318cc3b55387820e4e1aa03c7f3231d50162b887b2a4bb1e7c390829d24ba1f32a01c231056d50061838069233d4ffe03481d4a7fb1cec3ef42b9852a063411f835505714fee35087caa7f3070413e53f7853a0ae29fac1ad27e717fc2fd87c4a26f164489b53f18c6641c29f7c39f231d4fb689793aca7d715c4466446788a2119a9f4c7ef27cf1c2c3e053e587521a7c2cb88e6a7c7166c3f153e1839a49c29d5c59527554f7e1d487cca75b165c9d648b3916613aa9eec199054a0b5a9dbc57b073a166c3f383b9231e1f7c3f0867f276d4f5e05e93d6a7b708841dd8280a7b3066416b53d7816200829eac19904194f4e38493c2a7a3155c24053cf90be24428add15b0f614f361e193cba27e1eca9e4c69f11cd4f1e26d93c58aba12029e1c39d0fde15ec3e053c1910a118a179c2f324b349643e653bf88a2118a9dec6330ed14eee31081d6a773019414053b78c3a47f29dad12f0f9d4ece0f1901aa76307349d7c0db04f5240640a8900a75b1a7c3e753ab8e3e1f329d4c251274f17ec0d853a5871615d433587b2a73706649c987b504a54e4e0cc82d8a7232044369538b896614229c3c6e705b54dfe0db82f0a6f711442485379820e0b729bbc0650041385e2e78e16a6eb244445285a2a6e3031412b48e791ce1f3a908c61d242149fe33b88bb24fe08fa456c8ad09190af614e82bca6d71a9c3e7535f821e05829adc7cf115a124204cc2570132199c22e535786d6094a9aac59725f54cc6407891aa65f0ecc14044c18982159a996c72f0f994c2e09582f2a5f70eb489bc7210f99445e8ba933ea213186c0eb50f78ec6203c48641479f66051a86dc8a3108522ce459891ea177188c9904885910a2442841c90d101e1daa822c45d0acd403e48788a308cd3ece41f88369eb70944768c2250d153a5626d8e19808246f270bc5d90d15242e01f81aa9063070413d44df865a0cbc32844558bea06b221ac06b080d0ba62fa82e5806a06ba11ac43b121503ee2f9930a81ef17c4415408fa22e03dc07d84df21ee132486d808f0c264dc4822408fa65e44dc8079109222e03dc87b84c921b63d6c26f80fb2662034421a8e951c2e38647688fb321064b4485d8201208a01ec0be83dd103620648df88912442487c7ff83fb046a08c417482e5025a20c48fc8455011d3b46841911701ee43dc26490db25f62064448932d00c64cbc89b900f22123d6c99884351d2a4b44768809101b94bee89b910925f54cbe85d900f21ee445c26f86150bc217b49b58648a26f445c07b90f70992436c21a937f1d29403e26f900f01f544460319136a1ef103c7ad9331086a3a5487b807b2213137c9bb90baa1ef137c21690db103222449969221087e43dc2219109081e3d6c07d933101ee42ec10090450c263ffc9809110a65b3d6c99880f7222e097413c90452637184c0dd511187f644447d952fb9eb64e4a968d2372665463612e911185c6137497d500fa01e081c85d4f5b89be10d49968e9489bf10d474a84df201e3d6c024804b009a3ecc82290db231a42ea7add11121063d6c86d80f700ce4b4288ec0ff055d3d6e21a8e952636009c7ad932f2222181c21a8e9508364c6c0138f5b26aa0fec46c889122394cbe9979110a6ab444444d88df265f4cc42689386a63710d474a91110836181c9c988191122488488e83faa62f01948b252ff85c64bf612e92fb80c64bf409e51d580c604d288ec4dd09be403c07d911d1f664e449989045229345247ff511d81f64cc409590bb1ffe07e4822511b82563ffa43cc5e70052206c40c91bf1122234c0ca92770702086c24444dfa222137c86d88791da210d474a9331009a106c8418f21805248dc9cf4879a22203dc84180e325f5137e07b84df01c23b42433c27901b9137e88891170c3e03dc03391f3086a3a54014818b01f64cc4841939f042e08444279165252a0c1c03d80491f651226304804b24ee122447d40fb81f6420a244c29d075609bc434883081f7122421a8e95222e03dc07c904500964cc407d900f005201ec40d91bf10ce132426f8ed1273e10b48884867a1b621e488b80f701f241143098489086a3a5407d900f0052012c99880d10d2e385c70c807b103620648df8891243e06547ff81bb07020a741d5821b1042)))) (q (q (ReplayFast.packedGroup 6 0xd7c2a984752506324434894798f161f02a2bc37106ce056430a861b0c3235e413e8d650916515a4cfc70909b5014e4cf8053008600dc6848c3509be51e40ef81f103c635c46b08d330be6110c3c8947f8c36193aa3cc35f06e2095c4cf80531aea31ac26f80431a1208f40208cc5006e30d40118193109a213c413929528f235c4a3f8d6908c21084054800900f551fe6b88d090326213c94a8c35087a51fc7f58d65009a106c03d4feb9fd651aaa3fcd71186a51fc20d8d65289e1ae46bc547f9a1208f461a8157160a04fca1c813319c951e60218d091aea31ac0c98849112201046628037186a51fca3694791aca186c6998fff027e0b8c9458ce4a8ff31ac6ba8d09047a33141af837104ae15942a9836d090235a423084cf1afa0b7c15a8b62a8f34a0ca38c78b1b0d51b6946946b827e339226fc037186a010466281451ad9014e4cf805309bd51a60788dd4a89f10c431b44df8046010c01b80412896347c6268cd903da0faca2781451bda04fc67b84df1c02234c424889102ae4a2c09a8d9b05c613dc1838dbd1ffe352a26fc023027e33dc0aa928d1b7a013403d84151baa4a2c6cd85b709be05e2a27c1ed103646fc90f85ed1c26133c415c1451bd9014e4cf803700a6267ca34882b032e513c020946b0d8e3122a35c5530ac251b426d545f811602a2a27c3eb133d014e4cf882b006e014c0cbc6c91881014e4cf9469105600dca27823b004651c40be8041087a30ac0cb843d0c6e30f41ee805301d230a4045945e80a7014ca35547783be07bc61c935d1891065e2f5818b0476064c0cb81df28a207bc15a8c390c4231249488c54a8bf51e4615544f806e309a648c5f10f0a1922415c82b289e20ac6488c73237620aca2f4c91905651a44cf86c718fe1854a3f9477083231ec45e878b192151de011804d00f6206c8df946118ca17aca3b547f98fe0d7c1b8825703be079c0f68c6918ca31bc98285f5035a0cac3255477a896487c6324ddd8c264d8a415d469133e20ac6ee9477009a51fc3638cad28ca097413c8d4703ce184c0dd8853237e064c0218d1aa8ff01341ee823b0046022c36380430082346c66a817d03da064ca3cc849109a002c4138109014951de8a586c71b71452e30f8429081137766ee882b00e251a44cf802302b203cc3648dd11b6207cc264840f01ba09e469f804b0c124d8a6fdc40f084213246dc4ddd8aca154c240882b0476267c1af837104ae37ec6ee841516fb0fac5be4dfb88c237763638dd0905708eca34899f00460d7c1b882570aca05542a9836d1056062c0be85eb03da4ccc42494771bf612048a583dd009a4b4420a8ddd00820b7c66982b514562d8c05081090015452ea3b861500e2008c8a5840f01e61324a3c514b83da17ac999884f252a2134413823b25a24e5c00480a908c2329c6d8842d099137ee41581ed0bd64ccc427929528d2267c0118159237637ec9689397009a012c65188671a7537eea3b861528f210648a592831bf61e346c9514b8c2a452c3c888bca297452c6d65479a8f222f43c58dc8a8f3154c2b09478a8ef07b42f59333109a209c30a823b004617c4a3b80a90012022c968840f0c924dbc3c387851bf610646c584c9193d51f6a3e8db1083e36d2a3ec41508323732a3bc1ed0bd6008c230804128ee103c21f842d25a201346d8547788c2133ca368cd3028a3732a36c61525064dbc3c38dac905751a40ab815928da20ac8e69476a8f7043c664547780e251dc10654798082136aa3bc61528ee34b43c69282a8ef1b24002482ba8da08ec038946906be0dc412b946128a251dc2f8882b1a5951de30a835f0aa61f1458786c90cea001458384a7273151d60ac8866a8db51d40fe946ca8eb51a40ab8159239a03e40388d0d1ec6337c079935d02863462a39c0e5050151c60218037185d51be183928aa8d3267c1af837104ae518435e9468a8db0804686546b81d230a2a34d44b1a4651a401b8c50a8d351a40f68a62a8d3321c2b28553006e01046288cdb28c612046ec84611509518e0ab8155028a04fc6cf8df119f216dc099832d02f1267e0ab8159239a267aa2dc0e91961512ea34944b1905267ea31899f06be0dc412b815706ce0564010818504fa5194a33944d28d2516c6415469846e08ec68f5467a8ce098c12f8d4ea8cf15942ad85530ac2326413091c4a8cb056406e5463933e0d7c1b8825702ae0d9c0ac8d7518d635e4684823d0042061413e8d33289a09aca2bc0dd1935267e1af837104ae055c0ac899f1aea31aca308d09047a515aa30c15702b24732a2dcc6918ba319412f8239289951660ab815928b5267e4cf815702b2516411c823b28b63192a2fc6c918ed51761b8836724394d8e0ac80dd04ba4d8aa2dc183004151661af837104ae51624cec15702b22674010545982ae0564a2bc94500415156965844728a351440f081ed1861514668281e7185d4b2e96581ef03d23412965cd1b03c2351a4cfc35f06e2095ca2881570ab60d9c0ac8c831a9600840c185d10bae176c68f823703c225fca2a8dbd28ae266c1fa92cb133e214c8df939f266638042f686491c261ab439c877f0fbd515e0c1835f06e2095c2b2855328ae2674240843f08820842a2bc183010e084421f84991ba951562049453885e10b410852cb82b2184c02c92a903764b2c658545182ae) (q (ReplayFast.packedGroup 6 0x473412852998e661ab28d8c35f06e251841284e1f8f163162433c05306e2055c1af81591c3e219c8e68251196d219e70f8867081e46c46208413291e30f28d8c8671c3e103c210841b291e36c270fce1f10ce137c8d8842128f1387e433840f09be014c1b8835f28c20944a3584230836387c63d8c7308ea3864a374e1f83e60d7c1b686c11a4637c411b84751c32336c2678e1f05be518c580c2b5160146c63608c50a2cb0dc41b3815901ba46c4170486782ae05648e68866997f1b046e04867a73e137c029837106be09443608867190e32de2fc8cbe90cf137c360939f196e07cc433862b004a513c8b28607009a3c8403d8d191a5a206491089bf09ba10f494c821714d9513e26f81f30aca156c2a9856128ea513c6918f21008e03a48e25475a8ea34628d3d1a704214e7e26f939f0d9631da9cfc15702b247349cf54798d8237629cfc4df196e07cc433948b22ca525c9cf86c128ea213c94a86cb28f23762a4bc4df0d960012a47c4c901e5522e01281f302b2181c0268f21000a120c2428d23192e4d8c06e82791a0945960f9862b0aca156c2a985611a263c84360804b008e01246e08d3b194633bc07c9165060e085aa3ac1f31e421b0402580471be2350ca3a8caaa8f300949cb807b00960124a458ce128ea3252a37cc5f027e522c631546b98a21b0426f52a781d231028e1c61d2655452e0f7939e996f137c029837102ae0d7c0ac91cd04a21b04628865d0bf21a3c23a8c8b8d963102433c4df00a60dc40ab835f02b2219c61385f9239a094461781ef273e1b048df8c5111b61974645876118aa31643da868c991705640ab91cd185e07bc2f3927d0d9630f48a58c4090cf322c26f81f300a60dc40ab835f02aa05648e6825110ce31942f38029196e236c8df81950562050c0a28c6318be354e0208694996f05640ab91cd18ca179c360927d0d96321c639914b18ed219e2fc81f31aa632dc4334d5382b2055c8e685f90d821b2c6918005197f11d49614cb78bce4e7c8e18fea90cf00940f98237273e3c84360884d109e0024026804b104e4a54054845f0d1e219c32e8dc09917137c0f9805302ae05643ac87610ebe47349538cbf1916368c6938f210d82012c0238e1f1aa632dc1849164a54f07cc6478d291e421b0402580471c46355ca3a8cb8997f13649538cbf1b594a9e26c86db02b2055c8e685f906be0db43da871b05ae32fe0ab8143028a4a9c65f4d7d9afa188430e8d569afb388c3128d4e90cf219c30f86231c4526fe02683fa90cf05644df8d571c46323c4339397197126fe8f689bf2656050c67c49bf828633fa4c3c65d2479137e26f8d6090a3079468444df930e137c6b8805302ae214409982e3060e0c2c6998d81137e51e4a37948f0ebe06f4025946a937f36043af815702b2525c01081831a12179c0f281bd0096014461a80e5193521460ab8159137e214401081851a652146672805509be35c40298987137e525c0ab8159239a008468485e703ca25740a18141186a331421784d91aca35f43b08850a92f103c20e94959ad2524e2fc8c22937f26fc4c35479884651aaa37c1e503d6342401a8c34937f33944df8033028233124dfc9bf19c93fae302875f0c7126fe0a18c34930f137c6b88987137e3faca35c03718693fae0f881eb1a123584699803f198a51bca3549bf89be35c44c394791ada014c1b8835f137e00dc61a8421083635a46b28043008211d41288cc51fd652462e9868ea917055c27b8134937f261c01b84df1ae2261ca4780231ada30d4a4589bf00f5523e2f380431a1126fe40d91bf0046010c4df8d08a91b068c128548b82ae013402580491aca34cc67284f7027a0c1c6b054798bf2014a4c3c9871ad951b60ef81f11ac24dcc684498780a6261c648c5f9087a308e23a83f0937f065426884cf198a0ad46be498780a6137c6b8815902ae00842e885db06be0dc40c182511a1235a4967836d0d1a361c3da8d7d130e103c20986311aca13442058cc505be14ac15a89be930f35a46b88d870d7e060c68481851a660794635802d1846053c4c38c35009601ec07980d110f1261e6b881831a12061469981e502aa11144c2820f124716e41ec817889bf055c0ac84df0042137c96780530bde0dc41af85530306176c12889871ada248c22494570d1a24c664894789247261c6b6835f06e2060c12884df00a617bc6358d690306342401692cf06be05541b684d1198a133c6be82df0bda0ad44988993013e248c9ac8d609247248c0aa8931030a34cc0c18d0902f6077ca368195186a213c0728c9b02120144404498798d6060c684802d030a137c9678053130e077ca46840f28a6111c6b28c35009a522c40c807aa91b060c1af837104a2176c2f785530d1a192438487c10f1a35824c3c513130e30d426f8d61259e154c2b092f5088e1e1c43d84daa917061469980590c26055c91091a9257e0fec6728d8109ba04f41858d60930f31ac0c18d09005a0614699835f06e2094426f92cf00a6055403881e3009625fc49592130146103c4c384a701e610b46ee8d64a59f055c0ac92cea913326c2458d78a90f122c64d548584fa0372a41c5d30d2551c66b284831ad1515e2f784490c91137e02985ef09be110ca2b94710c9146de32e8649236e1932a36c04b28da35943098415090a4d8c64d54818886) (ReplayFast.packedGroup 6 0x34407983e7271230c40348c2d09c6144c2ad856107e614246138c3506e20d7c8b2825d04c63144a4586210d4945961f39389186201a461685130ab615841f9850922ca51342718c27186a0dc41af948b84ae313411d8a86a89b0dc40688367050232dc1b880d106ce0a0432e83e703a2070c00c800d06be154c1b6856104a217ec91e81b108ea1a2ca1986e526561f028b2d165091631428b2cc350c42459462486a50d8e31328b2c3e700d230b427185130ab615841f9850922ca10fc5d053898a2630d41f3800d0aa615840da938903be51440f48c49187217d49c281b1059a136a9c4c0d107ce06d41b3837104f630d412f8613008a4aa442c84850916226c6208c5122ca4afc62b86b30fa631628b2c51307e6309c61a837106be156c2b0841707ea312430a86b325061a9412b8c4d04762d7439c85069a53055c0aa802728c64e2462f4d058a1648e2611c5bb0f812d6e2e88020933f17e401b844118450f9e26f80f107cd266e58c829516b5137e1f384df030a4e7a26fcd2909bd21362b2855b0aa6158463982371a25137e4cf835f06e2518412883e709be014c1b3827b22ca5134a3394852596341401682372916452c42688270bf200dc4cd808707e2117ca2f8ca3006e4b3c47c548b995a097c6a34d059a0a097c64b54858cba4b72a26c4df22ca0d9c1b8827b133e0d7ca30825107ce51342eb8991046e23e4688546b9a0a4b2c9048d1aa89b0f9c9cfc15702b2460e01b8020a2cb0d9c1b8827b133e51841f384df18e631a462e8c6503c2097c0ab8159006e4b3c0108409010e26024cfc99f1a5245941b88d2906be5184128899f07ce137c1b3837104f6055c0ac8037259e00842ed86b128ce264411b9182a3930dc41b3948aa2cb121462e4d2981ca0f9a4cfc3e702ae05644cf8183006a00824cfcd3f18ee0f9c26f837106be0d9c1288005046e0784072827b194e097c57f80812899266e0ab815912fe0082433c0e504f50f9e1b8836702b2267c4cd8d29133e0f9c620916509be31dc43391c906e20d7ca308251273e08046c7539f800a08dc6d8939f0ab615846c78f630dae14446788de109d22c229cfc1ed000a363c9c28f631bbb334c09f8cf09337267c1f38c4109be055c0ac899b03da4734002499ba73e014c32e84df10ce267c8b291c90c2a1ac41f38c411b6201344cd837106ce51ac13d8ddd1a7d51ae029865d09be219c4cf916523921854358827901e54e7e4cf916507ce310426f88672392014c1b8815706be0564207947d273e2df21f3c49907cd266e0ab8159239a518a1f3c15702b2266c1f391cd185d0f9e4cd9165187a0f9c8d3c48318a134a6a4280f287cf0d7c1b8818b04a2137c0298867133e45948e485ef0cba185498e868d07ce0f8c1af85530c921934a35820c96fb17bc5be499b80a6137c433899f22ca47242f7837102ae0d7c0ac899b081e1054a3e91cd04a21b0c6e08b7d8cba18543468931926219224cec825237e02b408781909337137c4cf886722ca47240ab8159133631cc4ce81ed16f926760ab8159133a2df68e68c64933b013402985ef09be0dc41af818b005209443618c870cba4c7434683e718d21214309936318b9266e69491a706be0dc40c5825113362df44ce499b86be0dc40c5825102ae05641f7802107c6266a8d3c4df133e219c8b291c900a615941b8835f0ab6154c2b0946104a2344c01285ef0906348c32e931d0d1a0f9c8d35325840e362a694c02509be267c43391652392055c0ac8237264a206491091cd0aca156c2a985611a26343402691a704023d8c36b8cdf11ae34a28d3c04d28a23414242861326c6325a1f3c61502ae0d7c2a9836d0ac205640c2923d00420f9c8d38648a64b137c4cf886722ca4724992804d0096012469d8cef1ec6362a992c025264a01ea667ccef027e333a992c29509bd336e6918d9f270a336a8e4c15702b231fc8e482372649472663f8c491ba236e40ab815923924c968e68d1aa39312640268415004a05640f6848300f64b44702881b0b7e2094a2f8cad26c6037413c8d46a2cb219c8b291c9189205640ab81850042010466a813f19e64c94a4d54a1827e33caa4fc185040247caa4ec15502f152660fe864aa4771b0c62851f38bde0db42b0865d2572177c3c3877b0dc946c603d923b2549469e37d86e50ee61f028b2d1c907e6267c43384df02ae056463f8c491ba2351c01281e700961b0c70291cd1a3603cc6fd92d10b7e4d8a4cfc86709be46c44cf8c7f1c0a31240129499234e52746a381e700964a9442c929500f6103c8b28cad23e60104967549d82ae05640c28041004147ce8f99396a34f5264433899f1892137c63f91b11c0a0dc40ab835f06ce0564a4e9165050232b4131949f239a094468d8237234e2bfaa4fc1df03ce4d1c6a3549d99aa10c4a4dc1451bd15266433899f1b72219c4cf91b11c0a122c0748caca92f353c69d848b1931523e9029122933f05640ab835f06e24e7c4cf548b84fa51923c2c5ef06be154c32686510ba61e143c587c10d15466e8cd868ca90307b468652f78f0e4bda4cfc0530bde154c2b08475087e386434786910ba652044cf9282a8f348640545475840230e2a37c32b05b551ae3c687870f8124c61af85531261518e014802518c946c602991b1196d48d602692350b89513e30a86aca73f))) (q (ReplayFast.packedGroup 6 0x31bc4168cea9733096c6758cc90282364a5adcb5b04b6365a5adc25b16b635840f48d3696b7017c26f485181be0f9a12dc1df10a2137c02f805d19c233940f481e119e6337c9c291fb04b521464288b59801a00c41f3495b82ae05645ad487982ae05642ed802089bf03c407584de90a321e407881df10a202249cf818512b521462fc812103be156c2b0805b00be01844ad885118ae49e428888b916b2078469f91f319312d666b491f319352146965885092b7111ca2a88519ae22144699487981e2077c1b8855b06ce17ec8fd81b1035e0b2c12783e700b6017c13d825b10f21974359882b0fbe154c2b0844309b521e61f3805b00be256c43c806123e5256e5cc8c9a90f335a469f81e91ba120ae30e86b084b7154c2b08447252e136a096c3e700b601846b48c9b090a3592029c0531baa04b40778c82825b014c6ea812d0882313421e8ded04b6051466c425b84b6347c021815702aa047c1658d9a84b720ac66c804100a637540968441189a00944158cd9087e38040f885e7085236f421e8ded081e055443c8e1311ee236c9ca91bf19ee096c0ca48799056136466c482b80a637540968441189a10f4415412d90f2256c5ac8cb100ce016c031812c96b3386c6a5895b10f200340298dd506e20d7c1b3836d01a244ec67b805d00d631346de841b083238046f6938309a2133c66c8e1325fa347c12c82df056a35d413d825f28962d6297ec4d127060dc41af92fd04ae4b6a97ec37106be0db4103825705b63ff289dc0531baa03c4626813f028633642688dec9c37256c43c806d00be01a4096cdbd189a33dc20c812d1bd9256e43c8045001a014c6ea837106be386c89d8c4d25fa01940368069196236f467b83dd01de35d412b8c83004a4e5c045881b2602071c4ad8ab9024647e2980cb0525b6512a97ec0531baa516c6a5913b189a386c43c804500a637540778d751906097c9cb808b246f402c40c4e1b80a6375470d92fd246e380297ec1f31ae948de43c800d00a637549c181df06e20d7c6ba825703da4cf468f513b80a651a270dc0f11899309689d921e90f3014c6ea80ef07cd014e6cd8d7500a621e46de492382ae05640c2806d004121e63658e011c361e3495e444382aa248a0a7d237243d04b6268813f19b1014e02984851961014e02980e11905014e04e94a319624bf49809475189a014c0f38d7480a7053ca3a8c4d294632c424a809d088638040298025009601ec40c92211122206c0bf85650aa60274240815500ce018c6de8cf71b360f743098fff07f6081c0968a6f140202848fc4443a8ea3134012804b00f620649108891029e528c658815702b2182447d91cd00ce018c6de92b519ed053ea3a8c4d004a528c612814f1a3e110c700842103e24d446a5804b0d7e01ec7908878a6a3528c658809d00ca014a221d4a31962027422193019a9601941f344439a3e4bf4a3a8c4d03c6110a97ed475189a02749a84443a8ea313402585f3004a528c65884950aca154c04e848100f6206444892210886522c1f84443885a110c6de8ded0c263ffc98083fb03760b8c67b84dd25f952960f1807aa8eb528c658809d28e9528e04e94a3189a12146de806100a5528e0688495013a01c4079549b80d20c1c0ea5351892a15942a98481082a10846de8e010be64d44a45c00d00a551de06d83e6a8eb016c029546580ce51926fdc4151bf5516601f9458a89b35a46ec92a51a7d4e2667c81431be14d1e2ba838b0f654b0e6c381e71ab94ace6bc81e71a9d4a9e6b8841b1ac948ee61391f3890e12146e04c3180da4d1a616c889078130ae2ba87b2984f15942ad85530ac2329c8e2848319452e6665681e91931065e0cb8d3303e6351a0cbc1e703d635c2053cc35014e30a45cc80e9032e31325cccc2707ce029c6148067187a0194618861300c630b461a804506e20d9c2f78c2b18a209f413086c31732310462c86170ee6192c324945703be103c62292a5256646a2615cc2707ce029c6158c28a36f4cac8fe51658c2e1dec3254c57803218548f94c2b8c2a30aa62ac5ef00320db42b08615236d30ae32e80db0d61309e0538c29186a312436592a6973330b46188c3d0ab60d9c1b6856118ae0c9428884e908670bb45cc40a7986a0f9c0538c3d00da0d9c068837104f601ac2ad8561184e186462a8c4d01e610cc35e8c5118b21ac435984050b9a1f4c615864898ab029c61e8c270c3230d41f3806d06ce03441b8827b18aa10cc352923b1881315661385ef014e30f430c83e700d6192430c855b0ac2101462c877318571e2c2854c2787ce029c61e8c3500da0d9c068837104f631243638c4d0d823144580c61f0d4906fe8e0847504ad029e06880f3037e029c8b28c4507ba309c04583e7001a0dc41af836d160207e43008c91099e095c26882db03652c061f38069185a309c61a8045185e4b0c016817d01ea002c424914b28ea31220dfc0d101e645946228c27186a0f9c006837106be0db464884d1099e095c6268c2b18aa08ec96d8c2f05be51dc58040a7a2ca31141f983dd184e022c0688c3507ce01141b88367186209ec037817f0c26097c079848b18a21acc9c4813705c606fc42980a72587134461540a7904a00ac8fc8109014a029c117823b046e117c6268c2f0bf64b0a9c4c1550b6e05e42ad836709f21f7c1ec8c38a2cb) (q (ReplayFast.packedGroup 6 0x1140cb807b1032224493b86a307ce01140cb860900f6206444888fb05c648841b380630ab6370467c938911c60fec71184dd1b3e1df43a884430fc12c661f380451ae231fc6a38e05004a46c2426c3e7001a35d44268b191b71213620d884c8cab02a407480530cba0f9c054806300ca352c0cb8c6928ee19546dc8d4719e6238c4158e0a8cab352c0548c6907ce018c02281970caa216494a889b00f600940138c7318c6317c2688607235231ea32ac1971a9602a4634947700a619741f3806300ca20ac32a8d3b19de4a6c6e3465587ce02a40318065008a065c32a802500f620649108c8f0d9634fc67888e31bc1323e67288d71b0131a66fd8dd1083636c232acc7f18c631a4647841b11c5035e95a8ffe8153352c06b8655015236e262ec55b06ce0db42b086e50f6a1f7a054cca31aca065c6398053109a4e5c40c8891241234ec40d8825004a022c2fd83e7003200341b68561197e1974310923d0d621ab40e181b1035e08bc054845f0d1632ec6e4484d884232c46d8465581ae352c1f38045001a065c426841b197201a462e802500f6206c40c88252442331464d86550d8232ca32ac069192a326c34b86cb0ca933161f3806900a617ec00c800d06da158404584850916195467c865d0c4248f435886ad038606c40d7822f0152117c3458cff197750cc3e986e48cab181c02283fb09ba06d402985fb00320d7c2a988d7235235f46628cbb1be237dc32e84750ca933166ec8de11b1e0c247788de499770034648805298bb181c20d819700a631746318cbb103248848d4848518f6324463b4cbb998a31ba65cc60708360f9c022800d00a60dc41b3827b197200946358c5d18d223b4245848510b2321c63b889b0cba32441fd882b18f613846474cb980e20f9c0378607083601140cb807b1032224491083fb09ba366c8a48c9898cb32e430e8c651975366e20d860707ce01140cb807b103248841fd84dd11220d9c1b8827b00e201bc006848b1b3645246994d9b832e106c24280532412525c69f865d0d6235f491a8c911a8521361f38045001a065c0298d7118fe32b40128b1900f62064448884d19e601a46a3861311c921366568c7f07ce035c6a58071024221340374c658cba1f4c357484d80a6003458c848b1c0a188432e80450bf60064426822f035e286e0e186b0909b014c32e808b004a065c1af855300f6206c40c8825244202a446b845f1c1619568db868a81af352c1f38045032e014c1b88367247e518c6ba807b103646fc4268a1b04ba09ec14081c301ae35c468d8c7f046e298a06bc3e7008a065ca31807b1032195491f8d9b192e035c6324d9b87ce01140cb807b103219546cd8c9b01ae31aa6cdc19700a63c843658cb718ed21366dc8d65109a234c6884a1b87ce286c0388211039601140cb80531a9635d46ea8ded1b7a366c7908e018d82321a6f6c6a500a537561f380710422072c0348045032e518c0298d4b1aea01ec40c9221003235c468d8c7f195a33cc968848b11ae17b47028e0b1b2f3b947044d75a47e0f9c00692a71aea106c58ccb19082a37426bacdb9084236c465b8cbe943748fc6a583e7001a01c40cb805301e6365c6cd8a1b163221345314b19883610646488de89437065c6a58d970aca156c03880f3247e05542a98561143637546de8d129437286c57f8b190956129c1c38d749bab0f9c022946300f6206c8df8d9b0d460a2c4698e049b7b325c2458d229b3752246b24d9780e203cc91f8cb700a535d658f94471635352e1f3807100ce03cc1f3800d00a634a621494929a3f183495281bb04d6326a67bcd470d82353a66fc429185d336603380f299ab329c63b8d3f198a022c12f9236998b01ec9cb8d289963103c6174c83a32e1eca62cd12323121eca617c47523812d6e69f825f194d065e029812d83be2d6c0968c2f0bf6096c1f3800d18ae06c4165819700d231640f994a119a931665ad812d032e077c617825b07ce01a462c4c2f985e35c40f88d08985f07cc0f68d1a825b2d6c09681df014e30d4624825b03de30ba62ccb5b03be33946b881f11a1217ec12d83e7001a51b409f8cc498af365c0f98d6096b7077c62c825b025a029c6588c830c2e315c2f7864b0ef22d6a658cc8303be17bc8b24c839906315e09681df18b2096c05383e700d201ac0318cb118ae4acca4b81e71936122c6b24c8383be316412d812d014e320c30d8cb119b2110c9614cd99906186c62c81df0bde096c1f3800d036204b40538cb1059a4e142b0855309b5320e62c81df04b60f9c00685ef036204b40538c83193e315c325832b25860dc41b380650502075a641c1df0bde316412d83e7001a06c409680a703060dc41b3836d0ac20c7c6418cb100ca075c140865d0bbe1bfc3724cb19a6e079c6b04c8383be4ada12dc03b04b5316609681df1732186c6418c39193e3162641c12d1732077c6418d092902186c6968c9f8bde3132641c61b0bde077c0f68d611b0e31363c6864a8daf0dc41b392af27721b5a5ccd4511a6634240f18c3496b733ac0a18d9296b334640c2815702b2010401080690286337a12dc5fb049e06ba096c12d00ba137a096c12d0066096c0ef882d0112016c03080f11b1e327c2428d8a905b01fc26f412d96b6096c0ef8b59173203c4225808900b6017c03080eb025a332464f8d371b16) (ReplayFast.packedGroup 6 0x3d4018844301ad03d602983e70bde02a443c92cf12621a2c23c80f48cab30d46b28d79160235946bc805b290d03d607a83e68b7f055c0ac8981004103d607580d7987a469c62040a980a62d6406b80f5015216fc631947c8b7f014c06b80f5081e01c4634880509a20f9c07980631bba105466740f580e203d41f3806718d203ca07ac0d7081e201402940d780a602a45ac8c6301ae213436b8db10caa014c05480f511ae186c0c285ef0cba11fc2ef85bf0d15235e06b86d701ea014c05488d7264a096a46bc6d701ae34ec025884d01ea014c05481971a2200a403d881911224a946e0865d0c2a0384a2e46d781ea02a4964805281eb065c5ac884d01ae0f9c07a80451b62248c0338cd51b1d03d61f3807101ea33641f380d7109a02a40298c550ca903d61f3804501ae21345ac80a9032e014c2168c73004a01ec40c88910caa185407a806500c634ec6778dc926564ba46e346558d86370206bc0a901ae0094013865528c6317c9c28c6e8cab014c0548b5901ae318c0148655000a03842428b188cab014c5ac815502b2195206bcb590152014c63186d701ae0fcc0708c272476122c6ec46d781ae014c05485ef0cba1b5c34580c50d191b5e054861500a6197406b85ef06e20d9c2df86b10b8f038491e827a8b7f185432e85dd0dad035e1f3805301522d6406b80f500c6019430a865d009a065c03d88192442224435886ad04ba4c6c67088d71aae1f4c6ae40f58c2a19741b88367243a0f9c00c85ef0c2a19742ef836d0ac203d495c85bf0dca1bfc37d92ed247e1a322dfc0190bde185432e92990bbd03d630a865d14360f9a06bc0d7009a065c03d88191122206c1f383dd109a02a42b2855b0aa615846358c5d00d231fc2df85c70c16321c8e28cf925a2022c8fc80f519b531fe026807b103248842b2855b0aa615841fd8c7f238a33e424284e31bb211246f84c7f8906122c6538c950892138c6554c6b809a01ec40c922111220f9c032806318d60fec63f8483254a34fc670844909c6350a63fc04d00f6206491083e700ca31ac1fd80631122353c88d8cf898d7182c3098d4e81af01340cb807b103222441f380a900e2014c62a8c6901e60194031944d09064884448804d1a9e33e430980d698bb0fcca4b94672635315600c85ef0cba18542ef86490d5a156c1b3836d0ac21ccc3ef936f0dc921365ac80a9032e014c62a8d6518ba31a46b4884d18d635e464b83e718fe323a635cc6918aa51c2426c025109a31aa64bcc691ad231546b280e1090a326a647c04d00f6206424292211936018c6474c7f8c2a4cac6c34c6980a62d640548c63887e524a62ec40f082a525262acb5900a6317462a8d6d083e34a46b44c5598ba103c6318067193602a430c805318aa35e42438d6928ae14ac2024c5d98c6019c64d8b59124634cc02580a9032e014c62e8d6d086e31546bc93651a3e31ac42c884d1fed3176631806b18b9318e054805325920f9a62ec14319c92d66006803d07cd2c068e494868f0b03841f346d786be154c35691b718b9110e00683e7007617bc23c84490f0a08343c894570ba602f434743578ac2003430c80530ab608047b1949f0dae142c8ca40a980a602a41ab840f10090d5e0548357088635c2476c1830076008227fc4851959110e0cb805302ae05540ac803d08fe2014067822f049e346c01484431a8e061449180211b720114032806900f632b4679881b103246fc910921f0916235c2f68e051c1635f46cb4443805201c4025807b103620648df8891243e16fc2f688e503763824656825d099e038ca32844c86af02a4038805302aa05642218b5906ae008c014847f019e2c0412784fe86af2d6422180a900a60d5c63188ed007a248a631c0a908862d640298b011bb21b046b44b018bf24e321abc053032e0034022806d00ce34a46b483571a7d23b65808d3f009623b2580c37106ce2c04071827a91db18246314357994e0d5c4764c63832e014c1b8836716024d8c13d4b59815200f40548b5908fe014a5acc44312462d64054819702aa0564067822f18c6234c427929500f6012c02380e11931318e029815902aa033c12786cb1a112d6605480530d962132221c0a900a6110c6318c7f004600a40138c690d9601c40cb805302aa056423f8c97019e093c27f8cc11922136468c8b591a4e51ac91988f698ff1b2c01e819700a605540ac8c7f009a01ec40d91bf08fe033c658822f11a6325a658c197009a01ec40c8891103646fc029865d02aa154c2b08159019e08bc12788d3000a51ac0c286210bf232443458b59241a136a63fc19700a605540ac8db108f2038c0678ca3045e093c0238d1100f6212c4694c63832e014c0aa81591aca0134426807b103646fc631847f007a033a631c19700a608bc12788d31a1121360aa81591099110e054844318fe32fc0cb805302aa0564026807b103646fc360803d18c611fc469822f019d325e23f815502b22c6406780e3049e001263fc053004600a43608c6298d315940aa855b0aa615840ac86551a25318e0aa81590caa348a58cc15502b2195464b4443888602a2426c0231099110e6b28d790916110c64d484d8052342432ac47f049e033a221c0e328e102a61f380a900ca19542218cf71a65110e0cb83e70152019432a80531a96213458c8443004a3804635444387ce))))) (q (q (q (ReplayFast.packedGroup 6 0x160c67252778c96489c30b87dca4cb185c3a7511b8d2e446a930c6310da5051e1c58147228949061618376a47f0a8c39d831ca477017409c40318062094246bc1a511ad48de9dd94110fb948d602f8ef4a4670a0413d8621243b017c98252098c2a1aba8fcd07520e21ae483951f3881e18e28e4c217041e471602f9260985b0eec6164d118b06344266ac2a30e1e1cc43d38cd4a36f0e941e24d75820e35d28d3c22504a5465e15280fd05ad46561b582dea2a30dfc3d851498e921f8a8a0c72127f5382e70587ca99ab0a8c39883b70f52335289dc19904a9360635591e8985b1aac3548d808487090c1bd88611859446e38e87e284b3027412c50c18f6a0b72853c59726d53ff667989209fef062c16e4f9f8312365a790c7b322e621e2778c54b27a13bbe1b182d69dcb1ea411283768e1f0e540d2870f05b10b9e173826c9c4718ac10a4e1f8cee086c11f4d7d819a35f270dc6e70f41384e04e91dc9c170d5413382f09c13055c15291469c0b15d41c58dfb02c1380608b80c89bf745cc7ee4df780d207626f8c111022e00826f6c6e70ec937961cb92649bc30e9c54e4ddd8cba094a6ecc39506d60b0c1284dd58b964c1a6e4c12b0291371e0db90149b830dac1ae83711ab936f61b5835d05b136e615386e49b6b0b6416d8db1807e06ba5c0c6771701367e2b8857514a1366e39c92c09b2f0a940104d8fa72222326c0c395228e45b415385de9afb161c0b74d7984b60b7a6bac6e705bd33e63a38cf89ae312bc2754d6d84fa353c1404d6988ae11641164d6587761e943a387431abb45b477783769aaf0e9455f4d4f80ca4c126a5d15d0791351e0cc82109a870a9c1bb4cd399a60b7a69fc37722da08942ef4d1f872a347a69dc06911fd34ce0d282548dbf1b7c2ef4d2980be0752693c221072a014c8a882509a470d541364d1f84a6346e16083769a331be4479887e9a23046c0b74d098d56177a67cc7430bbd33de112936899e720541e24cf18d524da2677c39b019a45aa672c395023603340b74ce18cea501266dc1a1042d3366110912699ab177c66781cf0639334e1b58258999f1cd439e85de998b21944434cc18332085a65fc22104a50d262c38348997707b49684cb9871649fa278c79f09e132ce1bf94449963106491a4c5d8e223172656c3af26d510de2f2843686af17b41ab4cab8c364bda653c4972869328e2f9935890070e0c9af47a1872a4e4a32dc04b271d014602892a8843f1e8432d415382a6200a0c0c181043d31be1c38c6e987b0eb461e4879871621e264dc059263503ee30c80fa9933187c9d14c9783d2482264ac37f2281323e860875b0ebe429a416c5fb1059322e02192da990f0e4ca034c7f8b12509a174c20905d131f6223928e922f01b448b4c7b80863ff263bc56b18e7128c2d34c6f8ae65122635c573078a4574a244c698b22127c9e44c658ade0e0c29085a5231650fa631d1c1100a094262fc11902dd3176151811b28dd31561c58575107e44c40b093871fb931460e09270987b16549964c358b2a0ea438f9415079130a62cd83b90fbd309e7cf814321c92ff62c885a496fb1c4426d4b5b8b1a15bc2d24b01893e2c025accc7d18f6159a173d12f0f9e1f2c2a382e70b852c661b2835904a52c0628b85a8943716948f887cc90630edc41848e787521a8414888e692630dac1ad819904a523b613e828101224dda46bc39526ae0b6243cc57502c521460329260909b1a243e147298e6e1ca2416c03b049e06ca23dc46d08f6159a17bc5f7130d0bd617b834f05e91b5e02592768cab148c290851d17f913fe0ab815911d9110e30f86ac886f18143ad863886af0ad40ca40f58ec218e206bc7090f8102a623a868a814f018c06e405380a60dc41b380a901ae10dc6148443188213fc07a8c3d0c32029c13d84870d4a3142053c0a70152035c27f80f5187a248c1ab8c3881eb035c0548443188210dc07a44ff81ae02a42218c41186a1b2c624444381ae21e221bc0a90dae035e06b805b10a1035e02980a709be018406b8db51956267c2428dcc81af035c26f805f00fa017403080f10ab61584053850906ce0dc413d8197086e36c432a8cf109c62c7221bc40f00a6104420e8ca31b7231542438dc081af065c26f807f09fd029e06b80a700c2137a0bfc0c50d15035e0548443014e10dc6248c350862322a053c0a902fe029c077817f0152035c6458c3482ff137c07880d7105a065c426817f0d9636c20bfc19701ae03c41b3805f06e2016c13d855b0aca017402985530ac205fc6538c99192a104c24188e318ca47120bfc197105a035c078884d00be017402284ff07ba065c02984131a7e33c4402817f2412134463b88532482334a426cd651ad2104c27fc07d14d9035e06b80a9189203c406b8db9015231246e884ff09bd20b6416884c89ff016c27f484d8152029c61e8879109a310243cc0a901de029a426c48501c230a232acb5b1ad103d62428c2881af02a407a844b0892014c32a80d70cba1854a2e80a908961b5e07080a68cab02a407a844b00a617bc61c861b04024d6207ac0530bde02a407a861b0c9a19241018e1e81eb014c2f780f50c2a31545be864d0c920f9c127879108f303ac10640f58152065c1b8836704fa195407a844300b6519c03e8a64888702a40298805014d03d6054805307ce) (q (ReplayFast.packedGroup 6 0x106c742556b87721f8a68dc3b90e8653f2518c37d06f60dfc51842c5858a346a951c7a505464a8aab4d5692ad607940f88e5caad739540f58fbeaad33f8481481e31ce9559e290851f168155961b5835d05bd558e80a8e6303d6413aab0c06300ca4b02aafc56d0ad62b9aaaec37b06fe26925fac56d0ad62fd2aadc39702aa365e8b68d9706ed556689f83c8a07b098c12f903ca0eb09ac83a515b86fe456a75bceb7047a3f32aabd04d204e0984852555582de00842a68104aaa73dd4734813f1e75554645285a8aa9f14843b4554da09a398c0a28f38a8eb06648cb46fd8dfa51d29a8c4a126a1532e2c094caa9ab01a428441978aa653540cb554b831a0a547ec550b92163ce2615c38b107e44c443c8c2b013a542aaa4c6c70ed1551e2b98802aa8b15d4a3b88baaa870ddc17d827aa8ab515455f55418bde45fa2ffc5ff0e3554fe19881c103b620c2a9ec5fb036554ee362906ea6ff0c449bf55398b3a1f8236fc6df0acd54de0c4801f003204d419247078d0a1c1c3df55358b3a505a9bfc1010dc20aba473c66b11cd348e0db8d2326fd54ce0a88a12a6634cc43b44d7d873635f2a98c1eb2045317e2c1839b018e317aa97c06923411f461d687d0aa5b1cfc09a54eb876253aaa76c393076253b2a95c39301ad54a61359022aa4f0de415d552583160ada705c37f0f65151e8978e0b0a8e4bea916c6232459208610d83811041548e038814aaa430cc4628551fa2623382159c86110420acc11f551d8e7e14ac3ca4b819702302c33c8b8e970319d45c0484d873a2132a8dcd4b1005032e0cd80caaa330e7437d87c0aa2f0e741bb551586620c72a89c2510cba54462fd868aaa1f025c22e54e18e725382a86c18b2a1719ac12a55098c5601c41084dc98a3a3722a83c383021e524ea498802aa0b067434382548197032c12854d1876a1fb4a6846e38dc612ec1575503a8e21efaa80c3a929e153fe08382b6a9fb0aac18e54fb83820edc8bd54458752511225ec4bd0dc953e67448f53027e3e8aa7bc7a7055a0ddaa7ac5d70bb61ab2a63c37929bd1f462ca87d09c170a747055145a28a3f7408394c6a9e70e1467054f1a636200aa77c183030a083aa76c7f129d70cbc1ed40d78b02035aa74c69f0d462ecaa73c3d920a553960cd80cb04a9538e2e586ae90e304ac43854e18a564a7a705c79f0e42382aa6fc3a9078953762899324a9b7221c89793aaa99f1614a6754d9842a513c13f54d78db61d3aa6ac66b2819534e2c087c0a9a30ce41ed54cf8d061c1c3de5149877245227f9c5850f861f0433e86831fe51bce1d8832d07b51bae37586f30b91533630c85dea9971c243de5405838220c413f836b280953263238214a95f52bc41854c78dce4d6a895c3b10fda1cec89554af86d631429c8d3911081496ea5794aa90e30eb4397925b187920ee41d8870a33717dc8cd54b78bf652daa62c1cd04f5530e186827aa9830aa41bb54bf844245aca5ec253007652ee2fa81b0a9731bf47fd54b7806a06c2a5ac10f028d52ce35990bea96317d412a54af908e244c8b0470d8e1a1bf468454ad83160952a55c575100552a630d8d4ea94f45147f482b51fb9528e44491b6922b0e2c2ba883f22622452a50c033023d527e3358252a92f172c38d491590f224543d95495875a4eb2a49c84110da0adaa45c18d1fd152262f8871aa90f0ecc1ed5185a30a0aeaa40cfdd28fb15d4a3bc9111026200aa3ac70d0bbd51c612b825300764b1aa37c1ef03da39d2a36c03b00720b5aa35c3a9275951a61bd823e9a131aa4684536b87324dac3e2546785b600fc16c546582864132a31c3990e2e16043e2545d87fa113205bc227016e48aaa2dc51b17ed4de63739378a8af1214832545582562baaa28c10702dd51362ec85d30ea5512e2fb868c835306a416e54498c4a1d4aa23c06904fd51167fe87cea80b1f4ca025435830e061413e53e1839a4f84031827ea84f16743f14eb1a0a23f1c11e8eb0a82b07c4731540785ae4e240d747d18e5e1f42975c7a925d55016139831ca7fb17bc32593fb8ba61a329f6d3c900d209ea9e8c57f26b5350e3d38d42a7930a0413d93b98c424c128e5c57f23954ece38587e518fd38062c383971c014c2e391930aa74712cc26d852910094e7e0388e22a72b12ec2b3539386f60f1a6f2c7171bc94e4641c8148a6ef1c442c19376a71f0ee49fe538985ae17fc16d538780d604e29bbc11b26b54dae16c85fb1b694d966b4837685cf0ebc43282e6a6c70ea41e34e0b875644bc4398e0b0b854d7e08a82daa6b714ac89a5359a7da20f27fbc1071fed4d5e89f8fdc84df1a8413753518c621b52996c813123d4cae1d78af6a64b04840a4528f8c2a4a3a98dd15d07893ece7d9814c9cb7396c7e793b31cd5396e72d81eb03e23ef2983c59726b54c0602d805f04f54bf63d183951a3e094c2a982cd0f8945061d59140a55339b481181e31fb10b061ca82c12551396e72981e51cb500c61ca81a300614bde31086aea5db07cc0f39028a5a30e2c8a252cf8c36085a965ce9303de396262bc65d1a3d30e662b8c38a5930eb49f652c39cc239b40f48e92a5830a8c18d52b59cda3cfc09f8f809e430e2c2ba8f20a56705047214dfb9bf621e2954c24906ed4a9e8978c3ca53301740995297a44e192c947c6170fc549fe1b5825099cb) (ReplayFast.packedGroup 6 0x3416b149611081e15642af8d052c52018401a83730ac60dbc2af818301d6039404d802109a20412b14d611081e58a4b18843589ee10d2b18c2051b2a58441029621083a03c46c8562f8f461e943fc9622ac5b1d7c6d55629ac425844102962d01e258a46db841d1b6558b6268840f006a0dcc1b0836f0c020fc426782db0366031412b866b1b1a104cb06562b882e3652b14c417082603c46e7562788ee095ab12c0f11bcd588e3608e26ac4308141048d98ac23081410496111b3132960728ca4ac3f363402c8d38ac230394b08561d8dce19ac3d6561183f60814b088d63112234e464b8ca0ac371d7c6ca5611840a58446b156199af61afc6b556178d7e359c30f8d7aac232364102820903be58446cc56158f521e9c0c186010bbd584e3608e10ac23583c3d487a7030618042ef861d2c2236ac7f585e30d965832b08cd951b56133c21b8da4ac1f1b046d0560d9b3a267c6c8560bac161b0465a560b9122325c6a8848b1a791fce1c987f2ac0b08e490f4ead84723ab2b00c5fd2269577e25186751905530e30a862104214fa63048638a4eb1dbc93a533386d6530a97fcbfd240a46da91dc3a90ada577a7e5c6a109e132ee1c48677190530b63d28c2c90ab0e642bd93e8904f017443d405180a2517c41388548ef317cc30b8cbb081e193465d877b0ee61de4855840f1f9639ec20c90951f8258127e5c1df25b2082410190951fd2416481784110c2642844cf9383217a3af40c98849112201440738f0699771dec3b7877321861de465d8e7b18fa4b6484a8fcb1f26017497f81df0412080c7f49059205e17b4b0580fd2c023af49998849112248847ff924505c6137491d5601a5b242549c180df2c024282b05c57f21863d2c991935b06ae12dc09c884905c622447ff52ff80ba111c9864fcb8ee61dec65d8e7b25b242542f9877921561dbc86184470c2e193427181df0412080c7f49059205e17b43099245112e22748df885b2666014475e80df1e0d32ee3bc87730ef642acb02877b0ee632ec84a842d1f8132ee3b9877b009a32ec97f902e99771dec3b7877321863f2c32381fd20b23fa42f6802919763af49c1880521421b2485e52ff8ef61dcc3bc90ab2c1620644489221248a1374309877b0ee641640f380511ffe326c97f8f06ac170134b05889d2c1a42849c18ebd20b2581e0129606ac1b491426e84851e0e018c0a2926f1e95582e309885b2c163c1c4729058a94b00a4a52560b80c6216cb0581e720b1582e0a28fff11c23d2ab04c04b2c0f079c03d560582863e4ab01c1451e9558062428f06a48b184c92255ff84ba326aafec061011157ee41f92d09ffb3ff49ef55f9831a3f1aafbc599271557d62aa85bca05739dc7f181e3205557ce73b905103da3f8aaf8c05f03b157be0628254961f19e458755ed871a568c1ed55eb87261efa3f9c7f30f8144d62bb85272269334e1ca819919a557a603c8426abcf15d42d191891fb94ca62fc868b0f524ca2af2c29d10e1578e14b9392abc316441bf83a919e6169aaefc37f17fa33ce67988ce91fb23f48a853cb86fe0a5c33b93cb272557763f8940cabb71b44aecc8111191575e29085a8aaa30f14aa8888eaa571fc4a9555d587761f72ae9c619080957462d4920529bd4da633e9368ab9f1a0c38987c4ab9b0de41e255cb8fd23cd228ac58d0a2a1692ae4c3af143550fe0d581ad001a172c982523f865648fa383c39d0e0d33c61148cf09b3f15b46cf50a7875e429a62ec39718b90d5e0178356995717c465544bd870650fa156c2ad097932660358c98a86b0dc4029866b06be095a244c1eb09110f5602c83d491db50d4476500b809e402a9e7c37f279d49761d6925ca7370e549cd490580b22412641c56d1905571e1cb8df11f3e0b7a122c303048956e61be95b8ab8b07bc0f09034a9ef055ca7b48d78be2235aae1c73f0a0d4ed62c893b50b4941d6290851717113bfe2908a8a9df340f477c8f1b04c23bfa81ed03d20ea4062ae0c3890f6156fe1d18376ab7b2adc61e8ad2ab77005400680ceab734c6c0b155b78b22163457855b5899e0b6aad9d17327d556c6034926ea25b315443c836b225956be15387050dc9193eab8864eab5b189c2ef55ab8a42147c60355a99f96141a334c22b0cd15626ac4904c8a9f15742a784daab4f0e1c0b053b5a76a230aad2c59127bd568e1b1835905b156862d4959fa40a0f22ac7c1832b1d56762c487c4ab3714d422655999cb60b146b98c3703d634d2acbc3a909e1558eab18d62ab2b0dac1518d6cab2700441528115280d34461cb8d109dab12dc76a5591896e04f2abbc2a72aed31ae1c38c6aaac730ec0f98d989ceb39d4ab1558f830e094aac6d3eb15414d8e1bf9362aaab0e5c6f88f9f2aa9562e33580529d9308e411b8ec8ab1339cc0f990a2ab0f17c42fa82d8a4b30dec54642f9a4b20be2ac2c3a922b5560e1d883b31dcd4bb61cc94330f89286e2c88a1a9ceb4bb473a81e91cb939d69768e74ab030e5c7cf82db05b2060c6f85571830655c2abfc3f10026177aabed46d019d02fe05f80209dab0a9476a54838b96520aabdc137020955e638c82d894ab15b42b7856b14a955de3828ffaaaeb148428b851f17fd132e38282da8983132c260535f8e0a4d7a69fc3951a7d55ce1ac87e2aae30614106556f907e31baab6d0c521c2))) (q (ReplayFast.packedGroup 6 0x356430e80e92c1518a604881df00a234d45208c3304d23514b0a8cb11ab218742ffc6c11aa109a63658d41087a30bc3638d4c812329040488c3700a218040dc40e38f4e1e8c07141b98f521e8c36586c7188602a462740f58c4613d43a6409180a203d420d8091112223645dd81df2c2a06e413486931afd09a65dd80510122216494a889111b203d420d81b91136491426e804b03be581c36385ff11ee323413487fa8bff01442b185590aa2157c2ff86290cb637bc4168b588c531d64b0a83f300a22eec10387a50652066413487510eb618a4365808f196e378a32dce0d0d96196a3fdc82d1c29196e6eb882d18f117fe0288bbb03be49f42f286cb1bea09a47068dde83731e9c3d182cd0bfe1fec26c87830cb637fa07ac091112223640288bbb03be324407a81b88cb7051466e41b98372585207ac4950f4e1e8c07a865b0bc503d63d387a301ea196e16685ff0cb61e0c47240f58c1203d466b8d470852359a07accdf185e37146db840f01e9351e66b84290d8e36fa66bc60106e60d842a8855f08ee136c12b8cd6992301440219615037210f464891b10d8e36fcb1d9612837306e43659616837335ac6d9861f0d82376a048c04b00a22eec0ef8091081e1084211841b037246340cf83370666012c96b8d6b192e4a946a352d78dae09743d28c9123621accb1751b19ace35dcb1d86b91af546368c68e0d1ad5463664b92a51a8e383667a8c7a9a8f376c6d984c9195133d6021837306c258f2472d6232c3e372a2f1c5e30bca38546ef8cdf1b891fee3d387a3059a1e242ff41b99ade4a94b08409180a22eec0ef87a90ac61e9c1ba85590aa21e8c0c18601012206e43fd922d1b0610dc6bf82cd0bfe1e0c6c447fb837258546b386930cb635fa349c7a30f4a179421b88f724fa360c6b787590c3a36246bd87f70d7e16d46b5465b89b2133c66381451add06e6b0a8609009623ec17188d9037235ec30f861d1ace360c94d92d719d106e632d8c9d11be4a54025807b004a03846364091809601440ef92a5012206e4221c6cb1bb509a630087a90f460b340cc8e15191a11fc34941b983720142071c2cd0bfd02460ef8051192e012c952809111be4a54b0380e303731b5c12e87a50d65038e65a80e3191102460ef804b254a5854300804300a22eec1038a410f52158c3d383750ab215443d181830d8e024430e922d1c22370c64884751be61a4c47b8d471c421dc42ff40918d8e012c95296150372187c04841b9ac2a18a466f8e108123585436b825d0f4a1acc31440519776081c52081df030635cc6258d4901220144221918d00865854301861f0c3a36ec70688e319ea09a442c88e5195e1fec0dc426980964a5444d96070b8a32041348dea8373012c3d487a50372383430881bb11f6097435b861f1b7646c498cc89d103e58228d8d319248906e63d487a70f4a187447586b705c609740dc518d888601445dd82071482312c0ef8d49009635cc70392a510b24a54b038c810076226c30681830c0209a49c68deb1b76122c8d48caf19ea1fec8d844439776081c6b98dd308861b0c7034cd7859631ea221cbbb040e374c0288d490f521e94b1f844319ad1d561ec875499af58541038dbb0c2635cc5208c4b0096077c0c1861d1c1a238c67a80430ff658248c688188ff7018c012802719021fec66b563f8f520dcc1b487a504f632bc35b84850c3e36eab1dc7a906e60da43d2861f099209ec35b4051881e2eec1038a41189635246b981df0c0258548e0860308be58ecb1f8dbb083210546f58dd309a211dc6178c8118c2380c11d805101d232bab1fcbbb040e15442af963918f60b34165843509b558ee5dd82071482312c67a963f1b7658e463d82cb2c7558fe1038a41189610646f584d12c7704fc66b40919776081c6a48a4118960dcc1b08337012233d4b1d804318f658e46dd8419082a37ac6e9963d84d2324412b563b866e081c0ef8c7b2c7236ec471963b1c1902465dd8331066e081c5208c4b03be02428d8cd49009635cc8d88e06812331ec048963b8eee383a048cd492c7236ecb0a8043009635cc1b983611c1a18a40488c8104ae00946588deb1922374c20a960710324b5e91092d724890246b1c8dbb2c2a180c021818301de012c3d28dd3082a121465780630122008407e8cd7004e01ec40c889111ea06eab1cd6151ae6187c70396391902093c35e8e02ac73585430f8e071ae60dcc1b0809d04ae337c3618dd2ac6f1e9c3d2874d0e9e13741719200ac6b1c7c7165201a4024912a66c7a90f4e5332630c025004e31828c6c89124423ffc0dd918d07f52eee520961517763634b19c619042958c603584f70856101a711c75b2c36133c6d24bbbac2a290461d81df07e6388c6cc863d0c2e18546b18dab1776216444d85c51b2a34146d7562984c22e9634f8ba49c47290471156219a8234f466f8d4cac3f1ea43d28442ac2336dc6f9861f2c2958366f5841b188d34163d187a50b721fda520c2052c22103cb108a41217658ac01a836106de0c8c30084cf09a20b6c0d98d8d081e0dcc1b084132c1a36443359626977734e46d0961f25492906b1496212c22103c10281fb1a0a58ac2ac855f0a2200d41b0836f0c020fc426784d105b606cc6be8dab06c20dbc16d8369063634e46768d8d199a0bb42748bbb021e2902b15d62b1b19) (q (ReplayFast.packedGroup 6 0xe549ec4cd7ab6631ba668c38f29a1330e14891d6996b15d49e09346995f20443664ca5851e458a64ec10725a1312e1c58ce09777163c2d24b53a2e64d1a5a6c6e7020e381259fc09d1e4129063c3871a91eb41dc2748f7490b303c407587f39d8a001411b906686030c049a246618cba198414046298b9652422ffc05f10f51106023842100f5053e0268029029d0ff61c486770ada1eca134c237005a11840c9921928bd096e0f7904a81db1974a71868a815302a45a98635180902a63198631167d016e2bd87f280a3010c01389232599009e01380a91b22016c02882a10c0215442af8c4a81c7231489140a981c6014415080a9059a4c9c666825b00a2322c4cf80ec84b7051461d40e380a202a402d82a1059a3652054c05100b602a43008b590aa2157c26d40a980b6585402882a1056202a45208441087e10a461d8d991b2a36946c687610bca01340dc8dab0c3a09a202dc05105420d841b785ff0eaa009c42c8de6804f0144021802701c6096c222808900b6337c314425bac2a0ff430e862304b636342418da087fb096c071862b2c2a014415080a90ab2157c8ed88f5177632245a68b4107fa141a644d61b2c5a37e25ddc0e304b6009cb0a8bbb0bc6189c0728cb51b1931861c5915f268d2eee12d80e32c2a18842f1c5e31ac523d612d80e32c2a2eec64488f51776096c07186010306327247ac4dd18c223d264ec8e51af6196c2f14c898c3e18842f186929777038c12d8c892c5a0144150862b23b6009c6a680a9168210bc1f18c9d177532266ca825b804e180402885510abe096a630c027187f10bc91c4bbb9b7e138404748f5804e120c2438ca491cb370c71284e11be51a4e6b38d8309c235ba2f1c1e91a7106e636c92bf249a1be2071c02700a218042a8855f01c611140dc825ba3f635620dcc02701c6111c6cc40e3804e038c02880430372363424a808900b6017c47241b9804e038c02882a10c02010c5ac808900b6337c0dc8dbb195e122c70341b997761942071c42f0bc5009e30080510372096c5ac869311ea038cb0a8603015236ec66886150c36009c6b38dc31a8e34f247ac1b911ea1b2c6b348f5ac2a187c31446938372585461f86930c3e23d212dcc3b0372585412d86271b1924160ad817884b706e46a680511b3a096c6c696150c0602a430f8c611ac636846a38d388373585430087a90f4e06e430d923d1209312e1668d58920b18a42418e0691eb18a462547558b721d520dcd6150c0223d461b81b90d86312c30a8c5291eb3534b0a80a900a2335c36586c311ea381c7088d511bae185c12d8c891c4a00946588905093e330c6f948f5ac2a180c05480510f4a23d266bc04d1a9a585402882a101521e946bb8d3504b631b40128cd71ae618a46aa807b10322244aff86b299af18542418d7a91eb18547018d4904b6318447a8d449913120c6444c618c0201440128cd718c137166e28c8a996b12142418cb49baf35ec0f38d509b8b03148e04db7a65a429a6d9cb59264535665ac84da9a9b01446a68c8b0cd60dcc1b0825701c2337a6aac07106e60dd41b4956303e656626a6c6c90d7635ea6a3c2611a8b079c02593532c113506950963a99f71ea430a8cf58f4a1ab266fc7a906e60da43d286ad0d66188413d4cd796b231c2661ccb7168214cc59f4cb78a6a14c45a94ca98d8e375a64ec7a90f465442648c7a30f4a1fda3aac78f0ea932363d387a50c4a0c243a74c478f461e941ec85bb0ff9310e70e86c71b1130be3608d8896b300fc9b947fb9c1e1d6c71540ed86e60d8407640a9881e02a48e041bf8f521e8c34540a9985e2d64028803f0bea06bc3fd80a9081e0dcc1b084d1037e30ce6198c3f1b66107c6db4c2f96b2103c0288c2f0ca130ce6198c430822311a619c4150832373a617cb5900a20a845ddc3610aa20dbc2af871109b61e4416d4b5996b21fec0548c4b1b76106420a960d10b2374a5acc0a90ff623bc2078a4180a20dcc1b08c8b238206fe06281be91df48c4621841b1b6503b607682568ff703c43fd80a906d20dcc02d805f04f61e9435988e51b66359c3618dc291cb0da41b9827b0f4a1acc4728c9d091635ea472c7a50d66239465486c3196923963d286b3091612146ed485980a233d464547fb881e2162054c40f015223942f1c0510ff502a605480e38d260144b1c8c8a8153108421185e301c602a40f981eb0306180432d8d3481c701443ac8c8b11de1d6c71180e31bbe33d46fa48ef8ab2060c2a887a90ac60dd4300922d00a2322c6fc8cf51bc502a61f980510f52158c1ba85590aa2060c30082a12c2a196c91682b10c3e29040548ddb1be638942678e210db21be4477889125363fd467d40a98c021ae436080a89483588435c8d508bc70fcc02882a10bc60b342678d9491cb585430f8c53081e1a4c62586bf18860144645860106e60d8466f962690b301449a647fb80c24d32349c1830bea533232dc7a90f4e56b22ffc4d12b69014602881fd0bfe07e46cc40a98f521e8c6bb80a91ad518a636586bf1af517fe02887a90f4e180491e81f904d3583c6b140f58f4e1e94312874c81231e9c3d2877d01e901460488d3500a258541348d3d0c3e17fa134c0911a6a014413486cb1a8109a604881df00a234d45208c3304d235141f996150c52009c66184d91aaa23dc46c92210b8a) (ReplayFast.packedGroup 6 0x1e9c3d2874d2c6a278202bc697036a0dcc1b487a51b1209f4b14402f800e383c0488dcb1b5e037c0178e270c16015c44e885b037a357c02c92a51b1106f62ac855f1ec61444284877d1919015e92283fb1abe015c7b18d02805f001c70780911b9636bc3d487a70c2a00bc4c29644805f009c0178d2e81bf001c70780911b9636bc0138d2f167a00be100820b1abe316c6c4924500524c62003c0df0122372c0178dff082e181c6d780271a5e1e9c2ac87a50abe06f46af8621060a240c184934f0ee21d5c62d8e2b09ba07c44df800711ed0c163d480911b9600bc6ff81bd1abe18840c284170c5615642af8e2d0a0e13843af8bff0dfa1e4a0dec417004e34bc2f381e500b206f47168feb000e4afa0dec059004e34bc0f284170c0e179c30e96370eb24fa40de88d905c64884b21402f8122372c1ea8c5b005e104c6f3899f188500be6d7802f0efa32346af83050122372cb1b861d01bd0f566d7802f0efa32346af83050122372c30380271a5e00a420d96370b96187471386bf1bce0f549a189be87ab009c69787a90f46225c8df88d3045e1ae43468e1c805f02446e5802f18b6106c0138d2f1c5a0c142f3862b07aa49f426787fa87ab106c0138d2f009a00a48a6402f9c5a0c146d7865b005e07fc183928b252500be0488dcb1abe36bc1828d8911c201740138d2f0bce18ac2678e2b0ff610dc1ea88db01fa46fc0178cdc91c302446e584131bce267c3638e1c8cb738b40488dcb004e34bc1b983610ab20da41b7855f1a061444274865b1abe0c9447182ed0826379c4cf8d8904a6387411c8b6e8cb736bc0ff805f26190c160138d2f03de3622048c0271a5e02441828e0f03ca592a182c0910bfe077c6d78619252215442af8ca309b502466d780911bfe0c147078619251a13446518d0319ba082c09f8c5a860b196c6a08e27060a1ea43d186b9241e3872182c4752c9900be0138d2f005e1e9c3d1819506ae0ac471587890609196e6f386cb1b11037e6178e268123196c30c8e0f0122108c20e962518b50246048865b0c4e1864478806b004e34bc70785e71abe38b47f588e111b6236462d91bf1122037a478ce2d1c1e1d7c6af85130ab20da41b7855f1a06142c19284e505da2f9c0a096490f25196e28980911c5a009c69785590abe492470785e72c9e3fac46c88910cb6340c285929b122e357a32dc0911c5a492470780271a5e179cb278feb11b2224446d91bf00d6037c62d802911a623846af81850cb617e4b0248e1804e34bc7168e0f0bce3fac46c88910c0a012c0a288fb11c2337206fcdaf004e34bc4788d5f1b12325c8a58cbd01be324ab27d2491c1e108c20e8c5b1bce018431b899f1c4e593635c8e1ca4931ea43d385f324921022048c62301224c8462d40919f82340c6d78091028637fab25d2a11abd592626c8cdca4cb1e9c3d29264ac8f06143d487a7082e383c30d96458be6177ab21c61d0f4e1e94475875709ba0fec20b87791c1d17fe6c481df004e34bc0f681e118b617fc6af5561876e088415187311c120564a1a946d00425584a625427876a509a972c36b06ba0b5a120c04319164d2c97240bf831a090205dc0b3017d02be05d80aeac8317ec4c3528980224a22b1fcd1b1a1157461bc95d0ac7b0df48db52058ade2ff490294dea24344844625639893e16a2b17c3a9093e1a7c2785621a40a5882b16c56d06fe33ce67985a4ac4f0ebc35393b4ac47166c3ed5621893e169aa6fc37d29bd587e2b7961485f30a7417c560987625822b0dc32723b132b62c88cacac2f148470a5615875e3f2aa48c3b5292154a678095292111584e1d9917aa10f40841359086ac2303041284def9bde44dab07c10702c158363f48ff8ac171b9c3b55609864e4d9aaedc3d9209d495e1ec8216a053495caed81ef03c240a2b03c3b50fb941ae11e823720d5581670e82391b1157fe40687b2aa030dcca804fbf9f7e3f1c0f38e54abb740540f2904e9fe30e347f84eaf84723abaadacfd92b6740340f48fc48f9316443e455ad875a13c270ace1509795666060816eaadf1fa44265511abb616a2a80c02704a5538e08394db813a057a9f3c39927cd53461c3823b02c552461c987e907b550161bf8ce0a7b30de48db53c1873e035a9c6c7ed076a48fe1c6923ea6e70ed439d832f063e0d6c9a9c7ed29d548b61cd922ca69b0efc0bc53459146232296bd2d7265b14842d252d786fe33ca966d56f1189096e12d9098a49b462c25e523f866a0f6a917c29d2a0d3bbe77783daa01f1264228900ea45b03048b55219829a20e444583c488cf126423351f18186344265cc21b051632e28d8c587018605ba8cac0c122b141861d49060a31b16240779173873e05ba8afc3bb22f53fc61938ff0a2bb03046884eb3871a3aca83bc39905b541861bc94db29bd40ee39081b720593fd649887a09d9f45740b04eb385460c9c16d4e2586fe46da711c2a3064e0ec418d4e21892e233270ad18b0b5138364628bba9c0f07fc9824df98752286a6fac3b9247d37be8f885a29bc7166c99b4ddf841206c26edc3832a01375e2bd859b0fce16f26e1c5990a0d36fe0f781e1207523d647a905c9b7716642844da1a0c23f2411e8eb29ab30ecc91745eb8bd658126aac3b92809354611b8ece9a9b16742b34d47872a06648ca915896a72d4c9684d3d8546)))) (q (q (ReplayFast.packedGroup 6 0x9c4728d0e837b3bd418f81d4800306f4950802f07aa015c2f3802f037a209c3aa87a70f52061417c85fd0bbe180c31c88dd116e236491088db237e1e8c2af85590c4a141c37389030f4a36ac6c692bf09c2000459e8c031802149446981c50ada57045d08907225e429a17cc0570bce00bc0de882712061d540c281b50c56009c3d487a706c215643d2836f0abe0b6449085f90bbe180c31286390a0e1e5c46c8bff1682301c5e292210b2a07246c691a917c613841d682f8924300bc6ce802706de0d8401782d900ae179c0de882712061d544908d8d0dae181c93e804111b623648df9221032646a46388ced01fa4b4a490c02706de0d8401782d90eaa2484a808b6092431d543d18677178d240e0178d9491cb07bc6b148278f4e15643d2855f0eb2240c6444755805e015c0de92a12c5506f602b802f037a1d546ca842318751d5602b862b005e009c0de82130d27178c536464f9222204c25e4489924210de40a91b687ab009c68741bd80ae18ac017802706e60da42f1820f0bfe06f45828d630516219c4cd41bd806e06f4013862b041e15642af83d5086e57f4284443786de00dc2ff836906361ea43d387a30f4a1d5c2e5861d07e21a3421b84891ac510de2b1855126710f562af85590a1648e4b1541bd804e18ac10781bc81bf1db493940578d26001c06f8827000e00bc32785f30f4e1ea43aa80570bae193202bc7a70f521d5499f87730f4653342ef85ff086e358c2ff837306d2186c13e855f0ab2141c3d387a90eaa1e941ea805718664e0c219899f16222bfc58486a111c9267e01381ed1a1d015e30d837306d209f43d387a90eaa266c6c686a300ad1d56ab887548c9f00bc2f980270f521e9c32785df0c360834328464f8bae193a4c2c77f29111b5e0138d0f1b4a0ad466644378bde1a32219c027086e342c636823d1aed037e349837306d210cc06f861b040637dc0728cdf0501037e00389850b7610cc01788270dae0dbc1b4831d0ee6037c097805d06e60d8401380eb04a21ea42b185510f4603944cf85d10d1a120463e499f86e6158c04d9182930b001c219802f104e1b5c1b78369063a1dcc64846d78ab2157c36b936d0a0e04da475c01f026510ce0038433104f1e2c6824433805e001c2ac836906de157c21987730dae037c18d92a10a1110ce017836906de0c7c219879b8c36080c90e443381ca15642af850b005e10ca3aac63d25c510ce1b4836f063633b41b9836904f636ac6508d951ac634e4272825f08651b5e3b992648d2700bc6cc465b83da00a465845c180965292244c6c10d8e267c7084357804e07bc0f48d06805f00bc6238006805f00bc32d8d73130a196c01780072c3235cc6b58357083a1b5a1abcd73004e342c69a81e51ad61e9c1ab963b1ace122490084dd0b821d5434944899ae635ac1ab84890f4e1e9417188eb1b061d7c36bc7551add12261ab8d73004e342c2f38d3503ca18243d28b41180e18e410888d91122488424487bb1acd12263d3805907f63ffc26e872f0b82360a1abcd73004e342c2f38d3503ca182434b87590f061ddc31c8d7f1b06236c46c91bf11220d5c94d8cc719d203f4244882700ba0cc4099448991be4a5446c889111b646fc6b980271a16179c69a81e518421e6c3d18c37042200a436b8b430882234c0ca821b071212224c2c9850c421ea467a49858cb600bcb0c8d7291ef35cc6b584131acd23c66408c79082631d2471d19f06521a52470c1ff26811fee0f781e11a911df649f8949050e251232dc02f0cb61df46e986c91c051df632d86cb195110de013877d086e34823bec239046e321232dc5ff0f521e8c2fc868c8c1709840128d448bff009c1b9836104a22014a80447781d6094221bc23b18cd0f5662986bd189d00be017800680af009c1b9836104a6157c2ac85071af6314c6f988e500ae10645bf43058d461a7c5d740918d462e9202bc0271a4a08e4708402f8f461e943c683d90ff1001e01781df000e383c6d780271a5e0244651861b00ad02460488dcb000e383c01781df1b5e17cc93c8e2d0bfe33740138d2f0f521e9c2ac855f1bfe141c270830513ba177c30d8d5f03c6316c01b92930282340a182cdff005e02446e580271a5e591c02bcd5f03c23622017c0071c1e02446e58daf0ab2157c01780570ef61e4418285071bfe0f5420c8c5b041606f601b92928323082c3284057800e383c0488dcb1b5e15642af80570c2e323493280df1abe0c2c30985090322328a02bc02f000e383c0488dcb1b5e15642af8e2d0c1e015c0de85070a22357c0c8933b18b610549ae8de6832302446e58059005e001c7078daf004e34bc3d2820b18b6362401484150be613446f3847719ba324c11b8191109222440dd92a504ba1acc7134191804e34bc3d387a306ae064471582b114810f566818e2d06d20dbc20c964718b6357c192820b05da2cc202bc057005e001c7078651000e383c0488dcb1b5e009c697837306c20dbc1058c5b1b12106420a85f31bfe379c26784d108ee38ac66e82df1926094415a823716c9037e3d387a50c2e1d3202bc0911b960fd4017c0071c1e02446e58daf0f4a00bc26e830500ae357c10080f5168a58d45a040579b5e02446e580071c1e00bc18287a90f4e1e9402b8e270c2a17cc2ef80df13c90c163bd87911c5a13846ff40df89ba) (q (ReplayFast.packedGroup 6 0x84c0b989270def043c4a6421382e6249c0bb8213129a255c1c18977133e4b444bd883f0fd6180c44491b712a119662bb85db0bae17442ee85990b7a0bce25484ab2afd084e299821284cf0a6489242138fde15ec009801f042616f42aa8709285a493a109c7090fde15ec2ed85d10f7a4f0c254868e83032f144a68927021e007c0098bc5023e3d2c14e801f00262f1408f89b90eb206140c3818903061e041bb83a305e6084c0a8810f0706332c7998f3712722f9c4fc899f29be14ec4438889225e170c41f886b0f9a1f3c0ae95270e4e099c32c8233011a17b437b88f303012f9e1e8895692730e8c49c89f907a2276a4fcc38329e124e62b7857513f21fbc4ff421385e6084c49e42f3876a2f8a109d5e5126e0e8c14e85d70ba2004c259852b17ce4d6c89a93230a9624e41f8859105e610b402b821285e7141c284871d02420bca5f3c52b0bae1db43bf821300ae006400f81330a19084e0c281832ad2084c49547818abe1e942ac8ccd0dae0004087876d0f0224f46ca95e5028a24dc61d842f0a0d2f8e3f5817896271674a7049b98026007c0aa8bc5023e26e44a6801f00322c4c0998185030634dc6868ceb19920bb415a8da91b461db46d649b9803e2c4c0098155178a047c499947b13712c4e1b381850032007c0c48b12978b06240c1871105b12ebe0aa87a3073e45b25d2c9a31743264c37889a4968b264c087892c93d71dcc32549e993d227ac4e78c3513dd2c4e18d952d063924c667c91e290e312649bd47f58e9216747fd8d0923d113fe0e091d88373055c0ac80210f0a510201ccb4507660e341ed82211c1200e40dc836d286a51b416b82db11da066427f80f7260230e40bb80c501c203bc13d806905ab171c16a8499168d0b5624b8a6e837306e424f8221168a0b541d9838d22da382401c80eb01c203bc9eb827b00d2171e7c28f43027e39c2161c281130e09ea0dcc2d500720ecc1c683db03720b0c12790c08587518c0dcc2d507662d148a3829b0e620e348b68e0904420f6c2e391271262069401d88ed185a2c4c16187f50ee61e2c0b880c501c24f5c13d81b900d214344388c1f181a297c5bfc67508a22dbe24c8cb490e32bac4388abe962708842e39127034a0b545a283b31c1200ec4768c2d071a45b41ed8b1302ee1fdc07580ef27ae06e4acd4b138442171c89382d5168a0ecc8a389311b89171e16a80c500720b5412782dd0bee0ecc34580e10cc10b565a287310766451c110838d22b209440d182d51f3e03649e442d5871a08841d98d4305aa036c58942d5a4be0194b0942c3a3ce489cb09403984422d141c683b300723764a1a83768073031401c41b980ce01b413d40398766088401c9127071a2d14161837709fe4c04022819905aa563cab081a507b60ac407080ef04f64c5402984d12382113420791e70eb21dcc6c58d931b4636a42f481b8807300e45a283b31c120884476838d0cd619740298d430bf2171a5adcb5b2bb650547e34b5ba8de3f840f98e54968b0e341b7802705b20ecc1ed87a30f4a05dc38887f696831cfca9f4b3d8c3e12ac2044b3784524da239bc7370d56575259ac28912112cc628b85a4965f18e43ef4b2d8e8a1d042ef4b258a2e2d6a590c3a9108b4eac42294de962f0dfc9e640c9873e162408c80c8962708845894b1584424664589c27b22d659041284b098cd6480a57fc37d1d9e537a4f2c83f226245124f0c1072bf527769a28462937f16743ed499f8752266e1bc857529e1248641f913125a2453c3d849038b3615ec3ef86390fc123f637888fc91f30c1c69448f78052078c0258c2511f523c6124824d06ed23be2bb85bd0aaa23966a984da91a7185c32686490ef60832413c59b0d651d5638b93a328c51c1e33b88bb121e2444431881328d23fdc9684693873a5464383918f0cfe177a31cc61d231e19748fe46038e7630a22ffc067080d178e32e861f0bbd15462cc8eaa890f197c04a845c88870e3477743698812174c22e42f9a376003499a42eb85d63c6c24290d285d7120c2438f0a80af018447c402f86564762003c0351bbd00060008443005e015c00380e5187610846c8400781d20006301802f00ae0be42f180010a2618ac003802706e60d841b487a30f4a0dbc3ba8781063a0b64107827b05d634e46508d630b72097c5918b21163e2c4c58a8b170ada0e1497f42eb86e60da413d80270c56083c1b7831d0bc61fd42a88d390f461e946d58ca11ac60bac12f8b2316422c7c2b686c127691546013836f06c20b643d187a5164a2cd459b8b331ac60e1436383d488870be402b862b005e009c107802f00ae0be434943d58ada1644aff42f980ae18ac017802705f2085cab183d514d90be602b82f901e25864360844285f30be43aa43d5805e015c000863901e24a8431580270ac60d842ac855106de157c47b84cf0bfe0b6407584d111e21b5c53e823707a91d563d487a525ed18e617c8007005e015c00092a10c56009cab1821711de48c42da8603004e0dbc1b0878105b218e426886d68c731e8c3d28b13165a2cbc59483af0ada3f2a301c0071a0a00021eacd130826001217cc2f907aa03e466f43d585f200bc02b92a10c560dcc1b4828101ca558c07488ef14d90be601780570c56009c1b98369042e51cc3d387a9030a07142ef87a522e900060008057005e) (ReplayFast.packedGroup 6 0x258c25485770bae006400f89df026a259c28e8b2112f6166c2de853112ba102c14b906f1f02419420984e90ed1277e2cc85270b7919662d985bb0b72196444489c7852e0f2232cc83f226231bc4b1865912ee4d1c96888790cd6041c04e93c68cb30dec3f3925112f50bfe2938658848b0bfc12249c387721ffa4d9c397134126b696889a9820e44d24d1c23112ad26860c4818302360b7a4c9c26b04c6405a4c8c8a51775260e118895704d20cc44a8882184d20cdc4c08331042625b41188179003e00640998185074a46dc4438889225e44c44a68945053a260c4a489910256259c4108b1312f52086144829d074a1e7cad2882105da34c24c1c983275a25ea4c8c2890436339c67185c293070eec5d783fd12ed26061bc837b132524ce2c887ce9203039410848eb897a24ba3bec76512020f223b7cf311d3a08f479e416982d20dda134c2690e0f55c4a7785d70ba226821a4c58922e509a6ab88231030a061c134828701ca09ec13f83bb29e909a6a77864704d21dfc3b995710032007c07880e5069204cca7782690ee6191c3bf957101e206140c48183063a568c109904b093a127c4ef4349846206140098187003206240c1801d06421fec4e0899513860d24ac082d92b4624cc1cc827b139626ac10d87068693084c4e384a5209509a6a77957103be08c42ed85d1030a061c0c180eb01e203941a49059050e09ecad1821302f231fc34690a1217a3fa478382691d790d263b783490e2208c42dfc21302f10d2607280eb0462176c2e88185030e006400f818903060d241ac839f04f60c74346828702661fec758899486931c244a285db0ba2060c346834913da307a225c3892bbd0e4614b9084850f0a1c4c8829713590a1e1458291133108c61c883b104620a1c1ac8335089605c40c0428787220ed44bd85dd07220ed41d885d70e9e112c11883b3050e0ccc3be893f0b7e1c844b945bf830a40840db8948850f17741c883b50762175c3a7844b030a0a1c2df87fba0ae3dbc17690148b7f0064475428783060e441ac823103120b5c16c85dd076a0ec42eb874f08960ecc0c285bf0e4e0a1c4d1903b12fd1c9e0c2818313662604390902d03c23f9a143c2870e2e041c37387fb131916fe11885d12ae216fc2eb89a0889708c41c883b106b206240c189950896260c19982d905ae1c5c08386e71396046c393444b87620ecc4d58359030a06240c1828708960cd416c90290efe4162225c3b1076626ac14383590312060c4d4844b079a0b624d4c1831fb20f3c7e3444b876227242ee83b50bae1d3c1d989ab050e077c4e681850032007c0c189a903ca0f449549059211a41fc38f92910266271421d844b0a1926a60c29023079e40524d0c0870c91262e7f29055047242e2137c3890cee1294641423187220ecc4a48945046225341d8895104de24fc00f801902660a2c1d88951076a06141e690150bae53bc7b7905505da415c3b794d684df06140c18287036e06347de423184de08c44bb49898d2e54a413182611df508c64c482310ada1e741c883b307620ed41d18185030625144a6897b12a225241c48591053a086c4c589070f661a9c3e78919104234ac11c8d84931744bc2e187cf1b0a09846ad498987a20e42118c231042625b2137d52b046325144c485dd07220ed41d885d70e9e25cc373835929a60ed41d883b30dce016c4b683a30bb6175c1e7925312f625442c881830e4244dc48e886904de369c118426f830a26a410d828b210e09ba118c7210702497482b82311fcd26264958976925b12fc23e492b92e61bc44a647fb8236381449545bf866653ba1abc18503060d5c6b98d0b03ca34d21abc18503060d5c3fd8d1c87230e440b880010bb617443d1868d002600741f180cf086625121c8c391175e004c00e8019030e06241c9837707ce033c2a980530cd61f143e185d70b7e0f8c9b745bf830e06241c8839306ee154c029866b0f8a57745d78013003a00641f380cf0f861fa464385db0bae06140c183d901d606e492b8b5b0d5e16fc4c58989099e1484aab4391872227dc0c3801903120f4c520439193ee2e944f183908f9b1f3c35d85a6872326941c8892d0aea0e344c9818307ae2e844d1821313421f340714ba1871a17442ee875917421c6c1eb90c293c727dc4f18ba493db19dc33c89ec974b061c00c81891483137c1bb49e387ae27dc4f180eb030629047578eb91483060c11e823b1fb127de52083d3071a55c44fb893e948330dc4f185d1030a061c2ee818903060ddc1ed8b99187224fc10883331482060c6c38d2d1c5208e45d24c39867224fa61bc18703120f5c1bb83d9030606145cc9571127d278e02989e322d930ce7e181e9200530be0c281832b6930960c28183201241040f0907a983f3f8c82882371d75278e0c280130032060c4f181df07a640a460f8c21888e022260fc38d13c627de4a683d307220e340c2818313ee30067df8b459cc6078c80a49f7830a060c7df801f0026047c0c2818d03c207b45a28e3693c7300449f8391071a01c4493894d02ee307c4fb80870ade278c08788030a3e3eca60fc94d180f15d4601d477268d30060c28183127e0f4c1064bff830e06241c7958f2b160dda5f3c689073a563a4dcc019003e04d249cc68b2b1d1f36898883f070a529a3c0c3a912f51c9e70289328427))) (q (q (ReplayFast.packedGroup 6 0x4dc20bdc93d0bb6175c0c281870312060c4b1817b071e563c128866b00a6228c421896d0d5e0f341d883d1030203842eec9891e46097c8234181871e563c33580531146061c0c182510bae17744db89ab129203ac0c095710e9e1c9a451c18703121e941da837690870e3c0bf417b927a23acac7839d073605ec0c18255013a563c1cd8935073a275c43c88471226061c89380c5129a15d444989d51086228c4e78213117e274a475c963127a061c0c1866b12ae25cc1ac83a304a202744758be712920a444d78937125d25ce3358053030e0624475896d8f46545a475c17f072a25341488183030e252400f8927136a26c49a38911102623aa4b1c963127a06140c3818312ae0e3c4a88d5892c724f40c381831292249c0c38189030625b43d1839d17ce563c12889630cd602742b980532b7e56e24b6c183030e252400f897712da30ac2ba80e292cf0eec1bb495181c209424a4c39b2c2124f61188999048a0a644bf417f8bb617440c3818304a205fcac7493b805a51e490f49378ae656e2495c6a3211121160c289890d3e26da410c185185e1edc81181e520fd1ede0f081ef20851e062eb85d118991d5e0c281830e573efc0f081ed1cb91c6e5ff82308def0a74a9346f5859e0cf2376c3b70649172649a893b127a30d449b431b90aa084a163c56d162d0a1e1be857302c1096637a86ed0b9105ee9a6801f82f6149c0bd892704b225dc00f8287030a06240c1872b0eae0b1c1ac831d0e9225ea163c183058e0bcc4ca42c786fa0e948db87b713810a1e143892a803f0a1c0bd85d10026007c2ee871b12ee096437b8926850f09640bd892704262f141ac8395050e0df416387810fd60c6a3c0d375063744944ff42c7934a0a4c4224287924e05ec12c8213178a0d641ca82c7077e084c3f582870f020c6a163c3bf042616640c19375058e0a1c41042c7858e23f62bc84a90b79096612c817b11fa084c19582130b3200642bb84b30e224d6c8cf850a91fb05ec2e88013003e177438d892702f625dc47e83a70746004c00c87810f4a25448b681b9129123f61be83c513822224373883f13591d3637389a884b305ec493837d11fa084c19583370e721dc412c898d04ce27fa163c9ef19ae269a12cc575030e060c16389cd131e0bcc14c83a5134e2c5cadc83950cd60962163c74d058e44d247ec97702f6249c2e88013003e177438d837d0312060c4b3874912a223f41e289c111121b9c41f8c9d05bd259e4bd874d12a30b1c4a2c2c9226924ae0bd85d10026007c2ee871b8e36047c89a431b8306208418d46f7872a1d5a0bdc92712ee05ec4a2857506fa1bdc489892b0f611bde42386f725a125160c3818312a221e404e9157128925464238913268e19ac0c38183224e25164a282f3852e556445d417b82f614cc3f5859b0bb6175c2e885dd05e64cda492c7eb1bc513fe19484fe908b09144c64287830a061c14394f504f920862ba958526c61ede373888913c20b7218dc57527960c6c3abc18903061c9616c8b4d05ad0c6e1ca89a682f705ec10985d7030a006400f85dd03121c943ab832b178a0d6409a831a8e570ea41be85750e551d361d4874c8e4b05ec1098725124e0df44b3878112f60f14443912f187a25423a6c37d0312060c2ba89c11aea2bfa395c9c126f22bfa392c185065620820bdc92706fa05ec3db897b07521d3449289fb13e616544cf94df18c2270444385e9225e1f3c9ef86570e561c9468c482193720c823a6c97b07521d3442289f48e9b25ec1d485dd0bae1d341be81850312060c2ba8b2113822bfc37386f1020e26f416f83592a6d1ede493897b0752537c443912f0f6e4eac9aa89c48f6f27cc61e89c88cb3523c1e44515a31214522dfcf8105da4232134c83f0979091613486590dce09140b985bf066e0cc4384896d134623f44c083c5111244c43db8821139516fe122817312da16fc11882450cb217442ee871b04d20e7c19e8baf07460ee44ab89810dce0f1444788a512e625ec4e18591020e26848d8896293870f14445880f030a060c29092192a121daa4d0c56b265916fe118895704d21964122832902e61b9c2df955d12da23f41e28889226225dc3dbc56d22a116fe38b8658848b09144b985bf0e1219622dfc65904d216fc2e885dd06520cc438d45bf846209a432c86e7048a1edc51885bf066e24ec4fd89a1139127069ab83c48b7f08c432c85d10bba16fc38d47b793aa266449a89d7066e0cc41c3857513762704401810f053a4612122c6590dce09a411885d10bba1d64122871b06521eda4d0d357236d1ede3db895692bb1484a1847b792ee249c4a893571c491d8e290920485ff14743918764848b19641348013003e268c12282ff0652047c4a28927129a259c087851d052e133c79d42ff8cb209a43ac823112b90916118817905fe196438b89a3046209a432c875902f21f9c3c085b90f6e16642bd87a30dce06140c380190306260419e83c50966222c4078763042203ac1f3916d048a159a3b1c7590c564af43b1871d0aa1260e7488fab027e3d524aec717067923f61d289508cb3268c4a2898312e609a4118865902e625b447e8801175e0e7c4d089c3067923f64b9852118fe25dc2b6923b12f626cc4b98185067a25341dc8f3511fa1c74a9b465982f2249c32c89c71112222c41f880f18de) (ReplayFast.packedGroup 6 0xa641e449cd854641da4ddc379021e4c6c0ae49b78716320a4d9c67d02fd21ee2bd87c485133b24144443b80c2082c21d887a93331604410497b876e0cb4a0f48a3876a0e4c2c288a292c713942708f8292af089c04d494d807e52ea3e6c88f114a221c89783a90b2215b43e682c6927f32bc487493d8fd6588a49cc675162d24d67c18f9109c23e1a37ec6170ee619220fdc1fb13a5004e00986fc9263004c5974927802626da481c0131399228e009890290cf004c49a4821802624f23fac01312991e0600989628eaf004c3fa4729802624c22f1c0130bc51c9e0098b2c8c73004c31c469380261a4a357c0130d5d1c6e0099560815f004c05740bb802602ea386c0132c7d1b7e00991108c1b004cae3460b80264bb22efc0132aa9176e00986de8baf004c6f845d180263fca2e4c0131a11143e009870c877b004c4bd4357802633e2166c0130e5108c60098cce8427004ca1941d7802646720d7c01327ad062600993b6830f004c287418580264a720c1c013241905fe00985de8043004c010417b91e206ba02ac05525d1007e306860a803b010c166401987760ee40eb40138e3606240bf81df0f0205fc38d81df04620ef41098343003a061c00f817b0032004c0c181851cb602240c480eb07ce4a8c3fc94630e3608c4109817f03be0d0c2e485db0ba21c9a00fc71b02fe077c1188213068605ec2ed85d1072e0e541cc801f0d1a26644eb867706ad084e00e871b0656084a1dec71b046205e400c817f030605ec0c28e5b0e3603ac1f383bd003a08c40c481871292175c40087ff073e2e922ebc01902fe077c009818302f6061472d80890e3608c40c485db0ba21e0c2eb87fd08e61c9e1f1868e8baf062438d8777003a176c2eb83b90e4e167435887e28b93061c0c19156877b05fc0c1817b030a396c00e8187076e219a00ec1890e3605fc0ef823106821e0c19d801d0f1a172445183bd0fd626cc0bc435782fe06140c18c251fa2079480e401d82fe062438d81df04620d043c683570676004c0c38019003a556c41087569147061413f871b046205fc0c2818301ca255c61a8e5a8b932ebc2e494f490432f140bc45c983121c6c0bf81df04620d0419d85c917c51d5e38d823112ad1c6e0c2817f030640a40ef8013003230843ab4231831205fc0ef85d704620e3c38d958f193e0d5a38dc189079e1c6a383c1ed1cc11ade0f38e58831306240bdc17f052a05ea2e4c013030e006400e87a50776556a23cc4470c990c6e0a08f6e848b05040a28e44831305fc0ef8185002600640c1882118424aa20bfc17f127e09140c381890b920c6c1c7958f0cd6014c451847907a225b43fb4479863624fc61789d5030a060c6c4871b079a11e218dc31b02fe05e22e4c31b02fe05e449f8185030630bc19c8478863724fc1228187030625220bfc1730306061c49f824502fe0e74128958f0636061400980190e0e03ac10886b70b7216c43da85c9226a12cc95e88e30a1117260bf86b70fce060c49f8185030e09141ce825117ce03ac108862b063605dc0c4958f0cd6014c4b683a3013a27544e885c9126e27a235bc17f063624fc1228183030e0e7412880e10e0e05dc0c4958f0cd6014c4b689d511961ada422c59908191ade2ed85d7067a2e941db86b7108a42220bfc93f048a26ec49c817f02ee249a0bfc93f048a0e540bf49398bb617441cd80cd127126ee49f8245030e060c617915904a20e6c493c01f1376249a4eac93f048a08bc0bd49d193b6275451889d09377275c1098b45137530d614b817a985f061c0c1931304612ffe33b849f0ada44ca5e2c31b003d24ee045893a962f15c458b4baf8bb6175c3584ba58f4a0ee48b64b45a4b62752285c4b30a4e142a3abc18503063efc3ab8b449743067465f46fd8dfa2cbe2c1919d26b52c5698a95a895ff16143e24a41a77650443ed4a318e3e4eac28e933093ff068c7cf49fb842a00d410749f786260c341bb49f580da26aa4f9c60116b127be01b8445268127b62e583f093c71c443ca49e18dce37ea239c39f2b3911a61f8847308d212fc2b342cd859a4b1a4efc24b048e0c3a4e9c03526810bee18382fb020916d62da844923c908168fd82051b65273e1c482972ab21eca4e6c15727ae50d24e5c5171393127c70a49c58aea270e9269122937b19d4790425b84b600124dcc3b70f4e1e948cc87a9044209ec8ba923c936f0edc110827b039a1e8c1ce89b727ae055ca6049b7873a1e8c1db8221286a477c58a49b58b3a1ce43f283bb0fbd26c67a2813f1ce50a268358eb484870a2412148f1804e23c23aac5810ea926be1b1933292ff0a2c4bf49ad804e4e024d5c02725e526a62bb89de8aa3149c2a849a7871e521a4d2c3b12c3506fe2f781be93471614ae746038be249d21b9c36506e5121e3f5860288e311c424340078bea001a4d0c3612a0126563408cf6931f009c69742b387020aca4c6c3b72a8526261d58d2285cf1e7c1734243874e090a4c0c3632b290b0601382c092ff0e2470f497b865633524bbc2a726bd235e2f788d6858b009c1624973865e44aa1b9c3731b81258e2ce91e9166e2cb24a6c59d165a1f7a49ec59d126b0e4c1da8902925f0aac37249038fd22cbcb0648eb8fca035a45fc3b50fda4dd2421c56d14ed1d3e4008f348e4f0614a9b46af8fce240a0c0c39d0d12)) (q (ReplayFast.packedGroup 6 0x331e351927a949f15bc2b58a4e8ce71a1433f817e8c5f18bc33986d4997f0edc9fc46e1861e1b84a244cbd8b9e44f2173c6a104360b9c4834cb590122202657c56d0b4e46249f548f3907e44b243fc59728891be661588888bd317a437c88f310fd32a63d391de994751ac578425987522bc20c4c18904b11bae0c486ea90170624405400b8312002a440c189110123460c488d090ff062443f480983122022650c3a71535327e0e0883101ca085264ed0e121c617bc3a64543a2621e7470592230a860aca232c09d08c9324e1f1853897ff0e245ff4c8da312575a644c3e30a72153a643c333198128ee51d8a58990b0e14aef4c81874a2af251dc893147531e61518c5498e318cc36a4c6dac1256c44d24c47917644fcaf14c3ba33641525f1c39d0d5d2eee25292608e4b0e540cc82a30e4927f65a682d892fb0884a7d88310d2e03444384979893e25d614889d492d3213468a8d1682730c34080813892b31a9ca22480d901a224a4a9c291074e481a09cc0690271253e19a803892971a9cacb4941893e32ea453c70b0fe257b23e6c37f09124bea1f0c575107a241ca68934687bf1f349b143dda59a31da1a5c18b057d06265f1834b188e0d2c5f1897518da25f42ce873918da25f40c48be30ade0f7434b86a323d2252a1a5c34b07c225a21a5c18907be25645f1856f0b1a0d2a1f0c18917c615bc5dd818907be25641be8c6d12fa2f8c2b788c5119e20fc40a963d12a60ee43a48803078a27444a788a709fe25021efcc7907be2f8c623852118750f7e5f181890ade0f841ef89fd12f21e740a8858f1fd927f60c48be30ade05441f083df13fa31e463888670b163fb263ccc6d12f927f66368be32a5631e429089fc98f316045f18821188d31d63a4960898e316043f4896f099e37f2636cbe3031215bc1f083df287a038a633c58103061ef261bc7111d6530d6193803893e30aac2e449e78b021f043de835b0d0619f41ab87291ff617224b7c3930fd21f021a6c4b91b7106260c4834d12dd27762ca944493b30e6cacc4965844a088c822492992ca221a1a6c34d12510f7624f83dc8c731f4c31c48ad8be217bc239434d986e0d3463388ad12f20e7c47592030cd6147c4f383e313e2163c4ee48ad98ce30dc4ec88ac93bb0f7c2b584a313ba31da4ecd52b186922b60b888ad13b1319e1a689758a4225d24e7c677139d311e28b8968986f30dc2b6879d069a0f841ef849f0a42145c4be897512d24ddc45f894f12b2163c2d388c3119e21f440a83512b990f7689188a907b930ee45f8974986f05c461ac8ad12b12596897946a869b0d345f185910d3e127c4b24c2186f230821a6c189069a25ba4a3c11b0eaa0d221a6c34d128e25d24b2cc371875251e623856b12ca24a461a897902e2251a629c47308d603ca4a3c959073e030c24f89d505220a5c4a58947189f1a248b54c47925205c46238958989b223c45296389887163c7104c3597c615b40b8895906fe163c61a434d92520d34621897d189a25a445f8958989b25e45f1856d188f163c1a543dd87ba0f7c2c7848c98874f043f2897c98770f741ef849f091930de45485a8869b30dc494434b87c20f7c2d28c3511860d341a5887c915b127c45645158ada14544494c3797c605c42c68959186e030c0608965128e15ac1bd8c34986f1634688894f06f230d42b5856d12ca25e41cf8349020e30dcae6888f114a2c0261cc4d91a2d30de1a783a912fa23ac4ba8b01093e23144ea886b052e549c4a386e71a2d30d61f083df19e60d441a98fec90cf16044334be3831225ba3c4c7890f1e1f025b7c32b139906260c48be292bf115c0bf474da51e19222a4d131107e4b443a68fdc831306242a4895e831306243ac83dd0c62127461a8c370b762dbc2918188986f06243ac8631093a30d429183dd220a4af486a4c358b6e16e461a450b8b32142a61ac3dd219a4af48794189831225d2617c7171a2d062629981890aee2cbc617418989520622617cc2f12f930ce3f789a8985f15244af849d115b165c1ee83df115906260c48964978b101420385cb001a0fc25a2c57313f1265e31182e0914f0e9c4a5485f8dce11ca0c4c18902e624a20c4c549114e06242b9854907ba217c4bc897d12be0ea44fc894f10aa25d43188523178a537a0c4c1890a92229e250895e83130df42b983df10be06241ac83a3077625e44a5857b0fce0a448c78b45078d062642f857307be25e43578189073a265c45384650146251a4cbc37d102a211c63791b7132d217e1ef885e831306244a38c25852e352c6374bc5911a227c2124b45911219ac5a24b6fa1c24af4862454996de12ac5f183bf02e624a44be83a90a9225d459094df12d2222441f89a90ff20f8c4b28573050e27e40838bc5129d15265f18b6f12fa05cc494837d0a6212ac2a489790af61fbc2de858b18431a7ca22454997c62dbc4be83a902e624a40a885750b2e15225b7c4ab02e614c44948dd712f20f7c1f189650cea2dba5f3c499260d2f8e0bb8958978b1c5c89a4baf873e1aba5d2c66b08e52d164508462915b51ac34f88ac90bf19d465a45498f3a0f841ef854910be4f3c40a891f26c61af43e74b2f8b361fac2de4b2d871a490a58bc62300ad23de17688f693d308c49b349db9b7e30ca4ebc70502fd275629095a093a7518c38b8d7893a3) (ReplayFast.packedGroup 6 0x16744ea85212bae0a5c14c88c3118e29ec532883919aa0e8c1a88353074a2a4c8a487490d2e0e748c8856b022e163c2288a91091a21f470a83f3095e28142888589018204848a1816e99ab275414b8a7b073a575c4678815118e203c14c8a650a42167477795cd06fa2a4450281990b12030442f894902de0d941128cd50fc601f4a6186b08cb319640884f33951a3bd45454659852215ac32c42c7874e0a444ea82c715f13aae14882c78cea0b1a713c223044a1172707c9d5223e2b02642cad1159e575c46291311896383c692411182222fd65fa858f159232145684e0fa2ba282a5c9c39518562e4c4794c858b4e231489888a10cea312c6428ca714162a9c697c09d1a2104460888a9490bf1c743a287410eca19cc42f411182222b242c7856b0b4e232440882bd9d762a02088cac90b3a04448a4869707721d246ad839d0b1e15ac2d388c3118e464441c82bd0b1203040b781070c5f163c56784510a4212340a483f3024250ea15ec58f0b4e231441f82bd07ff282c4018aa6857b23244088697073a0af408b8acf22c629aa15ec117051e29aa08bc329033247640e48e2682232b242c7856b0b4e230c8c886a31c1e03442c7856b0b4e230c55b919108a21a8c24683f3073a16749628589018205bc0888acf0e721f9475584d318fd0446060839d0b1205bc083858f0ad6169c461919108a21a8c24683f31c1e231c41c88c9102223144358873045e14840a4814d024201c408886d30da218bc31886330cd6053c535847322761b9c15e8aa6822303041d585a1051e097c0798a6b095a0444553829d05e21c74294850c822303041ce858902de05542ce81170222376489d91590cfe1a141b2924b0e4e34bc1ff4b9383320d02530ca611726335c6074f1b9e2e40e412f906e9df70e544794ef586fe3bbe29095509ddb163c4a94ed186f646da767c29713a93b26148911e9d771a8c7574eb58b520e2ca8f88c49d5f19e47574b3586f62cd2757c28b0da13a762908def8b2237ba334c45b0cd100ee0d9803f00760d222afc55f1a993986294929e9cbb1a7cad648f3a26223ca72cc6190a0d00c601a803325ca00c271bd079207e07848034e2d8716577a715d059205e079c73d41f183e23f62714c13f256a07cc7d841e583ca0012479d3a511e536be1c7859d19ea45243a486211bee076471386b12c1200346d74e278ca61ac269cc17f0ce634e2631d1c118c6094a47bc25f2069184630888f69c4307cc0f390429c3f07cc0f6900c9b0b35f40668d849c3b1b1c87c4ce399c63e4a2eec5dd2a5135fe6bf906e9c23147c2908ba29c1f163c9bd4d1fa496094262bc65d24110796ae281e48bef17dc16f4b2b965612f451249a193420e3c68f83da85070e3c35987a5076a0f6c141833f044a315a6eec3b50fe9079680b81e520d1194e1128ddc85071acc41582828197088406582210ca6070c2e494f71a11380e2ce87d30a213486008819b1a411ee63dc867f208937fe03191a09bfb0b141284dfb8e9226926a6c7a51a991f2638e86970f9137ce2f794b09be3116c04d4dd38d4a374a6f3c59d2291289ea078e15144d36ce08f85c6946b36cc51a943a9bc706649729158946b214410a86171aa528ce5198a349bbf088c04d4dd39a721ac26e5c05d00c24e2a6e2caa11522503c54f4a378b3a34ec10a928f1aa528ce51b8893146514260ee85089b673b9c6d94dc1a54236ca1ffc3ff00dd36fe12b8d830d1536e68d18d529b6758cc6a9c2151aa6083247fc59d11fe3b9ca6a49db93b63f3480c81e520e136be2e681b09b5b52f412b4daba04641fc0f28fd89b5317dc6c84da79cf6580c8554da5a6da141a6d1c221071e4ea48c34d9d8b963bb22b0c5610abd36669318d9521da1b0487a4d958d7a1b1c8774d9382ae46d26c8cf5b04a936360cc8dbd22b1362e7a88e85027e3e726c3ca792c2a29926c2c25116b2360e12b85fb04a135fe81c81e71d111b8e6548d148abf157c3718376974f15b42b58ba69af70a7408782ba9af300cc34a4d7790724c926bac59d0cfe1a14616872723d1188e3118617089926fe39389be9acf1f4c6b34d738966141c035929e9adf0ea41d28ac49a6734546994d6b8b0a182a6b3c9950e4d357e2e487809ab716743f2938e9aa717d43244d4b806e46f26a4d0f30d7243e26a2c1572729342668480b9004134e6112825692cf1e9411089669a6f39c481281e7209534d62c788709a63172c2e785cd055e485a697c7e312da188411086b09a5730b44764d298cc6543a692caa715a2224c5674d23826204bc010428d851a0f22690c2af0baa4c1268ec69f10e1346615183249a2b1a1c340817e9a13342401047998f260b3c3cc4d13804e490231dc63b0c8205fa687d0ab1f26050c73d4d0d86d2159a685d44313293426925922a9a0f0cc410644b989721b92063c01b0976411205ac0b5018d3416154896c99f357345584cf78ffe31fa4c4c72113110bbe0db82ee99eb4eeca08942699db15b42c786a30b4657648b14ce984a209542f78ed08e0f1c1c7e24bd5897a2f52673c19922b209543da8dbc99c704fc7a54cdf8a422bb266ec2371d8933560aa85d71bb2088c4b64ccf8dce1bda376c1cf0dd9035e1ce80d6859b0b34aea40c7818e0082666c2a90041332e454887096132c2436847338e661722664c103270d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fa333c5a9118e203c464881114ca199c3b486cd0cea2ed2048c1110ad6130479a8091181d13d64c98111193a16742608ff90d2e0ed40b887df0b52231489888c32322057c69b83db066628cc33490eb20de13d414590cd1b2a3c6c0688d349b2b077c0fc820103fe00148798e890bce106c0a74d378b522314898838d071e3aac5194c9d89820444607c15f02e22e8e2d488c5226215ac6f78b2b9432312c57e4a3580d204ca40fc81f1da5130626089938a42147c56d44c39b2a264c77e82611ded13060888171098613040af81110cd20f642d087f7096628d467a86510b522cac0f28d37006a4a4c04480611c052cae462913109f128d62d087f70fa61a5c2d488c522620ed45138a3316560f6451a4b2b9b5e3aaa51ac5a9118a44c419081db063a04c4097835b1d5613e40d782511a6e52dc12b4a27876a0c9c6fd936710a318846fb46698b4212b227cca7718962802261c6690b42057c3fb81110982379c67a86510b522314898883f09860cfc27c8e75095a039451a909c89f32cac5138a66898719a42d0815f0fee04441da859d0fc61d143a084c11bce33d4328838d095a214494284f907b2303c2614a35a096098c78144c39daa000451a8a3701c250d45d1836b1c4e34fc2619388974750d412882d10b8d28de079806f035d28d63488d9883531c6408e81a88cd3168408884c10ca2299433384ad07b24262333c6350c662e8a260c1110966057c33484c107b216843fb85a9118e20e41da8f051c060484a918a368983044400085a102be1fdc33484c10fa61a5c33384b3065a3c147018131025e3aac1c781af1ba6172c2e986210d16076c12b44c18fa612cc1da859d071a0ccc78284c08cd304441ec86690b42057c3fb8111076a16743f18667095a214427c87451bce28d48e28c0f81ca36544c98f02946b36e400b800d1b6519a62d0815f0fee04441da859d0fc6199c256885109f21d146f3838d06663b5451a807d01ca02046d480210d2219a439381a1239218ac7084667822212cc2d488c5226216840af87f7076a16740008a33071a0ccc7828c9d0fa613067018507022e28dc03e80eb2532467c8d083e70036303c16d83770982199c116411786660e341da8117026237ec15181c90d62199495181592afa0f9a64ec1110b42057c3fb83b50b5223148988a3306660e34256859d1bce1f8c3a28c9d09f23b5479b8a35946a3c8a79bc07d010236a401086910cd236642f987269e4736e407995bb1982235c37e4c9d993a419a782cdc100fa42ec31b94269d5f0e145034da9833206bc89d8da91b1932762ce90e50d7a1b0464e4e159566385450b4eab8b5223244088eaf14fa38545014e118b5223244088d850d9a1b541318f049b0b19d433c8a8c972f563453d4a338ad628cc70a8c4b172d2146833859d1bce1f8c8728eab04c221448194431940a3854548415f822254ac2188d850ad6057c25180919c2256ac1d784f10a3e024278ac2d90cd6014c47841a7835e19cc12b8255044a492c0d3817e9deb286470a8ab48eab047401045098a12141a0afc4311b0a04442d0849f095a057c35991ff07b21a7c84e415f886236142d084ad022205c424f86b302be43ec3518aa282bf127c551856b1432057c1ec8ef482bf02742d488c5107e38540af81070eaa2ad277ac6a31de93b4e5478c6f143137beb0a8a9f140a37bcb0b8a931fe22a4240fc56b0b22585453d83dd140910c625181112a56361478a8f370a42137479d86b301de03c40748ded081e44348448f231da63a642188449008e437c88a860707f607cc44e881f272d3cee29490ea9e2b36140888f370a420f6478a4f37953e15acb0a8afa9e2b37b4359852921493bd62d488c910221acc2b58eaf2c2a28645478e15156a414c6738eed851e361a75dc58f18ed3aae872906704c63c426f6c6a30d3e2a8a6cad06d206e097c78a4d85933204426bdc7e90ce637b4af54d2186f60dfc5c24d1389323aea66ac39b1b09274e0068d208bf70e644e9417b8bf605ea4efc02713bd2d6e1ec8b5a98e71b246ca4c11870635ea168c2d11a25303e1ca93dc914f0cd44534bd18b1e2502596c3b116592e9e1bd9250861b0c34a974ba5844220c24fac92313e927be0ff89ee91f307fc47c44ff876e13fa4f2c38b13c927061be89c083730d9c0dc471b872a1c6a3b1cae5141e1d8c5744a57874e2a624bac3a7153d239e1d383a9154514ee2b692d6895f148467943538a424ed2088c49f02220d4c257853b11cd252e33a8e0a91cf2e9c55195e1154114ee257835302222a64551856b075216442d388cf102a5734548853b128e281229dd4df154512be54a8353822212bc1a9894b2abe25d42b5856f0a76283c38488e708e525d62b58ae892970d4c4a5897506a604441d38afd1d562ba24bac353022212bcb0a8ae90522163c63986a312a623241bc837d10222ad450c86d10e162e92257c11106a60e9c25789752abe15ac2b78ae5141e14844a395d1155525d62b5856f0ada30446078a571dde251c1bc8bd0895f58541a98111095d196657d8ef515f912be4ba8afa86a70d4c2b58ac886a70444a1785a7118644bc8538ad2822304441a98a99095e557c573837f1dd912be14889d5095e2b921a9c1110cb20d4c550837f10fb163caef4353895e0d4c54f44af8fca4dd41ac88ea86a7) (q (ReplayFast.packedGroup 6 0x231c40788a11aea02447818db9138e128c2b58a8b1dfe275470ac4511c2a118a781cdb315f23b3c5464efda9fe0d2277bc3a915f53abea638a7c9b670edc0aa839b044203044a4916b1b2a36cc478468f918a44c44508d7502aa13042b5809109461a3c7578ad11b722a0433c93be9d5f4fac6708a81070a0ef4553468f812213046ba84a31192204446291311142230c8978acf190a36e45408679194e31c404e8a6b06921a3c27f871d0e9245bc569468f820e29ac5678521118e20e42d0814d00e21a3a456c00b10311a3e0e083b702323abca9e8211115a4c743478eb5845209f2757d3ef08e61ffc38087130b92379a642c4a30ad62b4464293eb15013aae08c81131cbb036406d80209c2b19ac363960b08e5384606d81c304fd37ee6dc8da89bdf0cc40e08087299136e61db81550442249c4b68db398be333606c80db199936a61cd82210182317c4a4916b1b064e9c345865d29f536561db815507360884060922d1952360c1614d7589824b126a1c32b0e3534ae1bf837d142d2e861dd859d282e1aa43fa87df0e821aac3d18221073a32743398ba12a05347653a8a012c2e299a64ec39d077608847048c9d0aa6014ca1a866b017a449c3e288ed034a1c0c2e44c9d877608846ba934b224e02f40d28d2a85070a0c9f58efe919b2b444668a80898305c42604c0fa92a29a23e4c67918e113063e488bf09820244607952b15f9303e60782698b2254ac1344a61907e2982134cd7b18ee253c46282691565303ea958a168f9313040488c0f142a285c3e4899914311f2629084a30ad6164474e85a31412230c464912f2322204464e8927140619e46388a0103820cb4418827f0f92076a64ec0d11a39303e1d9856b1b52303c64e8d430a42128caeb88c5118e20fc4078ed318de29842ce87e929221f7c199871d277a298a6a1c58f1b29327657c8a8d094636cc6374c0f9b520ecc1c78221181e1e8c6dc85210946575c463880f193a350c77a4db993322bea607c221071e36a42b58afd05062be42ce84a32246385446288c9118e00e419991311022203c27c86332812303caa74db3907e2314aeb4da98ad616446d4889b1b663654290943107ba29fa6d9c7a30b220ecc2b5838f044236cc290943118ca350c5524db38ad62b042518e5c913715ac561889b15f136a62c8856b199635ec6ca85210b4a230c46288c7225e20fc4078c6f14c20c9c6d484ff1b5f1c748b74da98546148453186330ed61b9c2c0936a9b2b0f745454d7b87ba2a32665c3b30ad60e3c1108c351af6249c06880db120625b4654829b055206bc0d38251039e062cb0986971b2a148466585a49b2b541c5584d7b9566319457c4d3581a21a5c69a4c71852a31c26a1c0391a4f382497e866b0d0a014c6938d43035e036c1614c9d876616743f4960d0fbe1aac38e87411af5303e38e86e723d20d3434b85c90d9a0694a4f4a61900631bc53e464f954a44dc55844c194c2024445f864f1432164425195df197613044a78a028c9f22fc3d58cd70c9e2a3c2c884a31b0a26da327c8bf0f56253c71685910cce193c55a4a61812229846078521193a36546218a029b2b14842518eb4993b1e941d9838f1a6e23144509131122a503c50386750072329c04e8d26981f303c50a8cd7151529862d087ab0fee02442b58a610a42327446291311b2a4fac6258a029b2b44c4a07838f122a286450394311fe22822530cc0f14c21644716844b145d34de2908c9d894616a2607c58f071e31dc462891514292ffe351828b17fd226e2518e9c89eb0204108449baa562952088c89b110102460488a990936024408884f50ad22ba4410955e89eb126c048811109ea22fc57444f58222024427a849b01220444573899915d113d6572849f0a42448c5e888c5150a44c4a078aab174629bc0cc8c2b09e92e8e1478cec8937024454c8ba301220444513856d09352e8e0488a99214e247c452849f0b5214845724a27875e1a9c47fc49f09e10d4e350835291533194507487d871a05c419382a318aa283a27ac171141d126ea958ae687971a9c24d84f08123128c04842838a422be20afcafd27d62a3a048c11102e202440af8aa1140a045e1c5887c812304440b88111012222fc0af856b079615ac46291312c2a2caa048c11102e2057c048852115f2285433a858f136d024608b809102be04442c788a90b5223148988bb5071a0ed42ce88c91022230c8c884b30a5223fc1418d1308a21a8c4388a8d091a40f41f985070e8a1f4c27a8dd2850716a44629131176a230c8c893eb189619d450186a300a65444438828304be409a454c5a10fee2e8a08bc15f0222289c2ce8de70e921a5c4548171022d22a628984b30a0e0fcc2c7845118ee22a424641178222057c2d488c522622ed46f38749022e58225dace1509823382513c56b0b421fdc0b88ba32c2a2ed208bc117144d0a0e2ce83d906660a0c7fc4bb58a422bea048c091146604440af80910b5223148988aa1189605c45024a338a3e2a5a048c111012222fc2b58a332c2a290628f8ade94670444048815f0b5223145198171226222fc5954a338ad65852334cc551431199e57e94f3156913d607080ef1e3513061c58eae8123264c64e8111076a13042ce87df0e3a3fe434b84f5012229042d488c5226216840af81710cce13e42568f1b01ca) (ReplayFast.packedGroup 6 0x12bc62e8c18977302441a88b6304d2199c2b58bb90b1a145c2d288cf102a271c5474bb997b209645cad5b71729199e2b58bb90b1a145c2d288cf102a199c2eb8db315460a3453c4667977215ac2c685170b4a23148988be11b72199a5f0cbb90ad6163428b85a5119e205455a8bbf91ce57325dcc0c12b6e09645ca8d1117b1175e06083290332456497282230bae01f40e393d4972b2cacae64b6f907e32ba5b6c37f2bbd2d8e1a8856b2c5d2cae44788a518ed1c2e3858b6e96271c7427f4a6188c238ca459c72f116526d6b0489a5251201a493794068b47073cb09435184d20d44273c17115a50d5695388c286a3139c04885910ad6128c56585170b46230c462912f23220d4205fc381052a063405f823f013a0d5477e485f839a01f410640bf852a02fa273c17104d3168413484e702f120ce0cc8d8d29c60b72273c091143215acadb8af10a2e16944629131107e139c4198c4b15fa217c76988a780720f64465485f918a20fc4018ab4906704dc2b595b715e2145c2d288c5226220fc55184a31dea3b4c5958ac5025620cc45387f103323bb47c04833958a04ac3a88afb0e463eec1ec8f9089cf15acadb8af10a2e1694462883f100631bc89884e704ba312c5308ed3103f53b466544e78ad656dc57885170b4a231441f84a3103e2bc4551856b094656dc28b85a5118a44c477a8b2b064e0a8c7f894ed15f60f746c387170f410f761478633209641342da904e84d302442d0817904d215ac2c885170b4a23144619191225e128c1a84269942216442b583dd136a14842518c772c2a23148988a9b189609a21eec5910ad6139c63b83dd118a2a1c41f8c3510bd139e2b584a32c2a2a6a1a8c79f08a21a7c8b793ad091a139c1a8883294c32f845dc8c35172926d62b589b50f56284455e84a32c2a50c454d826984d22bb24dac56b0b4a23148988a1118962bba433cc4b1585217e4018aac8eaf482c19046a780fe03ca2afca6111890f86a95817886eb2b2c577837515590ef65678af915620dd61938efa868b1a9c54f4187910e0f849c94119877a0dd46a14091868a219c04881871b361aa408c87390b3a1e940aa85830a56217a08cc7391b36167425985830a562c4c28784db0a0e35cc08c8637266a0fa43cb82fd0ead061e0c38ae9030e2efc2af8ba71509158624f93e48abf024443383450abe26d46cd86a90981157e0488867177e061c2af8db90ac20de40c38867068a4ddc55545619e0a0f14443912f15d2525455d455f844203041cd82570cd63bfc7828cb315cd0d165df8867068a061c04885a11a422db457285210abe15841bd8379128e2d8a2b0cf0510f9157e1cf85890f46055411080c10cb2095c1a4867f19ee16741dd8ba1193a157c3938d930ac211748f480150266380c730863699ef03041a487ff19ee1bd45fac4d321552db60c38bbf1a420d1404885a11d6a2ba45fa8f0316d93c161d28aba9d6b2b9c2b68eb49a432efc4338187012234846dc8a851e072b9474ec49f1d9d34865df8867030e3c0c690849f030e0d145df85a110023cd474e8ae89e07024477fc1551136009c3988da89d3b0ea47778ae4977f0d140c38ac8970b364c08f4b8390062efa5b6cb83170a2db42c783a50a7521f624f8eee8ec71d8c5644867868a4b1224dc7f127cd0d160c38345117e2ba40b883450936061c24f91230d3e2314ad6883f15763abca76887c8f8f46241fe434582e2127c1a28091030e2ba45078ae52bae16742c788c511520e343e3886715cd1f1e89888bb122a2a12278ca85070e3bfa1a2c49f030e05c42c88345141e22a42b78ff11d690d163e385a10fee3a745078ae52bae15bc34f88c51d6a13c441f83451dff058408387171d653ad6572895d15753abe507880315553a765728a0f2c2e2aaa43ec8c510fa2b9a454caab11522b925b5d49516d5067e0cf8216943b3a7450e4d759a523ad422e4d5b907e038a69ac08701e532be4628eba990b16441d484ae97eb2004a9a86a9098205e2347c333290d193e0e0883104fe08a40ed874b0d5918be5458a8d112629f2141c3b72485061e75d862f0d1e35d404888cf102a061c1418d9b136a128c35484c10b1e2d02260c39b018245ac32c868a8507233c40a88c3225e35bcae6937728d62ad20c3c8cf102a231489888a1118644bc317868f1aea13042b580910946383c32781870506118c4a393d9236e0dec53e4463852e29fa141c39f0b120eec3d28155044203048b58c9d0abe19ac2278462830f0eec2ce85a1100254d43ef8741030e0a0c32cc39b044203046c1464f894635bc32c95cd0c9d19664a38658913708844a446599ade15ac32c894b11352d065a08e2524b246da5a0ca7f195e2b0a141c283092e2d041d291b706f63cca5a0ca7f18862b0a327c64f156918be3178eba90bf2c4c6b980c7026518be317868f09822adc04888c3225e128c42f89b517e9217ea4a8ad28c5f02442608d750d1e18bc69b8ace8c5f2adc4629131190a128c56788c3225e44dc56988c7101e20e445091910ad611443178a810cf2118a317c59d159e1484060885f069247a408386970c5d1a3e75d8d750ad6024446188c5119e464489888150d1e252c4e88eff0e7e2d046dc8d5b138e298c54784ff1d5d2d0639f8a7706622d0469a94209dff1a3c4678815118a44c42b5894b0946))) (q (ReplayFast.packedGroup 6 0x169425189d5118e203c46288a11c290b1e251856b0b4a233c40a88c32322274453a82c7153e08844be8ac1074a465467c42c793a229d41d3829119f2175c70742698ad6163c1348aed0a421694467881507920a5c54342698b1e0e7c0aa80c118ee0d24467881515da09a46dc896719023764ae68aac84d3128c4ea82911535046e05f8091023615ac134858d0a2e1694462913127d61ac457c42698b1e09a42908c4315dd09a62258c1682370b1c232809120ea15ac543858d0b4a231445091310c5e0e5c2288497023609a2163c53b017e15ac28b858d0b4a23148988465077e057c04885a11002128c16387bf1b661304354944d2ba91f268f4854b04420e6c060889b01b205bc01f8d9300411efe8ae8dc48a77119405f815f012216d42c7839b02aa0efc3d285a110021efc29d82210982259c354915f0dc257523dfccc30f7e305a29dcbad194214ec5d547bf874e163c29d8aee8d63125c76745b58b1e2caa2afc5130b5113e61d395cc88cb02fc1df92c4886315ac4a5437590561ac431089a485df0c9c7ed42939f460f647c241178546046c6888de5065217ea05fc293017e045c96280911596145c2b5858d0b4a23144508a810cf234bc653429382be02fc08b8293077a05c417742ff8fda48fa177c56b0a2e16342d288c522620bbc7168d7a8527045c04881710b1e31dc462883f142231bc54340bf82be045c149817105fe0dd415e849f017d0af61cf88ea817f15ac2c685170b4a231445088c91022231c41c82bd077616241cf886b10c22b3c5408aa70cf202fc6538a6b013a0d240838eab1b92052455b8121038220c413f836b0c720c921eec10723190af615e8a9486eb0bfc08b829302e2163428b849f11990bfe149817101222b2a149c5a102f2045c0af8091052654ac5b1856b0a2e16342d288c7101e231441f837507ba2f5417f86e70b0225ba1bacb630b1a15ac28b85a507261fa41ba88c91022231441f86f31406128c5ea87c91a390ffe0f6900686eb15ac28b858d0abe1692149c09105262d8a177ca0327d6285a08bc37522ba045a0cbc3ab05dd045e0cb8375258a05c408b8091026e10c44538039066615ac28b858d0b4a231c41c88c5226216841ff812b0292052c27c84a3020e01c41ec8fa31f5638a422484ac87ff15ac28b858d0b4a231489883fe8863057c1de8091026e15ac08b85170b1a16944638839118a44c40af83b5072a0ffc09584311f020f6c199814b246e13e40f38f6c8863045c2b585170b1a1694462913107fe04ac0488137118e20e425183d9086213e40a58f871f0a01c42da8cc08863052c7b78f871f0a07cc2da8f8887ff219c504411782be024408b83bd8fd2232a08bca11022e2bba1bac19701220dd41ff8acb0ad6163428b85a5118e20e4462913101822adc0958aa7115a450c1a440d78fca035a1bac197077a05c41ba856b0b1a145c2d288c5107e08841c7815f012204dc14987e92922128c1ee812b19fe3e8c4b380ef01d2461c1288d5913a607e49d3437581220dd21dec171032e15ac048815f06ea145c2c685a5118e203c41c88c5107e230c439838f076a16841de87e9292204dc251843107ba04ac1d58fab02963e8c038952b026e0f740958cff067e2f5417f872326161b9c17a829b0a7211243df81b511e208421eeca0910062a921dec09105260dd60b88b62832f057c3d285a1032e0dd461a949d0e610dd60cb915d258a05c40cb83750ad6145c2c685a5118a44c419382a302be02445ca8ff129220ef45028a15142e128c33a83dd0f5a386c50043bd8ad6145c2c685a5118a44c441f82a3072a0ac404888f3077a2a8425183dd09f206643d082d70e32041ca6d8d9086eb065c193815f01222e540b8949117720ac404888c506ea28420cbc8711bf602440cb83ff88ca15ac1ff44658ad62dbc232419790e2057c048819702be1634110838f0f4a0a4c3d589270fd2524406d878501ca03a43798301094635fc40f8a00852715ac28b858d0b4a231489884a31769065e2c78221071e4d4c3d2856b18ee230c4629191107e44c4149849712fa255452c9617164e065c5eb4955871e4d4c11087a51476296c5108197924e1fa4a48819701ca03a41808d7e90e3057c0488bd902e22b2c1cd8871154e23ac2b5858d0a2e16944629131115b53cc5684871818215ac2c685170b4a231c40788391192204446288a1118646445f08349020e05240a68acf152a255409481250946163422886a3194a21c424680d309d20fd43b286e708e619ac6538025115a4e5a5f0c58d0a2e169446291311a492f660af80910ad62d8c1ff8b9517b10ffe2c685170b4a231441f83fe97b3125c2b5858d0a2e1694462883f17aa0e3c8988431176a1fa4a4886f31a3a0a3c319907920de4d7483f4bd5942a200c5584b6396c63aea5dccd3715d92e561c7935296c7231441f8aad097a284252cc56b1c5a28ea232ca4710062f021a8c8c7101e23244088633194a446caa7429397aa2962134c58308ca05ba0afc26916c60d442b5809102be0a4c578858d0a2e16944678815151e3b4456246678a2e33ca149d15d1ade15ac149858d0a2e33cc1bc8ab485272e545ec415f84d22d8c1a8856b0122199c5dc8be10b1a145c2d288c5119e44c440a8a8f02be0a8c1e4829314f20ca46f24be18ad62e2cadb837b04b2) (q (ReplayFast.packedGroup 6 0x21ac443886506f60efc351927b04da034c0da8321064a0d0c14d81df0cf20adc373818f15fe002c33588190d9e110436848ad8e3a1d9437389a315fe19f41ab472f86ee1cbc113813103ad1cbe1bb827306490f760aa8d6923950d361ee8ae284271aac3548d6b04261a0c1a68d5e8b130e7c2c487410e8a18e46af8b370d0635aa1eec3dd151119e68aa828c87bb22bc1df8179057a2a2445683dd1aae1cba1eecaf3077e19e414b837b115a355c1e1888d10224d4456c888b1072126463886d514e618ac04388b5128e2afc09b945515d63dcc1ee8dc8916b0cf401d821691672a741418aae915f2e9c57b48ad95122bcc6128297079222344088a130cf24d4456c84991a261b546388a9d0c5629cc0e0808704220854194803a91534c0c192403b873e16249f9803a914f095412b819d06ca1fd2434c36305870dac15382c290570634599472f951231ac509460b8d420a448444553873a0884129916b07761e9470481a511da1aac3548c2d0aa6182a34dc0d9004119be3df8a8888a70a641488b1e843f18cc397421d88a61a6c337821d043d1f8635088688ea7114434f8be68d5f18c436644ef8fc21f7c132861d10561d4c277944287330e6435748a1826e3e02438d25d053a500a434c91d10d2246c43b898890cf0edc0e08331046253f2430c57709b5207e1c58920902f06648ac8d8d169a4b92406c357185114f629e84048f93454c15f47bf8ae619e40518c6f21b6119a3c4c3570fc51d8e15182de8e5f1b3c2308ca48e1716ec84c453d8bfe14f2317c6c3217d17de11083b71a0914f630f92a104fd13ae00680dc895f092497244379b220dac2fb43e182aa0e6c4b343df8fd65092188c7391279065e1888d64817f065c401405986aa0f8402c84af09460f7c05f809115c2145c2c693b30d622aec5648d1101822b94391862f0a7a13ac54288b506f610da317c3a519e60dec54244ed8a7a205a257d2c509470f8402c83bd06a901661ef80bf01220164570858d0a2e2b24782962d15cd016602c83e1271a0d5202cc3df017e024402c8ae12abe128a02cc17100b1128e2c68ae715ca2b241bf8f05095d07ae24f8ba280b3295404880bf07be2b8422588c7101e20e44629131107e230c45788730a2e16343588abb12c22b9c5078ae507164b443d893470e46043437486ef05ea13b4aa7814b0c26016420d81eb00f6206c33688d087c3128c1ef8355017e024409b83e1073e16240b8862f0fca2b8428b86b11f561e247c9462f817e0f7c0488ae115562b2478295cd15762b94443829d10e64c2a1f0c091017e16841f08ae10b1a22a2251c4a307be024405f8ae1155605c45648f050c5d1ac60958aba8c5f145c2c683792abe33ca2b5c56d1c150f7e31783df022e15ac31783df02aa0d543d280bf01222b845648ae72abe112c46288cf226220541fe8cc3150a1cc454c462f87be02fc048862f0ad62b8428b8aab15923134ae683c914ae0a5c6dc8a848c5f557c04880bf07be2b840b8844b118a233c898881515ce0ff45648a85198636a454c456b82e20f7a278c49f13a90f7e27885a107be05e41aa87e91fe10f7e05f8a0f0ade02fc04883df0ade270c5e544f1a58a295404880bf15c2128c50782a3064e0e3422588c5017e315457344a394aa024405f8ae107bf112c462883f1d5d0d5605f8ae907be02fc04883548863145c2c883ad0e5e15ac29e8a1a87bf0f7c2788431017e2b2408b80bf1556164461044318d6210c427883df017e128c38581070c5e283c22591211591128e3178a0f1592376c555443189e20f7c05f80910b421ffc46584310ade29145299061147110c622584a3231610c2358c4f1017e02445f88a4f2c5d16d62c0871726d513c605f809109e20d5657080bf0a2e16441aa853d0ad62aea1aac44b06aa2aea278c17107be02fc2da84f10c5f15bc50744f1941e112c46188c5225e20fc6568eaf153230d427843dfaabe02fc31785b50a2e112c57388c5226205c456483a907be382c35e93b48c5f295405f85b5141e112c57388c3118a44bc41f9131187a32b475788bb15762a645428c35072a0b1c3b145b5817e0244570456b987a04ac45944a38946145c2258df9119e1c7c40a94c7179d128e5e58c0906f23212232c521101910c65c18a44858f0cac63c428d86f20f020cbc10f2721057e1c794ea82370a740cb40d782562ada05fc5b50122057c05f84650236035c2b582c70b1a112c46288c92262204415e843109462d041468a8d1b0a274439d829714ee1b44198869728410b1e2b58ebb118a44c44a582bd15dd0a365468b35172d035e232811b017e057c04885b501ae03041cd81550ad618bc2c685170b4a2314898828d058e259c260889b22d61aa49ed866b0f7e036c06c8e0b13fe2acc9ec8ac2858f252c550428d8ad6163428b85a5118a44c41d3828d2b9a0b1c5b68ec915850b1e4a582c68c5f03041cd856b0b1e31dc46291310c5e1ac48b5866b1c162bba3dfc7a507721cec6ca80db0f911ac64a58bac8c5f0a448eb8aee8897163459842c794ee175c5594269852e2744531411b817e15ac048815f08ca046c134858d0a2e16944678815118a2284163844b118e203c2518e15079114ee19492c0892f0a5c53d444b938e2a2a163c09102be02fc232811b04d2163428b82c7017e11942b5858d0a2e) (ReplayFast.packedGroup 6 0x1041f842cd873605e215dc2cd1511091654482cd155d045e00784ea8107020c03f802080eb045c03a868928c6045c03a82bb109a0f6408b807505760e74062868922d655bca7486b302e22abc12286f714250d368528f49028a39e21a5c34d0caa304a15dc11700ea03140bc8349048b045c61c80748397554c1228f27028638e20aed45b17d902fe14886b480eb01d408b839d0f4602fc0ae822100720ecc693415d80ea232c08b80bf02ba01d40e587f10fd22a7457b8af3157e1bec53941cb86660aec15281ca85770ccc67381990f424e6c3818715044a05fc07592cf27a908fe1b282250fe9072ea31871719ce1e840d782a700fa19cc0e593d482bb045c03a82a3017e0c9c1d8839d0e2e3c54a3140d588a62e741478b3a817f05e403a915d022d01d61a5952b155e0aec05f834b02e2284c03a8abf075a05745714075869601d41d98117044205c460e8c0d17d608fc2b9829d01aa305215dc0bf00ea045c1a581710fd22e845098abf15e608fc57540bf80ea045c110825d073a1e8c49380db120622cc08b834b02e201d41d98221124e036c481896d05360e742fb81af04a2062c5098ae30ae6541a03ac34b2a562abc03a834b02e202fc5098a9d15e62afc1c18547107a551c57140bf95ee01d41a58171133251545098aaf15c615cc05f8af30a3a2baa10fc28f043d01d65578ae3069605c403a8a130ae6200c41e912f153a2bdc99593ac843b003408f40d590062104436810f0706045c1ce87a32a0e0aec0c586e704a2094c2c080bd170a4e8a03ac117069605c41ce87e92b961bcc5098aaf021e2b8c2b98803153a25ac5398af315d620f4420845109321a8c319851d0b26464410e8839101e124424680bf029a035406983f90a22049403a880b0b110d2e56681790696045c6dc8abf155e045c06082211292062c1a4810706f20a7415b886b294502662b387b901311c4e04382148a231384274814888e712cc6b994dd0a210d2e5668ae3153a2abc1d38b451426045c060834915c62abc54e810705220de435183a709325734444888d10d62044368866b08e60954373834a8df7450414787e08dd70364a1b423f825608fa357c1371f2519be05d82328c9f1b9c57f4597864e0a8cac3864b23ce185c4d244ed8662217a1c0cbb317d606dc5ab423f821e14746e487230b2602fc27688348427219c0bf4117822e2a220aec57326b2200a08bc1170e260ecc0ae86fb02ba084c57b811715e605c4509866f047e2afc34f9495123a2044a3183e30cd61abc56c423f822e1c4c0ae8af302e2284c337858505460c9c11f8a7326d60a543198715209e479c95689a4847f0c9c15184ff03821a6c628415d822e54ac557838104262bdc579823f2a66284c087864f157e0eb42cb9495123221ac438815c8c9f08fc5098aaf022e0e4c33785850c9e29cc9fa82952bf20f64aa5464f822e1c4c5578af3047e284c1098af707020cb434f81c1155e043c57b8729069e193c575871f0a3a230448c891b10d6203c15b876903161baa394caf70b2e0704557810f0f9e246c41c864f15d61474518939f02991c4e1098af7153a1a8414581170d66539c84446fb8fe248fa37bc10f1e911a6e7f8832705460e4c38b94631d66519c8e180fd27c21a6c13f46af893a1aba327c1c10c9e19e607282b398f6083211fc171022d084e10983bd022f045c566421395121bdc08b823f155e16145668171072620844b786e714262afc0878c111076084a11fcaaf0dee16141c08679120a0e4c3f4940d12de1bcc33586e714e6043c14a818d057e21bc431823f04360acc54e46f78cf219be3378ae28cf3045c33c46eb8c56083a33ccacd02e2284a31cc63d02fd17461d2837b0782057444442b38566279c33e86830e02172439445898dd61d9a0aec15102b915062538d3488830fbc6cb43dd845245f21a6c51b0a3a30120aec10f053a0572166c18d14e5045e08b934c856733c44f38c670e261aac394423389020fbc22c802082bb21ac41f816102ba0adc15d8541047a08cc159412982521ef2136c5850c722cdc1ab418f87761f94a67818f0ba20d6c13685c9166e05fa136c7e50df647d20c7c5d30d560b32094c67d0d060d5a08bca89115e0a5c1bd839f022e355c1a691b1020e2afc1e0888910d604a43f293b318fe333c5574129873e46c40838abf1aae0a5c1bd83c1111620e4109888d1022222443583bf15e60f7454e818f067a00ec557812904da1a5c3c043dd852e0dec1e0888d10222224435839f0d4609b44a38aae84db0a5c37b86e715fe0f8c3358ad90c621b3a109cabf15d637244758af2831f0eec2ce858904261f8a094c0c30d063ac208bc297073e05543d183b9069a46c4094859d1bce1d241e48887111221944358117155e09b40c7872e84db1a5c54e83a7043649ec13680d1036a2a741d3839f2362041c061837b02aa1e8c55783dd19520ddc915829b0cf20adc373818d15fe29cc4d181d70bc604c403e806e82530e7c4758aeb073e46c4083829715e614741e48889111621ac41c880f02920484094811715e614741cf91b107720efc55788ad2852063e083837b05360dac15b818d14e63aac4184129873e46c40838aeb153a045c579851d052e0f244458839029204940948121029a203c4b583b9155e22b410d83a7052e0f2444688111112)))) (q (q (ReplayFast.packedGroup 6 0x176e42b85db04fd1c8ea3381a913ad1a3e2e484b50d1d1c0e8fc87030d7a1b0487e4703a20e1b1c87f46d386d60a9c2e4827c8d1f4694ad785c88d0f2d0c50f88bb160919c61c6868e8cd319a40b08387161a2c0c4ae8b108cd328a450e8a248bb709ec8bb91750c3e0dca2cfc6612895109e110839529190fde78e90d5090a43aa1a3cdbd04f50236113922a80571f8c163802b011a0d1c1fb82a300b2126c19a8517071a137461b8c5d18da210438e844b10de572433488c487ef0e349a9434780b21f8c163802b011a126c19a8347075615b422588c52262145c1c6962707fa2a3c67288f314310eae561843115f90d1e9c6808c845b0ff453f408d80b216840468347045a30bc1d5422d868e023402c84dd0b4208b41d5c7f71fe108b619382a30afe0e343d194630e2e268c9b5866b0cfa3acca3382d9022a31b41d58e2324de0054116805316590eae0e381c90042518422c859f0bb50d1e04680590a2e13742d081370ea2109c1a387f707ee15b4b138ac502561c8c7dd434789ba04dc02c8c2f068e0eaa213cac108622bea1d5c517075610c4b13856f14110eae5628a8f05161a1a1a3cd1108fe518a046c0590a2e0e341de84270ada112c4629131011a0a8c1938c55068e339450a82a3071a23141938c5500b20ef4898834700b23394151838d118a0c9c62a856d11590d1e8f88834811b15b422588c9113e2314898883f00b2145c26e85a1026e19c46728347142a1e049a392d110f23f7424a866b020e02743738cd307c629d40468ada868f0164672856d0896231c40788c52262230c4398517018a1b4c1478347141222cc534434787561c8c9858769068e1b1c3d946d380b2031467284dd026e15b422588c50a2e16843438a090f0222cc24a8ced14d11a1e09591aa8ce315b422588c5226219c41fe8a8a8ce315b422588c7101e2314898851723e219c453f8a0302561c8c9a39549235519c62b687c70895109e1de83b500b2145c1c684dd0b422be41fb82a3064e109c06294351dca324c3389609134a31b494480691fb626ac0cc91eb051e29da338c7470e861c0a213c3bd151a0a2c8f88a17164a231446491311022127c35186d287ef137409b8ac3025646ac145828f151a29dc0628333033245646c68f8709a64b920a8d15d02f102461cb91b0811b01e431a842680570b1c3f1802b00b205c40468aef01222a1c062838d142222cc2b78151066a23cc48c8cad271a2bc20a8ca71051e2bb4290962715e20ed40a88327157a06dc1ec9237204505465388aed0c660a3c1c6904f11ae165c8f38dc7157902460468bff15dd02361c68171142215bc24d8cdf2c4e0234578956f150d02360b88a110ade589c57887e910e21f0a015c7e3058e00ac45f8091093605440b8808d144e0d460488a1906a20fce1f18a4086a315fc4f28e0c82a30234048886f0a3e0f8c56e408da6ee2102015c7e3058e208441d88af012205c4420802b0b1e02341f18993093e589c4db8a8f15f619ac062913b174629e2046caf90a4221ba015c821107622bc048817110820e341da859d096615fc1f983e31326127c2d488c5107e44c440f92d110f23f74083809d0dce3acc015808d151500ae24f85a9118a44c47ee86e7107e4b440838eb310f20274464889f119e0ed41c6835100560236a1a88f307b213ba015d1311fba1ba4373883f25a2041c75993470ce219b443c802b02120e2c3ce8151071a250c5418a7f14c618c4213842507560ccc03983f718aa220414d8809011a220a1f9c4b30b3a0ed43d2817110820e3457c8a8d018a50d42c786a3093e448c8e58351118623142278a77232220fc2468333033244ec8ac83f310660f6c97286871ace134c28348b38666205a457c09102e2210450a8a03142e1484456c0c5093e2e8c8918a01118a0ccc89d91312c3a363241dc82102e2210404888ad051608bc5e886a3093e448c57c88c5119244c440886d38da618c41f1883a915b2ffc50b4821915a02442c2882102e230bc24f8a032c3e2a3a456c09107c6518c4c988718cd61ef2437d62715f921961fe8a7690bf3b9c28448418ada15bc50b483b950622ec56e483594060ff450b47f185220a2c54042c795221fc43f1938d1546128c24d8aa10ada0e340b88a050afe448c46282c713ca2a6c2188a9290070b1c46247f18fc62a7c25185212c7214840b88a050fe22a845e88a7b071a231446488f3113e0ccc5328633093e0f8caf48a968fe305c4502856f0a420ef455185912862169454988c5107e30bc38b8a7b1d661f961c3960e837b06f471147e380b247c4962449b8b0a126a3f0c28b198d17562ea949686a70ebc1a947bd893e1a8c14595108f0315fc41f913125a221e47ee9347020e0274373866b191212023b3c1a12af1158e2b193648e5f231428f85a48e5315bc6ad471f8ada523c66146a586fa1a9238ac22324551c0e699817e8df70df44ac46a58ade1a9237bc3f508491ad62b6856f147d1a962c7849f12a519ce38893d08ccf16341d2837f0ada199a32ac1c1076e0cc439d8d1b2a7e508ca1095150b92036406d81010c8627ec01045f78b3a14ac6cd87390d5635cc00940b78b064d6c75580b7126116261b9827c8b031a942e5917e8a2319ac70944eba3ba0fb44af413d8022003409e445380c6474c05344519d0e55b420b8e7c87f3) (q (ReplayFast.packedGroup 6 0x272c3dcc171142d1e16646940e8a2b272c28a8a148ed7186c190476781ca22e23a0c7bf15011cbe1d3962c8e470314344839d22d51c56568906115f11b863c78fd88da72a84a028a98848315fc05980c5122a30ac40f824d096e09049d791cc8d4f54d435487f48d4b33d480d45538f4a0eec2138e090aa63974335868510d2014c8a3469b87761b4a0e8c5f503a119be2bf866e8b2f0edca0e40f5871a165a063c0f5018d1a3e06d88c08b9f173c4334427817a109a015c2b1005502e605c871488d30e6c2c1816e819709e4065443d8f461ee2063c36b0dc102b60ab80c6815710f42344003815a000c055468785120012073c0e7246519c637893f68cd319a475b823b1d5919a68028d5120e5193e2c68aca8c770e9c55045f197a22be22edcbd1156516d655a8cad058d0f2e1d783ca8b3f1fc424b45658d4a0b1a2b1c3b9064914f67d090e909c6432a29dd2c9120d126e1fe8bfa88832dac5bd44318ed619ac327413d827a56ec8d780ce877b15942b143ab875a1d4a1a8c66b00a611ea1a3c3a515850bfe31d879685cb534436642c3897e11ea137c063288d07460fe886e83433e0483c84e5211905463d283bb1c120e540628151286a259a0a8c39504420314059842704ae360c0e88020811b1684158802b011a01640a8839504420ecc01c80c5286a37f2046c05923e216840bc82b1005602340d083b305fd06861c681a1011a210416182e504de2a1c5018a8d1006112a137d5b7108209bc5778a170896231461b883f0fc90b9616182a3011a0cd41c682b100561cfc27f82e50e2236d2172c73f05460cd41c695870a56476a161c1a110820b0cadb82e504de2a1c53f8431151d09be1fe826f1222229422583e315ad0b961d58aee85870684420808d058616441728a03151a15fc1f184b30a56207c3978a8285cb164404681a10ce6041c24f88410b4e32ec4628a17107e569a161c1a1108202341a88afc834301648f8808d09364b12046c08d00b1045609b8ed4811b0234158802b0b4247c40bc867107c6194408a956707de322c0f893410f6d0456158802b011a16848f881790ce20f8c32881150a7241e488281a11d2203c436590ea834341e40f98a6d083614f486a4115856200ac04685a123e205e433883e303420ecc465811501ca03c4919822905ca0b0a08ac2b1005602342d091f102f20ecc08a95390d520b961f68ddc822b0ac401583e3011a16848f881790ce2232c08a80e90587194424f906f21e61b0436390fb230243e208ac2b100560f8c04685a123e205e4338865103420ecc465849f0b520b0c17288c5262a41e4748910507da322c89890d5022a106c34342e58ca216a446188c5107e0b94006834725b607c21a3d12f11a10b9632882b100564f241728c8b03e10b9646588430cd2041c2678c8b2ac90b0e2d488c3225e220446841a9918a44c441a41a1876e0e3419383da832f129c35341159c6e04548f39104822b07bc0f9900705ca3a42046d1f10b423244158802b02f2023408a81a105460f641d9838d0352070427f853b1aaa1d9c0cb823381b61e120d4c2a307660e340599593123a1f4c3a1874727c202ec1f38021035235720d0c5a1056200ac8f88179011a0a8c1ec83b30fee16d40e084ff0d3614ea08ac2a307b20ecc1c680b3022a379c63a88ed0d521c8c691408d8b4247c40bc82b10056068404683e32ae902361ec83b3071a324408a83ed08821d0404640b3844e036422c80b30135074606d82c2834347c4158802b0b4205e41c683b307b217c409b8ed5068e0744119868f035206840e1827910e108ce3758e1107de00820e8c3ed0b4247c40bc82b100560e341d983d90be204dc1a383bd0d1e1bac1f185390ca208cc6da83ef0da626040e88f9e846704dc76a82b1005616848f88179076615fc38285db2b12039407580f1119a167c11945db8b1e210c2d288c5226221921a3ced519221fdca318717068e19ac2da946705b60b6402982d1044e008406d85db118117c62d091f102f20f64158802b07660e342bf8c910966045447685f1011a1d042e781a90ece06843e3836d0386365c22c8d4c8e8323b40cfc3e30c91023647683b3071a067c3a080e500fa03ac0dc808d1b2e00844bb87c68be30ac401585a123e205e41c683b307b204541f6844191da220cabb88d6822b32443fb94630e2e19ac33e8053068e16d4a3382db06ee0454113802101b601f40e194d8868f518c335805313460dac16180d901b611020d0c1a1041e08342f880e5068d2476151838d136923ce94494068e830e341dd819f19b608540e181b90e820a9c7cf85c90dd51d0647683bb1aba0ddc3a08273284d220e1dd87d30e82220a476c6ab0e8a509a475ce4703e63e2246bc5c9284d21964328a6291a3303c53c47b79b561edcad948cda65e09fc0e8837285070a8c141802705b1119e33a84668f6f1edc6d548c180fa070c037487190e2008245ad0eb1f46138c86648b3a3662072457c415219d22b62a693c491070dcc6b643ff87fe41e20f8c1f11c3e4b2a0f8d07f03e239b2440d2c31c4254c483f4871817602320cfc081033d21be13f827b0c2a0dca41dcce31cf50d1e3cd8209068d20ce83794571e010ffe1ff8e90904300d49b0480984520a023f1cf9d09d243123e3c36b0ece0dca3cece012ab51d4631f864502fd) (ReplayFast.packedGroup 6 0x2294aeb8a1482cf035c1d780ab1bda23fa0a4ca0b1b6e12f2089c3cb155102fe0b8802b02262a9c05580bf0b69044e06b85910156044c0b88059214e127c48f88a50b52147c142411386f237b4a2240d7805601640558ab50b1e035c57e856d0226286425e883f07c6231452085a4822702ac06b8afd0b1e01640b88ad307e61cba06bc0ab0b1e00ac55a8149143215bc0898c6501ad0526055802b156a05c41cf8ad31bda239c1bc8bbf0522127c4468eef10222c2457d4113805602ac55a8ad311ce27e2071c56d0b22119206bd52b15f502ae046814901ae1244071805901ae05240b386b5022602ac2d08ab306fe281c89188c5119e205412089d1236e299c55286550e9e324a0b3c14901c6035c02c80cb0921052607180590e46063c08980d715623a7453e411381ae02ac55340e381ae0b1c071802b02261c7c559411381ae038c01581131562159415e8a068227035c163897901c7035c055802b154d035e071811302ce016406b82b1002605240d480cb17a22a1a0d4c58f0ada3284b1095cc8293035c0b3858f022615b40a485170cce112c39788c5119e44c440a822d0792125c32a826881970eec2c380c30736276462f889b044245ac75593a704f6032c9ed416780b2035c15e801315de044c06b82bd1602233c40a93d92b9a2744561863b0caa29da0a6c16706ed05262b6858d06f2016428b844b1afa0334b1688c5020e0d3c4359131056e54343d9411381ae016408980138e7216740aa87a50966472c295850708ae11646b9801303ae187cab991b08227044c0558149029a2f445ba414d815615b422588c522620ff45404149822602ac3278acb0156016406183850736161c4ec856d02aa145c22588c3118a23248c89131113e1ecc335916b152a19ac02c80ab0f4a127c35183e3098e134456383f5091a1094227862b0d8e159c83c87d70e05044e06b82bd0b09035e0d480590292044c06b826d0e462a2c14b814d079109b64ba95cd029b222441f84bd1429044e0d480d700b20e7c06191b1029205344d181550f4a044c545849f15da0a5c2ce91cb0792115c22c888f0e4e075c452855f1ae5044e0898a8a829b0de408386891a2e313c373897504aa57340c587c88293035c2d34113852e567c58040d78b4202ac0bc81a9073e01648d880d702920de40898107134603240a680b31d56008424f839f0a42016477789d50b520e9423188c71aee09b20a6c0ab0b3e13c20a4cc3900b1035e0d4839f00b246c408981071346032406181550a4202ac3d2849f0b52231c41c8149029a048403880d7159616748e5845708b21c9c0108d7308e63984269840305c2314a06bc39f00b246c408385210156127c2d488c71072052409088c91022044c4d180c901ae30e428a8a9501663aac13680208a2b1a8c3f88bbb050b0f8c563426d84da073414289f10ac506a628a81a9015616842ed85a70be20e943a78ac08be301642c7962d07c6264a2edc51503520e1407180590b4e1aac2f8856d0bb517c62b688c522621ecc33585f119de2a2a355c56d12ea0f1444788a50bb7112c57645a781562b3a28ac51503532be42c280e3035201641bc8587093e3bbc4ea83a5052e2b0c54685a393b23aac6ca41a98b0a2a841bc81a88b0b02ac56845158ada1484a078991122106a61d3887c81c74b14055c0ab00b205c40d4838f02a255bc28a86b51566038c48a8a0683d70314110838f04a205440f54515835202ac02c80c504420e3c12b866b0a2a15b41c28c588a2b01640b881a92ade176a251c3b502361aac2d141a982e2023428a8a0700b206a4451859d0a2a023455680ab00b206a41c987e9031e1f0c28a858512de19f40468517164a231c40784a3156114560d48059114616740b8812b14220164055818f02561fa41c987c30cfa16144b781710a2e58e4463880f142a128e37387e90eca1c74aea86ab030506a625188bf035214542d3808d17a22d922d3c1a902e2023428a86b50896231489883fd14f914562d381a98a2a15b44e2912302e206a2251c49f094602340b886e30e52575c462913107fa1bdc5154729811a2f445b446f7811a575c4629131117629f2371c4a30b4f023455942e58c620b945dd44a3893e05c428a856d0b1e169c92684a28bb704ac50b44a38f0a32ec51744918bb629f208dc221071e461ca1a86e2815702ac1c987e902360b1c02c802b114621343e1859d0cd62ab428b87bd14f9046e25180ab1146167408d8171142202ac0b884a30fd20e4c3e1866b109a046c28b8a050f7a280a08dc0ab2a5602ac25189cb1146162c2ce8c6515d902ae015817102360b1c50380ab117e2acc55684a3164a2314898934707fa19ac53e95ef03d7334415040ab82e21ad45598ab109461bdc55685210b3a0e2c3d2858f093e2f4489186a303d6320caf38a7d118623144648a670cd61b9c1c780c5232220442bf83e3096657bc12b943529ca2aa4685881f033a0dac6a686311776229c6b384b9089e509c24880ab247a486c47b46f78b42137428b8b25156223144648781113e12542538aa90c621bda08dc17102361ca43dc88bf14211ee6394851502e2127c3c28a148e53271428ac7b902571ca425e411b8f8e15b422581711396145450288c52262230c43987ed139620d4668815f14022824095811a8a2b1f1c0b885148f8f))) (q (ReplayFast.packedGroup 6 0x21d47ff44f3877217249fc446b88d613ca015c02b1bc10d2e015834a82bb00ac0ae45a7805653a206ac02b01a90e060158380857700ac15d4075805601d2054c02b015116960158cb68b4700aca2a45a1805654ca2c8c02b1701163e015932a8b1b00ac6ab458580562f922b7c02b16bd15b60158a9c8ad700ac5d845658056306a2b1c02b1815149601585248ac300ac5de455f80562fa229bc02b170d14d60158aea8a4300ac5fb451f805625aa28bc02b15b114560158a1289eb00ac57144f180562afa276c02b155d139e0158af289a700ac5f944bd80562d9a252c02b1799127e0158bd2893700ac5e1449780562f6a248c02b17b911d60158bde88e700ac5b8446580562e3a231c02b151111660158b76889f00ac5c6444b80562d2a220c02b165110c60158b1e884b00ac5854403805629ca1fec02b16650fce0158b3a87ab00ac5aa43cb805629221d7c02b14bd0e7e0158a50872700ac51e4379805629721b0c02b16ad0d560158a2286a700ac5a3434f80562ea21a4c02b17390b960158af485c300ac57b42c780563032126c02b1721067619b8cc0810b2e94074824d010e0d240e094fb05c2093404282bd1bde0e6c1c78361286a08845d28d29076e0b1c0ce820702f20b943fc834f135222ca1a7c53108990b961728178810b066c04282c6869309340e08349033602141064349876e070417094fb057a0d6c18e9271049a37bc5d283491be61c3406c8d231dbd0d260e08712849b0b841a4824d1be60fc2126c2e129f60af45d281c1069e0934480434f85c2470412a42e58d5217241ab82e518510d26a7d82e1033609540e088950bde13d2163c2c704a90bfe92d899f15f50b962d985b124d63972170c0e117490b1e44a85ef04210af6110951322d50ade007800d084e0372142d24b22b109b63a28d8084d3026c04142458bde2252120c7a70f5205fa116cf691ede079c72341a98a6e12ac49241678fd6059c0d440598af601620d4c3bb0999059e3999418829317d4a4c412b9aa61942089c35925c103ee60f823904763a9a071c02b275a2bda064c6150b2d02fe05f8c8f216102fe37388d5191e42ca055c02b048902360158acc80b31fbc349403b805620ac5b8402b811a00ec02c80ab005602fc064859101c62acc07d89b7094a0f8c55440fb8cd619dc0988a7c81c702ac064802b017e00ec2b780590e4629f424f869f224656b446288c9154a20fc40894ed15620f8c1728aa8819302ac07140bf815600ec071856f2c5e2a9a01dc03b140e02ae09580c9017e147c07d83850ada016401d802b015616440a4849f17a258bc6418a2d0226290a0a4c3e300b102ae02c803b01560f8c52641138cd604c207dc03b142d032607d952b025602fc01d8521142902fe0648591017e032408980fb0b22016401d802b142e21041c283d50b4a19ac4629131106a04c606291868227032407d83932a56016401d8a15093e1a7c2d488c9118e204440783e3141a18c421886cc81f700ec96240c9939202ac01d8a18817f15bc92685a4807702ac1aa808d0076032428f802b017e03ec09881670ada0ea40a493cb0225059e1f18bc6829300ac0558355011a00ec064851f018602cc2c389d91d56075c0cb8aa882631c8c5d3811387c62d8207dc3e31791032606480fb026202fc01d808d14fa158455940c981f604c40558355018600ac01d808d019219ac089856d156504c607d802b011a00ec05f8ba701560d543918a7c822702fc01d808d17fa2314898856b156503ee01d808d01c702ac55a40bf811a05c4553803b8076038c01580ab06aa00ec05f858715fa15b44e783e3151e163c52085a31ade58b205fc03b077e02ac1aa80bf07c6127c07180ab151e290414b95a081c724a4a63403b82e200ea05bc3d91fb100ee01d8385022616440558355016e147c07183e317a22dca071c0ab06aa030c01580c90cd6127c64140b7822600ec0718385029215b43d5859101560d5401585a507aa230c462866b225e44c43d886e70186127c0b380b7019232ec22040b78b4202ac3fe85870b4606a4295951d016e1cfc3c98331026203ec28641a989362dd20b3c03b0226164405583550b0e00acade89410b462a020a4c0ab06aa00ac06181a907aa19ac33b8b7901930e6c8b5403b8192059c56880ab06aa030c089808d00560e7c391803b15960f8c24f81490a56480c3358475000a2adc5408ac7075a31a428f8cdc829302ac1aa80c3069216843ff833d03522fd463f40c982ce02ac1aa802b02922b4406180b3073e03244d183490e12480c0eb867d04623bcc0bf8acb0a56348c2019310829302ac1aa85a10ffe052456841a981560d54290851f07c62fba0b3c1132bca2adc28b80ab06aa161c046802b02ce02cc06185a315a200ec1a4810703ae13b453583e3158e129403c91ef0b51059e08980ab06aa16843ff8715029331fc1cf84d92361044e05584e681af14d417f40bf815616844b4402b8156016401582c71546164405f8a050ade12f441f88c50b4a0f8c51940bf815600ac5518591058e05c454a8379288a02ac6f6402b8056016406b80bf0ada05241f18112817f02fc06b8591005605245038ab30ade059c37d8aa682cf54ac1a98ab0829302fc06b859102ce05241bc895882cf02fc06b83af015637b40b389330ade210448f849f2a56) (q (ReplayFast.packedGroup 6 0xd41ec82aa856b043c92d86fb089d0aae141815b0f5600d4196832f023a581c15582890566125caa2844e85671eac92d84bd052a19dca05954121090aae110838f076e035c4818ca9006a1e94b03898d0b9203846c14035823a05dc276817700ea00d42cb897b023a0a0c155810f12f60acca558847122622ec23142b387aa119414a950b2bf10aae0bb8075039e073408e83b724be08841c7890301d20394070811b1b4645ac128866b004e00fc08789f70b8e2d4c24c8562850705dc0b88514806b0edc01a817707b60d6c18e81c10506100a07dc0fb1d610a0e01a89a7023a05dc63d8463291613b20d5c677092100d615580d707ae00d207bc0f7161e2d2207bc6770cea2c1a06bc3b7276100d60bb8075055605c408e80d7002206ac14186910566070416b80f70b22414485681ef03e63f8c01a8e7681ef0b5c348843301ee11542c88fe32172063415a846516a6280a159c17700ea04741db8171055609ec07282b30d220b5c73a84550b2240aa16bc3d5084a0d5466b8352855709cc0ed428381ae004405d81ab023a0a0c63d883102e2047401b817700ea03cc253828916b619443f6911685130f5421283552a8a1102141c0d7002206ac0bb807501d2499c33741ab82ee01d411081af22d6360c251889481af0edc0b8811d05060dac15582a9023e008472e80b304f626bc418828901ae06bc6d140d782ee01d40d584330d220bdc075808905ae026c22d80d685ef1a442c8864e85af03ac16b40d788ca280c92d80d7089d0b5e4018355021e03ec3b7428982ee01d44c292c705ee094c16b80eb0112026c2ab82888867124425e84a507250a260bb8075258e0b5c07580f10b2242b48288e610ece07bc365828908490b5e5ad864f07aa109433d8352850706e40bb8075076e05c408e831d063e070413c82730d2a0ddc6548027137213b436b86e7130a0a0c0758b5b06aa043c41a42838dce0bdc21984651406520425e411d876e0e34151832702e23fc40bb807505ae041c33289a509fe073408e827305061b9c99380f7106a2d6c07583e725d632a438c923c823b19944d281cf023a5822332c66506321d5433282d702ee01d47f88327071a1f4c13982830eda1fda141c1cd05460b64a2c82828ccb0b5c0bb80751fe20c9c151838d076e4b0407e874b0fa6206477491d505b209ec33287f70c0208c240cc7d300ea1cfc3fb474b85460c9c16b811d0c3a1d2c9f0926e85af0c9c1c68c35076e206416b861d0c4a09fc072861710710b5e1c682a310320c9c16d86db27120b5c1db8d5d06e620ac11994c490730a8c3a58625258208544794819871a0c9c7ed82d7134a58240e681cf28c22cb4139811d85460c9c9f0838d076e2064151832727c20edc375926f023a348a41ac3d51c0a0d523aac2a3064e4f841c683b70dd6388c0e7882b1daa1d52415c2a3076e206616b8fdb05b64e24a3087051ab9200e07580fb2bf11ffe1db88a88feb1fd40a281411c611fd674d81431c5d1fc63f883f08637413418d8f388fe3010489a471f8e3e352435d86bf22251fa67c0907902823cfa3f2cfdf1ec2050c72a47b3a11e3e0c0a18e6e85cf19dc17387b28e0f1c1c81146838d0626ca37bc7fd0b4e1acc37b4437872a095421b82508faf19d459f47c9865234f2252ccd709491f1e49f93468f873ec4749813f1eb11ef693687bd216e1b1485747bda4da1ef435f90ac8f7b1aec93646ff9f0a39c40a19096854f0e5415386ff05b11ee633184808f631eb42098e8a8f5b11443d4841d08223a023d4c421083e22ba3d3c357063913362dc84cc8f131a8c2b6445188a255b42118419218d10e621c92388ec70e543b142df85be0a8c1a0478592c6424a3c0c3b90f111d9627084e31f5d1d165658acf14622b4a358c6b115c11cce33a900f18951cbe2fe887a8d3f1a7c5db4729a50a4004b11471fa232445436290fa8e2b1a7c3518b9e86e30dc44b24713844602c404d845b1b7d1c362bb859b06221ce45978d73167a1542277c10716a51336277835709991c0e1d48ffc8dc71c4489a43f387e60a6414a84588adf1b8c22c82910add1bee33b8b528def4224371856f049a182c22c46e385160a5c1a446cda10a54ec83f46b5840621ba2cac2992a3514ee29d88ba891312242ca86ab80ea11922cac855151912262448a0302e6118a244c48906fe2a1c2ca895914f61aac1338a628d57118c2ca82a30aea37bca9084ff1506048438e851b27be246448d88b10a6615dc6b8881e89132a1c53f837f091230f2349c37905720e4a33ec44f031a125a338c8e9268d199e2e593fa8c9f3e2c7a3813f1ced190e7238f87028a3ca21fec047009a3c3a1b7cd85150a19dc57342d786de009c16b43aba1061eb21b0c36106a60eac1fe44a380ea05c409882e50a2a19ac2ba84a3129e300c27644a384420e3c0628251031605c428a807505ca0e2c098866b09ce4d1c486886d0c861fdc0a884a309da19c4278464384420e3c0628251286a04c403a83b307b60b040b886398a2a13b4172925b09cd17c63cb8ef30c8618e22edc0c5102d0fce1f982970849170603a88008b6b0e541bb8d9713fe02f40ca45b38cea2d4a2d4cc731b321b0c365910e83c70b9428a8c4b09e906561ad927e81970544065414f883200a40f185c10bda32c40a7881b103246fc44881951936) (ReplayFast.packedGroup 6 0x9c41bb83a104aa11ec2fc868b0aee197c6a242c98d96444a0b4c3071ec60cfc0ba844d06ba4bc427e850106f205a41f2847d08f60c1c1ae85050a0201a498291a31ec646848cf81330592161c6a2816f08ae0f4c1cb817f067a12e42a08783262e1c7a164c2c90a810d76945892282db1174331880882d34bc47b1833f02ea11342808379060e01a48d1816907264684099807502e205b4079816b1a8a11bc238835c82db4c5c13a827106ee05b46a280ad0cbe0d721c9cf63067e05d42268379060e01a48d1839301e637fc164c27105910e4e7b1833f02ea11341bc830700d2468c01e830700d24684099801b019e0884164435d8ffa1c7a164c17907a6560c1bb4175867e3d8c164817485eb58041f84175a54205d4183806925e206d4090835d0e3a140c28b8ab905ea21dc44585770b7a0f64b1e8ac682eb0c1c0348379260a07e40b492f1251604cc1ae801b0a06145c50681750afa16f43bb833d29ae18321bcc33f25e23d8c183806928ba189c312813106bb04cc08185070b32145a19fd2f11ec60c1c03481ff11f24ee49ce835d162a152c2ac859925324a2c8cf9293067e0de45be834086f301d41d98e0907c6520c1ec871e867f01d42e985cb067e0f8c26d87830d161c7a1aec4b325e105a6978830700d216741ae826d1c0e05a21aec59d00d2217c081813285df0fa417742c9a54204c20b4c169060e01a497883bb06ba1e94945919f0266006c0ab810306f209c46cb955b059244d40bc43798f4a0eec7048157003616741bc81790122556c079822902d602b21bcc59d0f4a03cc0b9847d019d0d762ce8307076a0ccc69d826d273905a697881690b3a0c1c1da8d3b0f4a01a41ec83d3282e1f7c13986a926fe1c9c1bb928b12b505a69788307067a16743d28069234204cc0ab810310be0eec1ef8d9b02f24c5c139816901e50a7e1dd93e282a717f40c291e108ae0fc2092d05921421b2c85a410b824a0a7c08584b102a506f615183b103790bc685382e0853b4ea408942198e420eb43cf829d225e21cc2a385c30f960bc42b6821928250bbe3e995770b910b5e1c682ee858f1b6432b872d0bd10a9e0cc82a682a31e9421383bb02a2154c7048e5d23321aa426082c7142e05442a983bb084e1e947048e5d23321aa426082c7141e05442a983bb084e1e947048e5d23321aa42608395056a05dc16382bd013a0b5c505430f8aee159a16bc57108ce2214a0242c7856a05dc21387a50776382472e82210aa605441ca87130566035c8cc82bd013a0b1c5688ae7068e24da163c2b502ee109c3d283bb1c123974110855302a20e5438982b301ae466415e809d0aea0b1c5648f052b710b1e0a883950aa60eec21387a51c1239748cc87d705790ad621387a50776382472e855302a20e548cc82bd013a1aa426082b505ca13d46cf8732856b109c3d283bb1c1239742a9815123321aa426085148567240c2da425b87161be41e1423386fe0e2422c403b807615820f7c3bb0b9216220d5c57f09a504c622887ad0f521ec473f403582ee00d2095c27b07ba09fa08ec2411ab9046e1c78ee4806b05c408d812b0502047401a83af08ea043c5a9866b0cea04c41634035835624646d78034835704ac1c782210766035c4818ca9050200d408e913103560e4c1c294f3073e04c43358d150f5e1cf4378837883570e3c48a8280825704ac201811d025606ac19780350ef208cc82c90b503e607bc73d92d51fd108ce08e8035025606ac3bc873f19162d6c07280f1015622e20d5c12b0502047412d8281023a0ad4276411b82560a0403a80350e3a047439d81ab02e2046c4d382890466416208dc075035600d4184811b02e21d1c095811d061201d414482b325aa0b5c3db425b80ea0a243498a0284670a5450184bd089e4584378863321ed06ae01a87d50fa61d2439d87a502560a0408e83b302e20f5c1ec81ab04b608848bd93db04660c3a12dcc7b02e201d414483d916b603c43b3825b0cfa18cc17bd04f0d8642ba0d5c0750c064a5c2fa85ef297e0a240d59051216e57cc07882ab8d86426a0d5c283055606ac25e42ab8de2496c4c58a02850719dc227412b865a0aac095828285570cb40e0811d07660f6c4d3835d0cf220c2141c32d038201d401a811d02361fdc3b98c7b041d04ae0e080350766346c4b9874702561bcc6aa87d301ca09f410a820d0bea0dca095c1c11a360d7441884f3193e0394322812a850301d4172411b806a0ecc1c782211ab245ec070861d230e360c08d8894806b05dc03a803505c907c683d86bb20f9073e92d8aa8835b15ec03a403585560a0c01a811d065a0cbc3d587f7039e056c1448281035a073413982f7086631ec0f84433806e0f8c0444355821e13b217bc15b0f5610cc2c88c0685af0cb419792f483e30cbc0ad87ab065a0a243fb81f123ce17bc0558fd920261af480841ad835a09fc07282b3910211540f0c7072552078435b41ada57645d40d687b6850304740ad87ab065a073c144832f0fee0edc140827d25760b5a140c11d02b61eac19681cf05120cbc3fb83d305024cbc8ba82f7056606b433e8d2c85030f4c11980e50602362462d81ed131d073e19787ab0fee0cb41db8221071e035c481840305ee0a0413e80e1039e0c046c1824085ef0edc95d917505ae073c120830085af09ec07288808557))))) (q (q (q (ReplayFast.packedGroup 6 0x45c0ba813110ae178c73a8a7507ba427a0bac61b0c2a09fc6f6834c822f1d4410b405b8d7a0d32020c041056e0104a31866b00a601d400e8c2f0e2e232c6eb839d0b62016c16d89cd2a9a44d415281371cba1bfc359811680b71e8c2638e57012e10f2020c04101c20e7403a82a100b600746eb817304a2088411186b301ba029c00b86ff023e553408bc6c30699016e05e811680830e7402080bd0335010607081ad003a110402086890e460f8c9a480cd1b82029c0ba4041803a01d41ce83d307d201043808d390c7e04c410a945d10ad01061ce807507a606b46eb801d0f8a1f0433f85b10082136c89a954d096e12d48ea8e5d0ea2171c35983dc803b11040d68075073a007402d87c1003e069c07985b101a209241a181810337066c08bd1c7022d060600e801f1a2e06b41ce87c50f8201d40d385b1088203cc06882490082136c25b913523aa12d402d83430fce1a141f88e5d03021acc6f681cb0566309c3658fad1eae050487f42b39d1e39040a08e4e808319ac029807502e6010408f84c7003610f2124c1ad073a1f1433580531a2e1e8c12482cb04a2389c72b4249835a0e743e2866b00a601d402d8d4706821d8c16091350606072c0d6839d0f8a19ac02980750f821f9c02d8d170f461cc419487630d660924160830107460acc38a8a6b0e8a07cc0f48e5e85670a641488b1b0ea62c8a0d3c01d003e06b41ce87c50cd6014c342867f0f8201d402d8d1708821e8c0588471100a03842d8843d1cae12dc25a81af02fe1004098861b0ea228dc1a1834105fa17ea00fc1ad073a1f042dc8074803b133c2fe801d018a02f426c83f1098a1c5c380844d08820d0c19e81810262069c0fc82b3035e01ac00f42b3a4d20aa418182b2834f0e74108943900da0bec0d3444d82ee01d2159c18102620844035824728c225b20c0c39d040e1d4433f91a6803f031405e80751bae11040e5817701c20d0c19e892724d21acc0d781c7146e4cd4a29824f0b51007603a8441073a03cc0bb844d04a2060412b8c63003a06640fc84d90cfe1ed42078207067a060c4d481310c3e019ca7d80dd003604d400f8983028a0504728401f83960acc227801f08a21b0c886401f9c6a3c9400f8f2c88a3050c721444f9ea23cac0a18e3e889b01d40bb80f3035a11041108223044a045c06e8067026211343da8255040e0072226c39d231e21348de87170e021d441a14441a7a601d2219cf751f3a1b0c7d443e58942033217bc3e505ee1c2a1f2c43307ca412a219c6cb0d8242721fac2090ca10f9635f905287bb1b0c36590ae87a746f439783f0878f04dc2d18f76875f04dc2d18f78874b215c40e827a85770fd4066412d875e04b427341eb806a0f1a096c4ed117e077c1da87a500ea0f4c01a87370b4604dc1d293051a9e005c15d838f044207ac8cc812d0542094a096c12d1a62225215dc1df287e077c15d8463052a3d7a1d2c8bf07a600d409b85a303be05c403a83a50576118c28a8295021e3d7c4858f26874b35640f580e107490f4e45f81df076a0f1c2d18137246e15b41478f67036e13c21e3d28112e621449b943af876a48fc27343a584420ecc1c79187006a0af46ce8d6c873f36841cf8ea904723b0a1cfc23704763fba03cc079019904c6226813101990e6623d91bc86bb0f441eb8376831f03ec23141758f661bfc20884151ce505b62bf8575071620fc898881f02c64d1c2ae8510819b05b40668ac682db05dc28b4129826e14e41a58faa822712cc99440cd8a2e05cc0ba8ad502da044c28b84a91bae1f9c42680cd077e149c3948a971506167c09480d1106505d65068175184a2a0a0bac113073a117c28b816d17c60d946314113819a2b740899405122620546618a9682272b541ae8a4b141a145c254857902da166c0668175074e0a441e38889107e44c456e8575188e21e49a38a83013a19ac24088ad022657bca1a8457103e180429984cc82eb033454b416d82ea2b7a094c3a7166a33143f040cd82ea2b7c06685170b360eec14b816d15ba1f9c2bd8baf07321f7c5068aa90e3a309456a818f09522b6c6eb85130efa17443738129157105b628b835d141a311c1d2816c819b05d456f851702e60eec28b80cd17c62a0a066c0cd11122b74506837d0a2e46dc0b6c16d1571033656e83bb0f4a2a0c0a8822122625014435883f15aa0334554439386521c920bac17506f30df48b4417582ea145a1aec1730a2d0b1e1d4837f133631844e087cd0e060b1ca22433f8b7e408a179c54d2be90ace3fa8e9e839f04dc944805d066202220bac173141903361bf94ab141a05546be839b019a041c1bb8251053654920b6c00102e628341798a8302ea24644448cc313a22a5c53683b704422e9406b80d9056651ac0e7816d15bd05d60b98a0d05e62a0c2ba837f107e44c461594ab02c221e4a028fdd268e2aa4083809d15aa1b9c33582a31df61f241ca81a50aee50d425481131de212049a58ee5065629b42a78267099a2b7a0b6c48715b505a60ba837902d20fa41204169860e3d8c19f8175089a0d7497884fd0a0201a41bc930503f2468c0b4928b2342467c099801b02e605dc0b6833d072603cc13a8271128a365a1c9c47d019e0e7c66c416d82ee006c0fc8337072603cc23e80cf073e2c640b685771a890e7e23891e122690e4e619827501c2) (q (ReplayFast.packedGroup 6 0x1aa406c85f680270a040c0837f00560594276856d0522266c4848515111244c4009940509e9060645f808c82cb4ddc45f816502f105ae94f84b31b49059639c87eb0a5e278c39c87eb0a5e1b8c3cc81a9062218541ef833725cd058e6c791d6827b14bc386411b83b600bc18e835b1b5904562fa8db0820701d4172810308060ccc0b88515102e176c04e89bd09e9040e03a82e5020618cc3ac81df056a15b4147811509e206dc08d86a5078d046e88486510236407433a83e309e9046e95c8789203d045619380f5209d040e27387ed0259040628a846305ca22ec486886d1222204c08084ed071a243c4318035064e0a8c2b6897f031627f416b410185ca15d4231838909ce0ac437882b9021e058c15f8c110806027411b818b09e20cb461d818e819f168428a838b0aea139c27882e109da224c10c8906816b23d427184e11efd02563b28fa509d2440a049c61713d501467b888f509ca418a021cf99219e139486b40418086009c036862712460144950805703f210a402080931dce03cc04a824713be030412581af13ee0aa418f958302f2142c2064095820202d4013804312464a8421480410c4e015c07980931dce31ec04a8171165a08ac0674095812631ec0218041004e4a8421489230c4e015c0798ee700da215c2598103004202bc04a8181061e05e2081c12f1da90406013804312464a8421480410c4e015c07980931dce01b44fa80c3018a02ec23f8c7b017e3bac596810109761032080c18108f902d60218923254210a402086010c4e015c07980931dce10ac028817f03f202d463d95771dc6077418a8103022d02d625a8027048e277c125892f13ee136408b40938082010c49192a1085210ac02881f90c4e015c03681c1016a0594049827304ee046a049c6010086009c9508429008202d40b28051038207e4313805700da03cc416824f10d205ac0498115015d024e21489230c4e015c07981c1085601b409e80cf1daa024c080932f030105ae21480f3124601b4238816b019e024c375932f06b2060472b91e105b506060c0817882d702bc0b58ed50a0235120b2c62700ae11fc079411b81e6040c021811b022d040e0218601004e0b440b281b3023e092c6c940b5a5420104214862700ae03cc0c180270c02010c4fa8923254201440fc810304ee09cc215862700ae01b408b82d10366092c6c980b5023d060e013804313ea248c95080510382040c64c8183033611f427e8cc883374a8402084290c4e015c0794183808627d449192a100a201040e0810304ee09cc214862700ae01b408dc02701e6468409983770036092c9584103885202fa080c0210266025472b8116817f16a46cc818303e102b627e850108f50106020804312464a84214805103f218044fa80ad04f209d413882d10366397407f88f10f7902b603680270086248c0808041098e1364950842b00a207e44fa80dd0c4e01b420680970ace13ec0c08797017e139a020d2a1085601440fc862700ae045c02881f9004e010c3138057254210ac1f18101085227d4aa68103015a0102081c92300da00848ea809709664bba056c9230c4e01b472e8279081a040c28080ad0ace197c2d44101804e010c49192a1085601440fc862700ae15dc2c184d70236397413a8271022e04040bc8377071e0e3463d411b80a207e43138057254210ac26b857709aa160c2a681171dce010c49186270c020c340cd81dd02f21b94759817f023606ca0cdc27506263b9a0c1cd990d7e1b1484041818c4e01b44224175810201f401040998f0e064200ec075003a06b41ce8c2300ea00742d784c500ea007425584a9035a0e743d1837118c5007e0d78d1e803b007c00e4033888e0fd200ec0751bae00740ba80330d121c8c68b95ef0d6630bc8fd800705ed00ce03a801d073a0604019817500ea16c400e80eb286a06b41ce87a31b9612cc1b8803704ae094404487b5296e10bc89a938b0aa20b4418b919e81070df4133403380ea05d42d88dd7003a03ac04c8183010600cc0cd81a700fa0a120d3c07502ee11040b98a15159e0df453a826715f5066e03a801d0106060c38b81750b62375c075943508820e743d18c7d1cae389c12882cb017e3b7c17b408380ea05d42d8801d01ca03ac0414183803a03ac0ba80750b62026407281732942020e01b8082813350d40d6839d0f46006c25b809882eb01d400e839d109a05d40c0c081010e0f4a0bac075035a0e748c786851bae00740758177088200dc46583430362094411086b3214218bc82c408380ea0e741e981750aba12dc6ef808282eb06b41ce87a309b60dc43da8256822f190c4d88141028638ea05ecd8b089e05040a28e4a80b739e47c6813f1e91010600d801701b9007600e801f899e007a00ec01d088201d40d6839d0f46375c02080f30162031405e83d3022e16c40ba887b28c6131438084d906e2094ca3881810ba6060c0a4819b00b609ec13f83672885016eaa686b300b5066eaa681ad00a6510c155834c8307553409882151246510c2d4418188ba1d442b38131124608520bac01d008201d408b85b101e60e7405e80c507a60fa40d68dd70f4619ac33f847100a6159c72b84b7096a06bc0bf840102ea04c208bc01d008203cc1ce8075017a03141e983e9035a375c220918f0f8226a433f824f0e0213640c1954d0c46) (ReplayFast.packedGroup 6 0x39321e5c24b21a10f063f794ca875b0a1487d83050d460aec34f90cd03e2574c87943aba1f63a6488a824b2ba6437a1d0c3a11b250e9687190ed049e43221d1c5cd07da11721cfc42b09a20bd4205439d86fa0dec501438b9d9a43f423090e087133a145308e8c870b0ee494b43839eee3dcc10c8f74805f1cfc01742e79c463f044d241639fe205e2093c5910d2215bc84241238d22164484240e3a25e038a086c28b05cd027e278851500ea0b942d1809f05c2525448c883f226252ac96881e309da041c3398382813f13c409381230a3e145403a82e50aea168c009863909ce0e141c484f507c609ec142816308c619dc5a98f2107561f1c086809f0dde1ba434c869d1969058e0a881030ada1e24046829102c50e2633a8cd70932118c3e381510f110e1603a81f10c660f8c20184f50cea335c4de8b5308c602740838199086d0e0e03a84e705c20eb4390838303e20f8c0f1917101c50e0e0718919123620fc40792d102821da21bbcb3f102d0db68cb8a348647176488e8ee484e709cc0f8907081fb04c42dd80fd0646094c136910485931b2416443239d06433486c85b7044e4352185c35925f1063614a818d00910a3614683c106fe1242176c14320f10afea5686f1070a224c15f856928a10b3e2cc852f2b850ad629e87e309ca13847ca41bb83760ad478982471e190ad610c824f1e1106ee7888f0b04923c6207ece911d26093c74140b7a26a5644430406b803a367202ac0551cce094c82d4055848e09e4732404980aa3f341b68e5300d61d64024822704f2094c7e780051f921864941404980d61d641b68e5300aa3f340a281431e623d7c7e380b71f9201247eb875f0eba17147e78fd91faa22747b183d9059e216c7de86f506860b8c0ef8ffe80930db472980551f9a0514798806b00920ddc7e74049809202dc7e4806b064601547e6836d1ca6050c7af8fc71ec63ef430980cd113a216c18587591fb20f6421f8341000a077c0dd825d25560bb205bc0551f9a0db472981431ebe051479880fd1f8e02dc7eb850506164e1a05bc0551f9a01ac3af842d1f9d0126035836d1ca601547e68049009601347af8fbd1f923f1c7b18fcf0ebe02da035c36d1ca601ac7af805502863f32035c06b1f9e0db472980551f9a0e0c0358fcf085a3f2421f836d1ca6001402a8fcd028a3cc47e380fd02d23ef430982b506da394c026838901990ad61b68e5300aa3f340a28f3101fa226445b82b5071313748ea84851dc10e0e129936d1f9102de8f68fd680d70db472980551f9a01ac26c81451e6101ae7ea85e51f8e02dc7e4806b06da394c02a8fcd044e10a431581691f7a396c025860923e6236446e8891116e23ec0a282e31e62473c26e82b4816f0db472980551f9a089c315804d0c0e05147988fc7070647cc46c9221019a137405b81368707500472d43778ec213647ea436d81e200141b680e51dc212142178fc8816f01547e684e109c602dc7eb436d80aa3f341b68fc9048e0dda1b8c59923950db61bb80551f9a086496c8fce8647015428e8fcc860f0cb48f340b786163d7a02ac055016e3f1c25580751fb21e3c1ec880085db120c7e940b79f8e1b8402a84451ca610ac7e4800506e213442678f311faa04fc7af8307016e0bb2183cfcf0422121435f83071dc24c5c7e942ed80aa0dc47e792df06823f5c183875b1cb6169202ac3711f9e0154729826d1f920e0c02a836d1ca501560788fc706e23f3c00282491f92133c01b89ef064601847ea80891f7a3f5c3ad86d903be10e41b88fcf0c12137427b8f5f00aa0bb49844383886a3d7a1bbc0f100090dc68e88fd90f163f6403a880107b23f1a1b6c13f09a23cc21b3c07510023f62135c5a304c709ac1b3826304be3daa1b3ced704c23b6a135cf671ef609ac76c434d926a0d3484784e921510d36271878482f70a8c1ca94350442109c9a583b702f60942196c1ff040204c2194ce2b08050c7e14282ab0da90c5e489881523ae023218ac67708c5024e0499276862732e423143118be6486a187d069048e417a186c1f1055629d2181c03705e90bf62bb925485f71a1c3348247073d0b2e1ca8256857339744ab429d86ca0d6414e42b789664c8c63e407b881e01ea15ac40f0a49033620783fa80ef01dc06642ab8c6a0332142c49d019909ee29180cc80e701cc0664279883e033213bc51b019909ce28c80cc84db106c066425388320332127c4170199092e20a80cc8493104c066424788220332113c4230199087621080cc8433107406641f98c5a03320f8c631019902561c194928087025402141eba3660e920eec7ed03d506f619381bc83670ee43d341b180261d3a0d6c01d0981031e1b680c68293186c0a441ab8bb2173a0d3c59d04d9066e2ba881e831f025c6ba4183848234fa0c0cbf917122e9c60c41658be60fe200bc017043905569448694827b0a2c14b8b9a802704f4009414d89261514247401382ca167445f87390026366c140814d02aa126c1e5810f0a56143c94f84b316a6239433a81aa82ab059400981550caa053414084ed0a2a100c2ba859482ab22fc0b2814d05020234276858d133614520a6c013029a366c354859d0e7214ac94f8d73227217da0a6c013030214ac0aa8d9b0d520eec2ce87390f4a143c94f84b30bee160c4d78227029a136a0c0c0131b36))) (q (ReplayFast.packedGroup 6 0x37d439d803f00ea06c402581ab01aa05e40608255023652ec4a6878d25124ad211ec04b007e06ac21f421398ae084c04641ab807e05e404883b7025a106c8c9917a809700fc0bc8003012217cc198804b073603041188257035604b421241ab809600fc0bc80c10736024400185f3066208c412b863d0c8e01d40d587fd18ae084c1308348842701d43fe856d0c160b820e8c08d052215b20d5c07503621cec68d83211a2a114c25680f2809702440018d07066200fc03a804b033e06c439d8df506424a24a0d419f80ea1bda025c0910006341c31e86470be600fc1db81ab04260f540e8837301d2038465f866323ba4702001c03f0b8201d40bc8003009615bc09380c38186170475c905900ea0a6c2f9820706ce118c11e90850cce067a14dc5c100ea0b9424883f3062a42120aec5c100ea0a5c8428093862a0b92025c091076e000c01f80750be6118c02586672a8232f42c4404b850219dc2e083910119000e01f8179012203046f98003076e04b420d917b084a489a001c03f02f245742b68435007e05e4060839b045e056c2e0809105c601d48118e6d20b23ae40258343004a077c103836719d2117c001882310522244427924711f5024601f809302ba17040bc80910b4611441ee915d0add024601f815d02f21704049845d00ea167414d856f024e408c73690590186012c19e83411d720ac404881df040e009437a8367082601ec84585ed27410a6e1cd80c11be608fc4a4825705361a04a4289be853701d42478895040e09842b6415d807e117400980930b4604dc07a80d50c8e057411dc23b0f1a1e447d5423b9f261e2c7c3415d82ba09dc148834e81eb04dc2d184510f1a3dba049c03f08ba024c28a812d01ea08e42f7849a8473117400981370b4601d40f08591018608343c684511d4a08ec231420d9f263dbc751878b07e608ec7c3864704ee14da0f0cfb50f1a3e2a096c0750836032c8af8659112903d62e0845d01ea17cc25040f58b8211742d1813708a23e4c1f985f3040e126c7b28fb5012b0c5411c86aa8127241401fc09303c2025401a80f50eb20b8400987ed025a04dc91f803e81eb00d40b8851500ea13c407a8463071e45ec6ac84a301c20af207ac0750a760b9204ac1710a2a024c07a832f06261dcc14083d1134a13b40f0831d021e2d4c33580950236115204ac20d03160a6c28a810f0aea0252189c973065e169ca5940f58126078407a80130fda11442d18137247e3db472881e7007f100c3f6833919a200fc41d40f5812607840b8851505020c4c1ec832907a2062c07a432985021454178832903160f46106849308050bc62b682811df6246417843298a2a15d420b4313a47e169c359843d208e3a640f3822d071e0f6c19c8402845b1acc2d3807505120ce485f41e182e20f341d983b107a238ac14081e10ada1454116831283c338ac0f0822d8316083420141e18a2a15d4715840327aa105a067c09f1f6d024e0b881e101260ecc1da83b107a20a04194820d031608b49ea80ce845b145407ac3130ad9024e07a817103c2024c20184c100ea08340cc810081eb07840498403041a01d407a87f707b60e3c1c6941b007e4a2c41d40f582e212f407a8280823b1efc2b140f5871a05c40f08093080608340cc818b0be614542318cb90cee15b40298b53020e1a6c24d849d09960472049c1e100ea077c715849307a21fdc2fa92970126167407a85a3026e08b207ac0f506424a24a5d41e187b20f3426281df03c217d493b84cd0ada0a3c21e44cd83be17d4913917b19150e062b681df051e408c84486a1070113162608333080513060b884bd80ea18e225cc4a10b4512c603a86ab051615aa252c78d0b8112861dd86a6893b00d431f88ed0a72168c1a581371f4d126e03a8667197a07ba212d19329f50f5603a866700ea32f40f7845c84c342fc82c8261205d0d4e03a83d50cea19dc1a995ef0849125e0f0878d09271cac600449180ea4ff2247c0751b3a4ada244c73529f9121e17084f10fa214d223acc51199a52ba1bbc3331fea19ac1bb4471849241c220ec41d08c502ae055804888df0154734824b20b9119e7339067044e0154ae9906888cb41bc736821d049641fcae99064887f01d43fe843e88bb023422dc28106fe45a417044518b462282227c00d250d113674b90f904964372220c0eb09d500fe1068215007e506a21fc0d5087b1acc20544399cd641a413c907082471ff41f98122886b0a44046442b88461dac3244429a146092484744238be645e2084c109084637441138c40884709e410c8c48821304246224421848e3b02209c41f0be60eec8bc84130fb50dde1998376883f17cc3a640a388c6028c27a441da7d613d220dd22d02f108c6112823103b51066259885e882f13c491784ec84d709ac2b644158e1e060a209c6151baa1922173c91705cd02d605a878f0eee014205ad04908263dba028c0b500a1104e27184e9209a1dd482b44118af24d22207c02903da01ea141c2830ac9103618594868817169c844440189122e2a1fdc3f907eb395c1d1c5cb0746005420443e98a0e1dcc09842df85be0d0a084cdcd043a37a2050d4630e2e3a52005c17d047a280c050810900150f7e74790e5043a092c87f92bd21a50e9e1d38a57140a335c53d43dd867a1aba1e5c3cb1d190f4e7cb8f9d0496) (q (ReplayFast.packedGroup 6 0x57c40ec8df702e2012c00b883b0c3637dcaf8804880973fc43b996088077011400c80030c361e6c88494a9262a4c141d9800d00d200ec99e81710102012c19a923f0f161dcc28685a301ea1f9404a81e0810301d42f786610d19012e001861b260a00ec034879b008a01d400b82890092024495a40498f161e3408b403b8006186c982800d29524424022801900ea0e3c4a7925f1b4652fc06282448033000c30d803b0092006432585c120b205e432c83f28033012401d80030c3601d43bc804b20b20fcc0bc839b0182117406582bd00321f72025c779009200ec00180750f161ff4009885700960fcc040834d02720f840bc40818a420a64225404b80061de403a87fd0026215c3c5803b20ae413482484e10a69012601d80030c3657c46fb80d51cc63dbc82c85c10f16519201fc15108b900ee001861b094a4e7401f803b008a0cac3bd8791262a1174286815107e61142022c0030c3617cc325403b807e000c30d939d1956129403a82e52212076461880d5255e0cac022803b20ca422c7c0908d0292192c95b860f0db213a402485e1210a03340be866d022100fe001861b273a12941a18791009600fcaf880d51cda0bb47c0404b86861e44001833b0612186c9ce84a507e611547c090790342050c06487e91cda10ec988403f807e000c30d9213083500fe19d8003039a240c11083430c36190412082cd060100ee001861b2731001e00985c10941000e040803f007602bc00181790096117419d8013025a168c09b80d51edd000e040803b000603ac0728d5901860cd41ec800704aa521409740c382e200ec00180e51ab20e3c057808101d6030c12a825106ca0f6c3f6878b0efe315c08d856d013e098a061c1710a2a00ec001838f015e0204038800701860dac1b2923f0efe0a0416d8107013e051a061c003007603946ac838f01d6095c06183db076a315c09740c38076000c07592d9000e009c0b8851501ca35640578081286a1fb43c5877306ba0a041528efb253224642d3850d090d02be040800301d600ec057838f29d60ec4197877303b647640038250815f02bc040803b000603ac6f980e502f20e6c6ca821304aa095c003832b046102be040800301d600fc01d81dd1bea08340bc812d000e129413082548103000c01f8080809700fc01d845d02a2035408080130b4604dc22884a51edd00fe001820b007e012c1068013026e00ec668863d01ca03ac0bc812d0736374c135404b807e000c104820b0be600ec038804b08ba05c428a80eb0502027c40b81aa809708c44a48179071e11da01fc003010e082c2f986490c2a06342f98003010e192430a85d30846082c0938539069600fc061804b036500fe2d1813701e210ca01dc00300ea00ec01f80af0be6082c04386490846174c30a86190cce048c0c681270b4604dc29c834b1f4e1af47d4418d80ea1fdc22e80e5081a04be2ee856c824701d409181270fee421407890890d7641ba093c9bf284e1702091c1370a7208f2080c5c10682416201fc003007600fc06180808193112c29b818d093d030e2f9820b010e10aa01fc003007601d401f87f70b820ee405785f30416021c90d8423284e048a057c03b000602062238650807f00ec01f80810536000c2f9820b010e192421180c8810300fc03a81270ade030c0bc403f80ea05c4080403b807600fc05780810de60ec41ad87792a290206001803b041602bc106808100ea04bc23a86f6825f000c01d820b015e0834040822d025e1cfc0cf8e5d2a7d08b6057803f000601d4905822d06b20edc09391b102f108b6001803b041602bc10685f30912067c07286b4841b1cec1dc801302460c82057c03f000600ec10580af041a1172057c03f000600ec10581df05d203940b8840d015e083600985a30d5d02be11680af0dce57b2057c515050208b47028107088500fe01f8171000600ec1058773007e08cc3c5863d0be601d43fe8013046a04dc11e856f03de0eec057820c847b1fec0288584841b1dcca5c40af800600ec1058773007e08cc03a87fd002604dc2d1878b00fa18f42f9823d015e093465e820d1f15093668882ae847b0dac1ad82411b2653dc18d81ef0add08ce03a832102e21ff41dc801302470c74025c2a9242900fe3b9803b0c7a000c10585f3007e076c0bc83b1063a1224154817f02ea03940758df0807f000c01d820b0f161dcc28a82e90efe046c01f84f100ea027c02582e508c602ae33b82371e41012e9148f5c807f01d43fd855f08e619dc277831a807700fc0258779015600ec3c6878b0efe358c6b080030a2a01c409181db06422cb40908281035752d427641238006046c04f8f6e8237017409b919f056d00ee00182e9015601243bc804b007e41643c38791065e0cd4228803b056e35e419f40ab8806024614a8462809705c401fc3f3007e117400980f4807f05e4001803f0e7a17cc23c403f8006024417483f3007e0d4c0258013050208cc33b824d04ce1162025c00305d2012c19583970eae3f6a025c3f30095024603a85ef0cce11e2025c00305d202aa01fd0850f1a4142001c075007e024400181790096046c0d58455267a37d470081228357012c00184970805046e025803f02f2000c04880c11be606ac06a823d1bea046c130878d0f1608c4aa6894d12910986a4292808237000c11e80910772) (ReplayFast.packedGroup 6 0x48fc38787ed13d2007a01cc007004e08941b2801900ea00e47f881bd1c460c9c9b387f703a61d0c1ab8d15034a57ba01cc171013e00e405484a705261b2c8d5403980063ec41ec8f88804f05c400380c5286a006c1ca800304a2009c0d18b2d003e0ed46cb82d1058a027c1ed87ed23563e2405486cb00fe129c2e3401f80321acc2d38045066a027c7c6401b8032001c1ca8003001e005400d8159044602c400f9159004e00ec596817103aa04cc01c86b30b4e027c2018f7b1ed607a47d6404580ea1fdc0674039807200ec00a801b000e0e54007801f004e05641118b2d026600d41da82d1058a039407485c707c60a1201dc039000e088c1ca80b104ae19ac8ac81590036005400c807505ca035421f92a30ada04cc080831700264d1c2d1851519aa3dba01cc00704460e540588d8304ae45640ac801b002a006403a88950072035421f92a30ada04cc08080130b461a8c7bd40398032001c11180b122b2005403a839504ae36740ec8035001e006c00f802702b2000c5968133007200ec16880e501d239d416a403b8072005400d8007072a003c00f802702b2088c59680190162456403a82571b3a076401a80d100060ed41b080e51ce900e60038395002a003c00d801f004e05641118b2d0162360c12b8075112a00d4068915900320b141da83cf08160d84147856c806b001c03a80b90e250066003839500ea006405980d90e250066003801900720ccc003815100ea00644a787f702e200d404f83b30442000c01d80db26024fb47288f811f6200fe0f984028077001c0a880750032253c3fb83b3006a109c110839512063e7c9e489a111e2254200cc03f000f024c048805b0032011401a809f01021e94003804b00a6000c03a84630c7200ec201857f06660f8c0f8827b050a3e2485690a3213211ac09b409380b61454025809301463c82049c05b0a2a01d408e86aa8123139c003c007011a02440258019000601d401a80810fda004c2d181371f6a3ec436092671f6d024600c8045006a01a4040c46300b6145403a82e509e214ec17040698fda004c228405b82e20112025c07501250116003808c803300642b6403b80060a5402d401980760064231800300ea0a2c025804500b61592022c04b08c60a2c0228515003219dc45d890f1022139c31987890d9d016e31995db2815012e00c84e708c60a2c0228515007600640018075050232e40c5804b0806021c10b83330c71012e23180450a2a19dc0f882850ce101160b8803b8032118c003807515a215bc1a485c10cee42142c0892a8033001c046856d08c60a2c0b8851500320ed43f68013247e11449b9815506aa3cfa00cc46302e214541c3807505ca0b8433b8575197204345a9818b09e2041c08782d709d9001e00c802b000e118c1408c470a2a15b410d86772bc6090c444809d0a863444276401988c6116c03a8019000e0b9433b803b0caa100c4e889cf111a15c440884f507c60c7a01dc3bf00ea001c00185c102ba139c83f869107c607c200cc3bf000e006422885c1026e118c03a82e50a6a19dc05a83af0d22199c1f184048033118c1bd858d08b6001c1df80750026170482c817907860cf4444913105ca47c420e4007852e118a001c00702e214540228003003207f403a82e509da52ac087884716a6244c335867703c657bc23140078076000c2f9861b08ba012c09d805b000e1674294841880b7012c2e080450076168c1ee404b807611740018019040608043238013122e168c09b80691f05011601d80030c3600642f9824100ea011422e804b02f2016c00980f50ade070c1dd82390d221a3405982290f39016e001801903fa00ec100804502f20e5c1b6804b08ba17cc2e090591f2612e42b7404b8006186c01d804508ba05448d18065072a00640fe82010be601d4a4e8179018225240ca8ce9032e0d940c182a70c9101160018019040205c402285150502205c1bb809d13c10116022804b020e05c428a8281062a2d4a025c003003207f401d8201071a0db4101861b08860b7408b852926dd0116001801903fa00ec100838d06da080c30d85a3008a110c16e811726de11242e38f6f00060064101820100ea1b0c364864f2a82016a022c1710a2a01d4083804b000600640fe803b04020e341b681070b4605c428a820305b257b402286470f16245c3d980699c8e094c11d40458076168c00180190402031c034804501023e1c3ae8f90810301d42b2828316a501a6001801904023e3a022c0030c3622f201dc0750076011400c81710a2a000c0fe82d7020e0a8c100838d05b2012e3738e0505c9011601d8019000607040258163008a175c2b7404b80760a8c001801903fa08042e0877f225205e2022c00300d2006201dc0190006070401d80450ade012c034c20120b1012e00c8003038200ec022856f038e080c10080750b821e2c3fe86470362245caa6926f0f66398c129904c808b006400181c703fa01d4022839b01822524674822303ae46c2022c179007701d40b8863900ea0b9400c81710a2a13b4087803b0ee61dfc3c5800303fa08045a983d70cee19d42f8846309ea194c4ca403b8032000c1009059003205c40af8515000607040fe84b10076098423186770156404201dc4b10a2a000c00c81fd0d66169c23180ab20250066001861b0032011401d8035065e)))) (q (q (ReplayFast.packedGroup 6 0x3c40099287001a0f9c007807f02ca369c8e0827701d201dc04f806b00da06fca15813b0402159c8f08d070ef6034c13f84b3016e0c141598253028a3d3200ac163003e03c403b8013013e03bc04880932542044c8008d410c6e12cc00a800d021a47dc00b85672382028402994351732084407b411380ee01fc04f8091012605bc0b8805300d610242028015022612cca1587a30acd05c60b9816f02e105ce0b7911282e34464360908482df05bc35c86c7211105be88a86bd20fd059e108821706624c5a0b1c093002603c4003415f84de1a3a068c13b0c36185413f80d10759056e03894f9043a1f0a0acc0c7080d04a64f6812880e70c2c8e3400980e600242f786fd018601cc004815b00e605648de8e1900120576944804882b301cc63e800880630e54018808928ea0082039c07f003201cc0a44079a3aa02f2039c06b264100266a5800880473afc1248ecc801701fc00c801f02b204c48e0928702ca056c011803d0cd20954542838900e601e40ae8ec5000a3d448718193001621220aec3cb0496118475f415980fe0064075815902ba470401b91bd0cd20954542838b04923afc23090d082bb0564072801906220baa0acc07f003231f40ac415b80d604ea0acd06721c200dc8de86c70749055613b82eb01a905260a4844f237105265e28001096602bc04f81090ace0e8c1f883f9001a052206ac2770576431201ac09501aa00d20a6c6cb0d9243f20a4c09f021a04240078d0c828f01d40ac9166822702bc0894139815e04ec2118e58825f3094547412d82362c5c0644041842a010410b4113813e044a001c411000504a61cf8002824f23f400141238782000a08ec3030005046eafb8002822336ec001410d85fa000a085c3710005040e1678002816f02dc001410185ee000a07ec861000503d6406800281db0bcc00140e785ea000a071c7f1000503660d4800281ab059c001405980b2000a069c93d00050346b118002819f152400140cb965e000a064c50b0005031e4d480028187154400140c1904e000a05cc8ef000502d66eb8002816344d400140af8b32000a055c527000502a62998002814b14c400140a38a5a000a04fc577000502562cd8002812712ac00140918952000a046c7eb000502062de800280ff16ec001407b8b62000a03bc5af000501d62bc800280db484c035c06b0c5101a636682c91c3a43ca02dc5ad0005015e14f80028097000c3108579130e1ee40bf40478c3e015a022c0030b3226a43b9816a807f443487d824721bd00ee74c86c31d1100e60bb8002806b0eec20f402b9b86000a013c33706661fe200fc1730005006e4c1801b2566394200dc14502863cba00cc5b90005004e2db80028013000c2dc8007800604c424a80fc800700240b885150006002400c800700ea0b9427684a328fa078a001c56d0502000c2c7801909da00240b88515000652ac071883c80131174001c281000e000c0048b9502f203041cd80130032147c046853509da160c6d9816f0ada00ac0838291127213d43c483e30b2613e444688111112042c443919105220dfc13b8285057648642d586d1029a123403b804703f219b4069853f101606248ad4009801201d400c8638801305c40018075000e03041cd80191b6615b4046802b05220a34444886b22620b9427384ed192a19ac15f40038032001c11780030012006c19e85c102f2416485a858302b60e6c06086cb02de3af485080f101d239ec01a8f0703e6009402381d70116029441188251122206c64b807b205e09b40369094803700642608009800e000c00985a3026e002466880690fda3ec4365829301e200fc7284009802604dc2d18019000e000c00482210776006c19d8f891ede1b2c7c280e711d6100a00dc0070012088400983bb03d604dc347890302f20eec00380190736030406581ad064611a2004c0130036074409b85a30eb2000c22883c71ede1e3c3c187771efa3dfc2f2860502f23dd40018009044e0e0c0788e448013001c0608ea102b6077c117808723e6391446d88df004a209494a80a5001201ea00dc019026e168c06a833b1edd0066003915d02f2006c0138019000e000c03a801f1fe20c9c15183b126ce388c3fb87750eda1cd439e87a1082a48d4618943501de04c200fc28102e2027c28a801b003e001c03a803b00a63c845a9809d020e00e421b83cd07b20b047da4039804e05c401c85148077007c33a84f48037009c0b885150072009c00c801b0806007c0018075064e526c1ec856d0702220414780ed01e21b3200dc01b000e0e540018199190e0ccc8cb8174804f040c003401f8036001c1ca8003003e06640138c87066605d48cb8ed4804f117400380c5003e4564a82801b0006009c01d819d066e004c018807d026e177c0bc403b800e000c2e0823f0b4604dc22881291f62129c3658fa2804f001c2eb8178803f007c0bc915d000d007e00380c5286a006c00c8395000601d400f80a7004e00ec7f8832705460ec464887f706ba3b941ba8de7008a02a41a582e70a72433c87f848b1e31011600380c50006129c0cb80bf24de12ba01dc0270036006400f80a7000e4ffc08180750d661fdc1c085dd0861009e00f81710a2a0cd40138137002600e600c82f1000d009e19a8019000e0e549a982f0803f05c4003802706d60d941128039066a) (q (ReplayFast.packedGroup 6 0x5c00a8ef90986091c6f690908057001c63e800106a2001c63e9323024e1dfc019800701d60054004823505f609540038c7d2646049c3bf8025800e005401b80e5002e0c4413f8009046a0094013c285098500960aa8b5c8013001c057800918fa372c25984df0002042c01a816b0a9e115c0124009804e00240038037015e372c044820f096600ec08e81270002137c23d803d028e0fb40968d23234201d42b38457016200e400a802b006219cc38282d30ff205fc0d383bd0fb202fa015c007004e002401b80af1b96022410784b300760474093800109be11ec01e80b1002a037c015403d803a518c63d4027815e001c01d811d024e000401b803900ea00546e584b301620fb404484df0ace051c3c1812d08f6115c691833d28c6009c015c02b008e02fa013c727004d00ee00480af003e001c01b84b31b96022400080352382083c4718111000e00dc05784b31b96000401a83f109be0fd201ac0af1b9600dc0a3812d1a46467a004c4b3000e00dc02f80890012070401a919f038a4c840884035800e00dc02f8089001207040e280af023a01d40598021000212ec6a28457264200ac0888185016d0026003803700be022405784b310be14240e49320800f005400480f3100a001c01d8035002a001cae9828501a900d600380391596001c00a800901e6027c01a80cb04b2007c01e8045250e0314ae98049013a0a5c501840113762d92024c01508de119a022c015001203cc0038805007500d60038015001203cc4028035007704c480080be806b001c00a95d3006a01248758e910496435201ac0072ba6005400480f3007a4a1c2f9807b0622000401a80bb0076057ca3f827e8077001c01d80450622005403d85f302760f7c2e987811bd9011600a800901e600f494380c52ba600e402a827704f604f45c4403b802a0024079803d250e01ec00080350176001cae9813700de186c09d403582ae12dc23e4007802a002407980af0966001c0228138800f0004003810908fa0522004c01501c20024264806707ce05248dc85ff015e00048e5846d017d009630b81848013038400a81310012009401a804d013e01b4031803b04ee09ec0328aed01961e34029403b80da00e40708009002a04c40128035009a018c1f78e5d01b601fc07f803b0dda3b5402b808d04ee09ec03281810c7a0cea046c0150072007c07081310be60024012803507de3974026806d00c63b5406d807f01fe13647fd808d044245ec1ac829d00ca081c128403b802a00e400f80e1026217cc0048025006a0fbc72e8055009a01b40318ed501b601fc07f84d91ff6023425b81b9048213ac68a847b2a7a01ec0488143007502467b28f9b1eda39446808cfd029e3ee2046c61b04e209d412084eb1a2a1a0c1d0407f896e0054098810524d20d8c1b5827d0c364c14196811680c7027c2f98063026e49bc09a8453096e136c03f861b0382193203fc5970f0e01e613b807784f62bb2036c09f01c200540988009004a00d4026861700da018c09b926f026a114c1db8319096e09f426d8229030901b600a81310012009413b827b00ca1dec57640658dfe091c3d94053860a00fa024c04904f2094c86640499d06091c7444035826217cc1f8816500224a2403c8279048e38f40a08e48804b005409885f301c202bc04f80c3023612cc30b806304820f9c2b38097014e009400883ef2516201c18c818e804b02bc04f84b30ace025c0318d2302a61b7c05b40098012005401a81310be6030c37e80c68013005401a8131004a05942f983f1251201240048e90809301240054025802a00d409880091cd23a140708025009b185403a85f3002a04ec03f80cb0902115c3564035801239a400a8e85099200963618e8e80130094004821d006a17fc070806709920f9c00a8149237210e487f8deb0d7a02b487e4035804a17fc4cb80c880130384012806707ce132400a8dcf20ce439435e90e30bf2002405e83f908da042c2ff4009802a438c6e780e100ce0f9c2ff80c7015a0022012c015026217cc029824b004a40cc30d806d0c990096070801500a6092c01a87f3000a04c483380651d8a009402685f3036a184c46990e900ee018c0468f5101864a2409b928705c6117c47d899d10a50236061926e80ef0f4c05e861109b217b48734035802a04c4029824b20ce03848e0807500ee438c24080350d7a115c06d92dd21c901de00a8053049647046e68dcf08da042c03b847b1cae12dc03c4077802a01ec8754035802a470403a90670be6438c24080030d7a115c06e90e5006a513a032cdcd03da079c002903300ca26b2036c201212d014e00a90c500a60f2c82e81310be601dc036807f802a185432e919302fe025404680b5024e385a03bc31100db1b0c8694053a0ba005436490c4802f017c98740158122005417c801501e2004c0488093002e059494381cb25124a2c25981030271005e00a80f100ee01fc00980ef0122024c00b805302ca4a1c6d3800f001a0f9c050806b00da06fca15813b23c20cc405b801a8143443435e910a80a70054078807700fe004c04f80ef0122024c0294017802a03c403b807f0026027c07780910126005c029ccfb02ca4a1c007800d23ee0f9c2b384b32512006a00bc0f100fe024c00b80530d7a3a6412990de80a73a5c12990dc802f03bc04980150122) (ReplayFast.packedGroup 6 0x2a400a801707d6191c01580e1003e02e4150803500420bb47364021802a00840118e968043050c1fe910b07fe00848034035802a3e6c76e84851f4500c6054842d002d00b605480170c2a016412280d90c82191c00a80ed096e12d43c6817f044a00c401681ae80671264358402d8aba02a425b802d0966131c359811701ae04da018c25505960a82016c0eb01ca09a2015c255269652ea014c4b50db603f2013c0af01460202003c029000e009c1258e92805343cc866826d1d11009e1248006804b02a40528651003202a401c8027004a0d0c1a083ed097e00a402d8015014a027c000802b286a342c0bd82c301ea1acc05f402b814a02a40138019004a00e400084d1099e016c00a8c8b05be0d7c1618068805300e4013805b0152029406284cf09a2322c01282df00020d7c4964027803202a405280270ca2005418690f2804f02a405286510032009c01482ab053241fa014c3e514dd009e01c80a507ca2b22012c015004a006409240258152029432840238d923a22010c0290bd6212c207400b978a02bc1fd80e7001e003420483690b964784071400980c200dc0944007a1b208747414003802a001c01b801700060fc46a5809f0012020404a917502e1002600380150006002491c8023013e352c01b83f10016032c8ba802080470024003800304ee00546a591c1247203ac17d8255150d000e22f8007001200dc00a80eb0006155404a8ef10bf200cc10288e1004a009c0158035004500ae013800900f1009e0128007002a00dc072800901d6000c77885f90aaa00cc10288b911c201ec00b92390376117c0e787710046009c01584211d8d00ae00b8007001248e400a830f011600b411b945f104620a4427802b048e40c47cc825f201500ae00a81e526fa43c2013c015049e08648664023800e005407280091172005c91c81bb01d6276c0118027127608dc42c847120b9009e2f385ed2201009600380090066005c91c8025039e00ac0038037002a03ac0018ef1004a005c03d87930e221c2437380090bf21554019820511c219ac04a801f00721edc013833100622b445e09481148d00c66408031078a222489887af15dd009e5a88b39169e28841d489c0804b001c01b803311c2005407580031de217e42aa820500f6025407280390012009c0608073004a001c0049239002a0fda013c007006e00cc4708026806b4c7c30e80268067000c03d8015002e0492001c015000e005c0018127006e009c02f808903fe0402013c00701ca002491c801502aa009a018c37f06fa296a010c017002a02fa001c127002a001c0049239006e0394075801f007201d434b80310112137c02688ad0006510c01080450066032c8ba91770d661ab4025861d061654fc8b58137006a0e7476a8c7b007d00ce00a800701d622b40049239007a095417d80328047008c76240338012001c024801f14060e748d28697007201c400a83ed008607fc02382a900a200ec0194051816a1f641928121029620dc0b68a8c809309dc13d8b88808f04dc76a833c8087001c07580e5002e002400a820f009645dc13282ad0dba355426c957a807b00248d28015000e03ac4568017247200e430081fb040a00f43fc8047026e00d403b8042808f0aa40d94045802a001c075804d115a00e40049239002e0114023804900861804102404d800e00c426f80370112000407580e5002a11b423d84b702ea342415c9267016a1aca024c0090072001c02380eb2472005c00a825505f62dd45bc8273029a0352023c27704f62fe2022c0070062137c01b8089002a0024072803900ea032c35980b3004212dca2186ad0c3a54fc09b80351595010e2149096807f0bec019403b93ba2a3a019cb7510fe2e2a018c00700be049c07280750012005401880cb0d6600cc90883b7025500ce003805d006600d600380092472005c0154033800e01f400f803900122b2c5788a11010629c2018c00700be017403e80e50072002491c8017234a00c435987f90ffe00741a08c8b069a40a4538403180124694003805f00ba01f401c9239002e00543ec8079006200cc1a18d19068100ce214909e80632bb4015c01500860ad43658050804b09ec13b8180802f001c00b861518fa005403a8311019646b48bb8440802f001c07280070056108c00480252416064411a834d000e00dc00b802784fe00540138009153500ae0038c7d001200949058075046a00dc00b8015019600ac018827f006a0c14019803e806b001c0048031046a00540aa40338ee61e341a68a9a80630394003402b800e039412e8007002a31f403a80cb001208d401b801700623be43c6827700a500960038c7d004a155c03a80152672001c63e80250aaa4c8c04c802b006602540048235002a11fc01a80e502aa014a01ac77f26de1ed432886671bc61752019c007006e005c072827e805718540038c7d004a02542ab8075002a46b499c40258be6001c63e801501d600ac25a88ad004a52142e49192804b001c63e8127002a00ac0198009096e485401b80e5046a005c13f80251df2130c131824702823d02012c00718fa049c01280338f1a0642012c00718fa049c075802b0be61bf400484b7242a12d42ae803701ca00e411a831b006601f40ba8d09013608ac0bf863d004a0d3409e4033869a2e6c14c8b1c8063001c0048235006e))) (q (q (ReplayFast.packedGroup 5 0x245688b7f1591002e01c80091592007c505801d0e8100261f18000800f2e9c50c4005866e00ca001c01501960e12000c0030002002a001c0032c62001a000c0030152016c95e8311000212fc09d8009015618ac00a8031000a0eac22686bd08c900261a8806a800f006400340058022000c2238013002a00440758003010e0034875906f21e63b2c00b80090036428402790cd116a181c0668897237e452c00289f30041005e0088003085e005400690f3219a181c00880eb1d96004c045906f214205a481c81e9105d00360098017001a008a00bc0110006004c21780248027039400b80131e3d005e00884470005004e00a80e5006a3c5a008c445000e004400b800a802302a400a80e50022004a00bc05d002d00d63658f00804b121436590648047121486c401b885e001a00bc01502b1001e00a80c7000e003400180a9002a0394012801388460342006c011187d002e0128002800f000c009800d001618ac00380c70809002e006862b0006002c31580070c3e3a2435f8e98801b00347448e93002e185430c8e9909063a0a00bc00d1d26005c001400d8006003426894f8802f02a445e400d801a092c004800309a202a409f80171e9d0036001800b89a2056a004c009002a3e8a004c495004600240528fab006a31f42f9842d1f02006c68786c309b24e147db8091001a0c1a004c02300163ec410e8249043239447cd80091f55002e0118cff1a0631f40058e5104963e6a011c3e3006e00ec7cd824b1ca2008c1058f92807700dc1f18495018e574a01bc3e31f6208741248e511f361eec35f8fb6806b3ec43658f80806702a400180870c8e00540208130804b000425f80250026016c00c8007006e01f426f839900d100c600c8002805f3bdc57d897105fe0b1c5588ac107262a2c0c3912f0f9e4f7c5898344805b0254ab54023888e0094001402182823d4a00bc6190275004600a80c6801f04bc574400d801a008498e8122801b007c010836f00424c743bc80a9002e191c011802b088e1e3405480170c8e0054af98455267a04540078011001a20840ae8117026603e406e83b7005d00ae5008a7714de335c5314023811e02a400b8647210a442c223842d19163a5c86e865b202100860548017088e00b405480150062008405783e9018d008605480170c2a00b41f5809f0c82090406c80210ee61dfc3c680232aee05fc00a86b30e3604dc37f807b006633aca21402381fa027c00f811f02ae0ab40bf807b28850086054802d013e008426d87871b4d008605480170c2a036404f80150102156c3598059048a00c432082410c8e1364010873119b248445ac87948043) (ReplayFast.packedGroup 4 0x59c05f40118012004a006c00300160df4004800d15ce2bf40088ab3000a099c53b400d8006002c1be8009001a2ba44cf8aab000a099c537400d8002312c2d98913021e20544e88e251986003400b8aa51bde299a00bc005023229a2006ca91000a2992001c00b0012000c006801395ce3094546400d80020294004800306de005404f80950102002c00f8575268e3c845a98913013a041c087881513a23894661802b001a004c1778a7d0f7e2aaa009c001010e00240528691002a015c05f8623005217cc0f781c103fa080407d8a7e801b002400f83a7279629ea001c0390002029400a809f01960254005837d001200345728ae724b615d4555815114ae2a641e28c612b720a44444866b013a096c0678b93227606945708a6f000614749f8400d80160df40048573001a041c2d98161002220fc4238ab31112244c0a892250da5003600080a5002a027c065800b06fa00240068af900222acc0a8863b15420f1449b82911112223404e883f10ba204421b8287031606640d28a770c6607dc0fa821f00e205140db86972a9a41c45619165005900462b98009168a546c1a3863b0532021453b400d8016002433a8c4b1e422d4c489809d021e20544e88e25198600345338aa5010a2a42006c009086e05440cc8a648017002c01c801f1416)) (q (ReplayFast.packedGroup 3 0x24001801f014a280c14b8a0f002a0f244449131280a285c05a80068007000c1bc800a800700040528015000602d400e800b0012003a001c00b0002027c01c8015000600143fc8027001a2bf457c8b2115dd003604f80150002029401c8003000a1fe4040858b01da009c00580090336246444488ab194627447128cc3001a00445bf8a6e802300240178b2115d22b144be8aa2801b002c0048001014a00e40018015000a1fe4076809f033622244e880271232328c040858b003e0dbc348802b2216147401740058002002c004801f002a00341b7869100224d1c7908913013a20544e8802b010e191c00280f318f6) (ReplayFast.packedGroup 1 0x9003e002c0018a0f000200746958a1719c2244c40a89d11c4a330c5008a09010a2812000c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42355 : (runProg 6 (evenMask 217) (s42355,get4 s42355 0) p42355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3316 u120 120),(R Z7545 u64 64),(R u1 Z3 1)⟩,⟨Z1024,(R (R Z5057 u15 15) u79 79),Z1024,Z1024⟩,⟨Z1801,Z5777,Z1801,Z1801⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6654,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3594,(R Z7678 u88 88),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),(R (R Z5211 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨Z2770,Z6850,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z3864,Z7820,(R u65 Z446 65)⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨Z2233,(R Z6291 u64 64),Z2233,Z2233⟩,⟨(R u106 Z2978 106),(R (R Z7117 u64 64) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6486 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3090,(R (R Z7342 u64 64) u88 88),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3366,(R Z7576 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1070 93),Z5082,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5906 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6692,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3672,(R (R Z7711 u28 28) u64 64),Z256⟩,⟨(R u29 Z1266 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2042 56),(R Z6128 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2796 56),(R Z6920 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨(R u12 Z2261 12),Z6384,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3006,Z7165,Z3006,Z3006⟩⟩,⟨⟨Z924,Z4350,Z924,Z924⟩,⟨Z1552,Z5545,Z1552,Z1552⟩,⟨Z2435,(R Z6520 u28 28),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7375,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3454,Z7618,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1118,Z5132,Z1118,Z1118⟩,⟨(R u98 Z1857 98),Z5998,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2668,Z6760,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z287 72),Z3756,(R Z7730 u28 28),(R u72 Z287 72)⟩,⟨Z1335,(R (R Z5255 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u106 Z2165 106),Z6178,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u56 Z2847 56),Z7003,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4191 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1464 u76 76),Z5379,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2300 45),Z6420,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R Z7239 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z967,Z4470,Z967,Z967⟩,⟨(R (R Z1627 u16 16) u28 28),Z5602,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2492 49),Z6586,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3207,Z7493,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7655 u88 88),(R u65 Z118 65)⟩,⟨Z1155,Z5191,Z1155,Z1155⟩,⟨Z1940,Z6036,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3800,Z7797,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1359,(R (R Z5279 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R Z7083 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4217 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3066,(R Z7309 u28 28),Z3066,Z3066⟩⟩,⟨⟨Z990,Z4578,Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6622,Z2522,Z2522⟩,⟨Z3261,(R Z7516 u28 28),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7552,(R u1 Z8 1)⟩,⟨Z1031,(R (R Z5061 u15 15) u79 79),Z1031,Z1031⟩,⟨(R (R Z1814 u97 97) u103 103),Z5804,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z6662,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3615,(R (R Z7684 u64 64) u88 88),(R Z191 u76 76)⟩,⟨Z1203,(R (R Z5217 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u39 Z1995 39),Z6088,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z460 12),Z3874,Z7825,(R u12 Z460 12)⟩,⟨Z1395,Z5321,Z1395,Z1395⟩,⟨Z2237,(R Z6354 u88 88),Z2237,Z2237⟩,⟨(R u106 Z2984 106),Z7137,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4294,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5496,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3094,(R Z7347 u28 28),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R Z7582 u28 28),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z5087,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1845 98),Z5958,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2626,(R Z6706 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z7716 u28 28),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2071 72),Z6140,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2828,Z6950,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4123 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1441,Z5347,Z1441,Z1441⟩,⟨(R u106 Z2270 106),Z6394,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3015,(R Z7177 u28 28),Z3015,Z3015⟩⟩,⟨⟨Z929,Z4370,Z929,Z929⟩,⟨(R u29 Z1557 29),Z5572,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6526 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7379,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R (R Z7634 u28 28) u88 88),(R u1 Z90 1)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨Z1861,Z6006,Z1861,Z1861⟩,⟨(R Z2675 u120 120),Z6770,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z291,Z3761,Z7771,Z291⟩,⟨Z1346,(R (R Z5259 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u106 (R u98 Z2173 98) 106),(R Z6190 u28 28),(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨(R u56 Z2856 56),Z7011,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4198 u15 15) u79 79),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1470 29),Z5388,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6428,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,(R Z7244 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z971,Z4502,Z971,Z971⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5616,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6598 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),(R Z7503 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7661 u88 88),(R u65 Z128 65)⟩,⟨Z1165,(R (R Z5196 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u98 Z1951 98),Z6050,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2731,(R Z6822 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3827,Z7801,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1377,(R (R Z5284 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2209,(R Z6248 u88 88),Z2209,Z2209⟩,⟨Z2947,Z7088,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4231 u15 15) u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1492 93),Z5440,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6462 u88 88),Z2329,Z2329⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7321 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z996,Z4598,Z996,Z996⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5700,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u49 Z2527 49),Z6630,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3294,(R (R Z7521 u28 28) u64 64),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R (R Z5067 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,Z5816,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R Z7701 u28 28),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R (R Z5222 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z2001 39),(R Z6098 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2784 u120 120),(R Z6868 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z491,Z3878,Z7835,Z491⟩,⟨Z1402,Z5326,Z1402,Z1402⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R u106 Z2988 106),Z7145,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z904,Z4314,Z904,Z904⟩,⟨(R u93 Z1529 93),Z5502,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R Z6504 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3098,(R Z7351 u28 28),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,Z7599,(R u65 Z62 65)⟩,⟨Z1096,Z5100,Z1096,Z1096⟩,⟨Z1849,Z5978,Z1849,Z1849⟩,⟨(R u56 Z2645 56),Z6715,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u72 Z276 72),Z3719,(R Z7720 u28 28),(R u72 Z276 72)⟩,⟨Z1307,(R (R Z5244 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u45 Z2096 45),Z6150,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6971 u28 28) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,⟨Z1448,Z5357,Z1448,Z1448⟩,⟨(R u106 Z2279 106),(R Z6401 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3023,(R Z7203 u88 88),Z3023,Z3023⟩⟩,⟨⟨Z933,Z4402,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),Z6570,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3181 u64 64),(R Z7387 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R (R Z7638 u28 28) u88 88),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5160,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6014,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2679 u120 120),(R Z6778 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z300,Z3767,Z7777,Z300⟩,⟨Z1350,(R (R Z5266 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6200,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7029,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4206 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5407,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3048,Z7265,Z3048,Z3048⟩⟩,⟨⟨Z981,Z4530,Z981,Z981⟩,⟨(R u80 Z1642 80),Z5624,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),Z6606,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R Z7507 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R Z7667 u88 88),Z141⟩,⟨Z1186,(R (R Z5202 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1960,(R Z6060 u28 28),Z1960,Z1960⟩,⟨(R u56 Z2745 56),(R Z6831 u28 28),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3843,Z7805,(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1382 u28 28),(R (R Z5302 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2219,Z6262,Z2219,Z2219⟩,⟨Z2959,Z7092,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4241 u15 15) u79 79),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z6470 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3082,(R Z7334 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z1005,Z4619,Z1005,Z1005⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5719,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2550 113),Z6638,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3303,Z7535,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7571 u88 88),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5072 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1827,Z5861,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6683,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R Z7706 u28 28),(R u65 Z239 65)⟩,⟨(R u56 Z1219 56),(R (R Z5226 u15 15) u79 79),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6118,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6880 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u106 Z503 106),Z3882,(R Z7845 u64 64),(R u106 Z503 106)⟩,⟨Z1406,Z5330,Z1406,Z1406⟩,⟨Z2250,Z6374,Z2250,Z2250⟩,⟨(R u106 Z2992 106),Z7152,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z920,Z4326,Z920,Z920⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z6512 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3103,Z7364,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R Z7611 u64 64),(R u65 Z66 65)⟩,⟨Z1108,Z5118,Z1108,Z1108⟩,⟨Z1853,(R Z5986 u28 28),Z1853,Z1853⟩,⟨Z2652,(R Z6752 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z283,Z3733,(R Z7724 u28 28),Z283⟩,⟨(R Z1329 u28 28),(R (R Z5248 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2121 109),Z6162,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2841 56),(R (R Z6981 u64 64) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1457,Z5367,Z1457,Z1457⟩,⟨(R Z2293 u76 76),(R Z6408 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3031,(R (R Z7227 u28 28) u88 88),Z3031,Z3031⟩⟩,⟨⟨Z957,Z4422,Z957,Z957⟩,⟨(R u93 Z1592 93),Z5586,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2480 80),Z6578,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3198,(R Z7396 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1146,Z5180,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z6026 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2694 49),(R Z6805 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3793,(R Z7786 u64 64),(R u72 Z329 72)⟩,⟨Z1355,(R (R Z5272 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6214,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u49 Z2895 49),(R Z7056 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4211 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z7282 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z985,Z4547,Z985,Z985⟩,⟨(R u80 Z1651 80),Z5642,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2515 113),Z6614,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R (R Z7511 u64 64) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3578,(R (R Z7672 u64 64) u88 88),(R u12 Z161 12)⟩,⟨Z1193,(R (R Z5207 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R u56 Z2750 56),(R Z6835 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3856,(R Z7811 u64 64),(R u1 Z415 1)⟩,⟨Z1386,(R (R Z5310 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2225,Z6278,Z2225,Z2225⟩,⟨(R Z2970 u42 42),Z7100,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4247 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),Z5461,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z6478 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3086,(R Z7338 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z1017,Z4706,Z1017,Z1017⟩,⟨(R u39 Z1782 39),Z5740,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6648,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨(R Z3312 u120 120),Z7541,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7546,(R u1 Z4 1)⟩,⟨Z1025,(R (R Z5058 u15 15) u79 79),Z1025,Z1025⟩,⟨Z1811,Z5778,Z1811,Z1811⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z180 72),Z3596,(R Z7680 u88 88),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),(R (R Z5212 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1983 39),Z6082,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2777,(R Z6855 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7821,(R u65 Z447 65)⟩,⟨Z1392,Z5315,Z1392,Z1392⟩,⟨Z2234,(R Z6292 u64 64),Z2234,Z2234⟩,⟨Z2979,(R Z7120 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5478,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6488 u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3091,(R Z7344 u28 28),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R (R Z7577 u64 64) u88 88),Z35⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5907 u88 88),Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6694,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3675,(R Z7712 u28 28),Z267⟩,⟨(R u93 Z1281 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2044 56),Z6134,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6921 u28 28),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z515 12),Z3923,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1411,Z5339,Z1411,Z1411⟩,⟨(R u12 Z2262 12),Z6386,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3009,(R Z7169 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z926,Z4358,Z926,Z926⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨(R Z2456 u64 64),(R Z6522 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7376 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3455,(R Z7622 u64 64),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1119,Z5138,Z1119,Z1119⟩,⟨(R u98 Z1858 98),Z6000,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2669,(R Z6763 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u72 Z288 72),Z3758,(R (R Z7731 u28 28) u64 64),(R u72 Z288 72)⟩,⟨Z1341,(R (R Z5256 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u106 Z2166 106),Z6184,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z2850 56),Z7004,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4193 u15 15) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1465 u76 76),Z5380,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2301 45),Z6422,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,(R Z7240 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z968,Z4474,Z968,Z968⟩,⟨(R (R Z1628 u28 28) u64 64),Z5603,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2493 49),Z6588,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3208,Z7494,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7658 u88 88),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z5193 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1945 u34 34),Z6038,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2719 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3801,Z7798,(R u72 Z383 72)⟩,⟨Z1360,(R (R Z5280 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2198,(R Z6245 u88 88),Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R Z7084 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4218 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7312,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4582,Z992,Z992⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5669,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2523 49),Z6624,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,(R Z7517 u28 28),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,Z7553,(R u1 Z18 1)⟩,⟨Z1035,(R (R Z5062 u15 15) u79 79),Z1035,Z1035⟩,⟨(R Z1815 u97 97),Z5809,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2587 49),Z6666,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3616,(R (R Z7686 u64 64) u88 88),(R u1 Z195 1)⟩,⟨(R u56 Z1205 56),(R (R Z5219 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1996 39),Z6090,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2781 u120 120),Z6863,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z462 12),Z3875,(R Z7826 u64 64),(R u12 Z462 12)⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨Z2238,(R Z6356 u88 88),Z2238,Z2238⟩,⟨Z2985,Z7138,Z2985,Z2985⟩⟩,⟨⟨Z883,Z4302,Z883,Z883⟩,⟨(R u29 Z1510 29),Z5498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z6498 u28 28),Z2382,Z2382⟩,⟨Z3095,(R Z7348 u28 28),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,(R Z7583 u28 28),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),Z5089,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1846 98),Z5962,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2628,(R Z6708 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z271 u8 8),Z3682,(R (R Z7717 u28 28) u64 64),(R Z271 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2074 72),Z6142,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2831,Z6951,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z4126,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,Z5349,Z1443,Z1443⟩,⟨(R u106 Z2271 106),(R Z6397 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3016,Z7180,Z3016,Z3016⟩⟩,⟨⟨Z930,Z4374,Z930,Z930⟩,⟨(R u29 Z1564 29),Z5574,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6528 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3158,(R Z7382 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R (R Z7635 u28 28) u88 88),(R u1 Z91 1)⟩,⟨Z1138,Z5155,Z1138,Z1138⟩,⟨Z1864,Z6008,Z1864,Z1864⟩,⟨(R Z2676 u120 120),Z6771,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z292,Z3762,Z7774,Z292⟩,⟨Z1347,(R (R Z5262 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u106 Z2174 106),(R Z6191 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u56 Z2859 56),(R Z7015 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4199 u15 15) u79 79),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1471 29),Z5403,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R (R Z7247 u28 28) u64 64),Z3045,Z3045⟩⟩,⟨⟨Z972,Z4506,Z972,Z972⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5619,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3233 u64 64),(R Z7504 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R Z7662 u88 88),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5197 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1953,(R Z6054 u88 88),Z1953,Z1953⟩,⟨Z2734,(R Z6823 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3829,(R Z7802 u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1378,(R (R Z5298 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2212,(R Z6250 u28 28),Z2212,Z2212⟩,⟨Z2950,Z7089,Z2950,Z2950⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4233 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z6464 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7328,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z999,Z4610,Z999,Z999⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5701,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u49 Z2529 49),Z6632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3296,Z7531,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨Z1039,(R (R Z5068 u15 15) u79 79),Z1039,Z1039⟩,⟨Z1824,Z5854,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6678,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R Z7703 u28 28),(R u65 Z226 65)⟩,⟨Z1212,(R (R Z5223 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u39 Z2002 39),(R Z6100 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2785,(R Z6873 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u106 Z492 106),Z3879,(R Z7836 u64 64),(R u106 Z492 106)⟩,⟨Z1403,Z5327,Z1403,Z1403⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨(R u106 Z2989 106),Z7146,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z906,Z4318,Z906,Z906⟩,⟨(R u93 Z1530 93),Z5507,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6506 u28 28),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3099,(R (R Z7352 u28 28) u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3405,Z7605,(R u65 Z63 65)⟩,⟨Z1101,Z5102,Z1101,Z1101⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨(R u56 Z2646 56),Z6724,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u72 Z277 72),Z3722,(R Z7721 u28 28),(R u72 Z277 72)⟩,⟨Z1316,(R (R Z5245 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6154,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6973 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4142,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1450,Z5358,Z1450,Z1450⟩,⟨(R u106 Z2280 106),(R Z6402 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3026,(R Z7204 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z934,Z4410,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5580,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),Z6572,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3182 u64 64),Z7390,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R (R Z7639 u28 28) u88 88),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z5162,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),Z6016,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2680 u120 120),(R Z6794 u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u39 Z316 39),Z3771,Z7778,(R u39 Z316 39)⟩,⟨Z1351,(R (R Z5267 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u106 Z2178 106),Z6202,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7033 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4207 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1476 29),Z5409,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3049,(R Z7271 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z982,Z4534,Z982,Z982⟩,⟨(R u80 Z1644 80),Z5638,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),Z6608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3242,(R Z7508 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3572,(R Z7668 u88 88),(R u12 Z150 12)⟩,⟨Z1187,(R (R Z5203 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u98 Z1961 98),Z6066,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u56 Z2746 56),(R Z6832 u28 28),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3847,(R Z7807 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1383 u28 28),(R (R Z5304 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨Z2961,Z7093,Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4242 u15 15) u79 79),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1497 93),Z5454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z6472 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3083,(R Z7335 u88 88),Z3083,Z3083⟩⟩,⟨⟨Z1008,Z4682,Z1008,Z1008⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6640,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3306,(R Z7538 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7572 u88 88),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5074,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5866,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6686 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3649,(R Z7707 u28 28),Z244⟩,⟨Z1254,(R (R Z5229 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R Z6122 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2791 56),Z6901,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u106 Z504 106),Z3883,Z7846,(R u106 Z504 106)⟩,⟨Z1407,Z5331,Z1407,Z1407⟩,⟨(R u12 Z2251 12),Z6378,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2994,Z7154,Z2994,Z2994⟩⟩,⟨⟨Z921,Z4330,Z921,Z921⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),(R Z6514 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3105,(R Z7369 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,Z7612,(R u65 Z67 65)⟩,⟨Z1111,Z5121,Z1111,Z1111⟩,⟨Z1854,(R Z5988 u28 28),Z1854,Z1854⟩,⟨Z2662,(R Z6753 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z284 72),Z3735,(R Z7725 u28 28),(R u72 Z284 72)⟩,⟨(R Z1330 u28 28),(R (R Z5249 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2122 109),(R Z6166 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2843 56),(R Z6987 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4178,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1460 u76 76),Z5368,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2297 45),Z6414,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,(R Z7231 u88 88),Z3032,Z3032⟩⟩,⟨⟨Z959,Z4426,Z959,Z959⟩,⟨(R u93 Z1594 93),Z5592,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2481 80),Z6580,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3199,(R Z7397 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7652 u88 88),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z5181,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6028 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2705,(R Z6806 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z332 72),Z3794,Z7789,(R u72 Z332 72)⟩,⟨Z1356,(R (R Z5274 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u106 Z2185 106),Z6218,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2921 113),Z7064,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,(R (R Z4213 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5421,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6445 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3054,Z7285,Z3054,Z3054⟩⟩,⟨⟨Z986,Z4550,Z986,Z986⟩,⟨(R Z1654 u88 88),Z5644,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6616,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3258,(R Z7513 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3589,(R Z7673 u88 88),(R Z164 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z1967 98),Z6074,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2754,(R (R Z6838 u28 28) u64 64),Z2754,Z2754⟩⟩,⟨⟨Z429,Z3857,(R Z7814 u64 64),Z429⟩,⟨Z1388,(R (R Z5311 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z2973,(R Z7106 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z830,(R (R Z4250 u15 15) u79 79),Z830,Z830⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z6480 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,(R Z7339 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z1018,Z4722,Z1018,Z1018⟩,⟨Z1789,Z5741,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6650 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3313,Z7542,Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7547,(R u1 Z6 1)⟩,⟨Z1029,(R (R Z5059 u15 15) u79 79),Z1029,Z1029⟩,⟨(R (R Z1812 u97 97) u103 103),Z5780,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z6658,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,Z3613,(R (R Z7681 u64 64) u88 88),Z183⟩,⟨Z1200,(R (R Z5213 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u39 Z1984 39),Z6084,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2778,Z6856,Z2778,Z2778⟩⟩,⟨⟨Z455,Z3868,(R Z7822 u64 64),Z455⟩,⟨Z1393,Z5317,Z1393,Z1393⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R u106 Z2982 106),(R Z7123 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4274,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5479,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R (R Z6489 u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3092,(R Z7345 u28 28),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7580 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5085,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1839 u34 34),Z5935,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2616 113),Z6696,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3677,(R Z7714 u28 28),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z6136,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u39 Z2803 39),(R Z6931 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u12 Z516 12),Z3963,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1412,Z5340,Z1412,Z1412⟩,⟨(R Z2263 u42 42),Z6388,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3011,Z7175,Z3011,Z3011⟩⟩,⟨⟨Z927,Z4362,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5550,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6524 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7377,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z7625,Z88⟩,⟨Z1121,Z5139,Z1121,Z1121⟩,⟨(R u98 Z1859 98),Z6002,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2670,(R Z6767 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z289 72),Z3759,Z7769,(R u72 Z289 72)⟩,⟨Z1344,(R (R Z5257 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6186 u88 88),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u56 Z2852 56),Z7009,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4194 u15 15) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1468 29),Z5381,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6424,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,(R Z7241 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z969,Z4490,Z969,Z969⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5614,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2494 49),Z6592,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3209,(R Z7500 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R (R Z7659 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1160,(R (R Z5194 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1946 u34 34),Z6046,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2720 113),(R Z6820 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3823,Z7799,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1374,(R (R Z5282 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2199,(R Z6246 u88 88),Z2199,Z2199⟩,⟨Z2942,Z7086,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4219 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),Z5437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6458 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7319 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z993,Z4586,Z993,Z993⟩,⟨(R u98 Z1750 98),Z5693,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2524 49),(R Z6626 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3291,(R Z7519 u28 28),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R Z7556 u64 64),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),(R (R Z5063 u15 15) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5810,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),Z6668,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R (R Z7687 u64 64) u88 88),(R u1 Z200 1)⟩,⟨Z1206,(R (R Z5220 u15 15) u79 79),Z1206,Z1206⟩,⟨(R u39 Z1998 39),Z6092,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2782 u120 120),Z6864,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z470 12),Z3876,(R Z7829 u64 64),(R u12 Z470 12)⟩,⟨Z1400,Z5324,Z1400,Z1400⟩,⟨Z2239,(R Z6358 u28 28),Z2239,Z2239⟩,⟨(R u106 Z2986 106),Z7139,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z894,Z4306,Z894,Z894⟩,⟨(R u93 Z1527 93),Z5500,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6500 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3096,(R Z7349 u28 28),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,(R Z7586 u28 28),(R u1 Z41 1)⟩,⟨Z1091,Z5092,Z1091,Z1091⟩,⟨(R u98 Z1847 98),Z5966,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2634 56),(R Z6712 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z273 u8 8),Z3684,(R Z7718 u28 28),(R Z273 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6146,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6952,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,⟨Z1444,Z5350,Z1444,Z1444⟩,⟨Z2273,(R Z6398 u64 64),Z2273,Z2273⟩,⟨Z3017,Z7184,Z3017,Z3017⟩⟩,⟨⟨Z931,Z4378,Z931,Z931⟩,⟨(R u29 Z1566 29),Z5575,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),(R (R Z6530 u28 28) u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3179 u64 64),Z7384,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R Z7636 u28 28) u88 88),(R u1 Z92 1)⟩,⟨Z1139,Z5156,Z1139,Z1139⟩,⟨Z1869,Z6010,Z1869,Z1869⟩,⟨(R Z2677 u120 120),Z6772,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z293,Z3763,(R Z7775 u64 64),Z293⟩,⟨Z1348,(R (R Z5263 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u106 Z2175 106),(R Z6192 u28 28),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7016,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4202 u15 15) u79 79),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1472 29),Z5405,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3046,Z7261,Z3046,Z3046⟩⟩,⟨⟨Z979,Z4510,Z979,Z979⟩,⟨(R u80 Z1638 80),Z5620,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2507 113),Z6602,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7505 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z7663 u88 88),(R u65 Z130 65)⟩,⟨Z1170,(R (R Z5198 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u98 Z1956 98),(R Z6056 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 Z2736 56),(R (R Z6828 u64 64) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3830,Z7803,(R u72 Z392 72)⟩,⟨Z1380,(R (R Z5300 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2214,(R Z6252 u28 28),Z2214,Z2214⟩,⟨Z2953,Z7090,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4234 u15 15) u79 79),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1494 93),Z5445,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z6466 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3079,(R Z7331 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z1001,Z4614,Z1001,Z1001⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5712,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2531 49),Z6634,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3297,Z7533,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7567 u28 28) u88 88),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R Z5070 u15 15) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z5856,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R (R Z7704 u28 28) u64 64),(R u65 Z227 65)⟩,⟨(R u56 Z1214 56),(R (R Z5224 u15 15) u79 79),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R Z2786 u120 120),Z6876,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u106 Z495 106),Z3880,(R Z7839 u64 64),(R u106 Z495 106)⟩,⟨Z1404,Z5328,Z1404,Z1404⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨Z2990,Z7148,Z2990,Z2990⟩⟩,⟨⟨Z907,Z4322,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5508,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R Z6508 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3101,Z7362,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,Z7606,(R u65 Z64 65)⟩,⟨Z1106,Z5112,Z1106,Z1106⟩,⟨Z1851,(R Z5982 u88 88),Z1851,Z1851⟩,⟨(R u56 Z2647 56),Z6748,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z281,Z3724,(R (R Z7722 u28 28) u64 64),Z281⟩,⟨Z1327,(R (R Z5246 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6156,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6974 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4146,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1452,Z5361,Z1452,Z1452⟩,⟨(R u106 Z2282 106),(R Z6404 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3029,Z7207,Z3029,Z3029⟩⟩,⟨⟨Z936,Z4414,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5584,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2478,Z6574,Z2478,Z2478⟩,⟨Z3195,(R Z7391 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R (R Z7640 u28 28) u88 88),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z5163,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6018,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2681,(R Z6795 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u39 Z319 39),Z3773,(R Z7781 u64 64),(R u39 Z319 39)⟩,⟨Z1353,(R (R Z5268 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6210,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7054,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4209 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5410,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3050,(R Z7277 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z983,Z4542,Z983,Z983⟩,⟨Z1645,Z5640,Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z6610,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3243,(R Z7509 u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3574,(R Z7669 u88 88),(R u12 Z155 12)⟩,⟨Z1191,(R (R Z5205 u15 15) u79 79),Z1191,Z1191⟩,⟨(R u98 Z1962 98),Z6068,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 Z2748 56),(R Z6833 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z7808,(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),(R (R Z5305 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨Z2964,(R Z7094 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4243 u15 15) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1498 93),Z5458,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R Z6474 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3084,(R Z7336 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R Z1011 u28 28),Z4686,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u39 Z1770 39),Z5723,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z6644,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3309,Z7539,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7573 u88 88),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),Z5076,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,Z5867,Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R Z6688 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3651,(R Z7708 u28 28),Z247⟩,⟨(R u29 Z1255 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6124 u88 88),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6905 u88 88),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u106 Z505 106),Z3884,(R Z7848 u64 64),(R u106 Z505 106)⟩,⟨Z1408,Z5334,Z1408,Z1408⟩,⟨(R u12 Z2252 12),Z6380,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2999,(R Z7157 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z922,Z4334,Z922,Z922⟩,⟨(R u93 Z1535 93),Z5537,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R Z6516 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7370,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3451,Z7614,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨(R u98 Z1855 98),Z5994,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2663,Z6755,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z285 72),Z3739,(R (R Z7726 u28 28) u64 64),(R u72 Z285 72)⟩,⟨(R Z1331 u28 28),(R (R Z5252 u15 15) u79 79),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 Z2128 109),(R Z6168 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2844 56),(R (R Z6991 u28 28) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4186,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1462 u76 76),Z5376,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2298 45),Z6416,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3034,(R Z7233 u88 88),Z3034,Z3034⟩⟩,⟨⟨Z960,Z4446,Z960,Z960⟩,⟨(R Z1604 u79 79),Z5593,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2482,Z6582,Z2482,Z2482⟩,⟨Z3205,(R Z7489 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7653 u88 88),(R u65 Z116 65)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u103 103),Z6030,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),(R Z6807 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3797,(R Z7790 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1357,(R (R Z5275 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2189,(R Z6232 u64 64),Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z7067 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4214 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),Z5425,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3055,Z7307,Z3055,Z3055⟩⟩,⟨⟨Z988,Z4566,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6618,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3259,(R Z7514 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3591,(R Z7674 u88 88),(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),(R (R Z5209 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z1968 98),Z6076,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2768,Z6848,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7818,(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5312 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2230,(R Z6289 u64 64),Z2230,Z2230⟩,⟨(R u106 Z2975 106),(R Z7110 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4251 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5464,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R Z6482 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3088,(R Z7340 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z1019,Z4727,Z1019,Z1019⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6651 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨(R Z3314 u120 120),Z7543,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R Z7551 u64 64),(R u1 Z7 1)⟩,⟨Z1030,(R (R Z5060 u15 15) u79 79),Z1030,Z1030⟩,⟨(R (R Z1813 u97 97) u103 103),Z5787,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3614,(R Z7683 u88 88),(R u72 Z186 72)⟩,⟨Z1202,(R (R Z5216 u15 15) u79 79),Z1202,Z1202⟩,⟨(R u39 Z1987 39),Z6086,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨Z459,Z3873,Z7823,Z459⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,⟨Z2983,(R (R Z7127 u28 28) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4278,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3093,(R Z7346 u28 28),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R Z7581 u28 28),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z5086,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u34 34),Z5954,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2617 113),(R Z6700 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3679,(R Z7715 u28 28),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2069 72),Z6138,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u39 Z2807 39),(R Z6948 u28 28),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4122 u15 15) u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1440,Z5346,Z1440,Z1440⟩,⟨(R u106 Z2269 106),Z6390,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3012,(R Z7176 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z928,Z4366,Z928,Z928⟩,⟨(R u29 Z1555 29),Z5557,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6525 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7378,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R Z7629 u64 64),(R u1 Z89 1)⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨(R u98 Z1860 98),Z6004,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2674,(R Z6768 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z290,Z3760,Z7770,Z290⟩,⟨Z1345,(R (R Z5258 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6188 u88 88),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u56 Z2853 56),Z7010,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4195 u15 15) u79 79),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1469 29),Z5385,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),Z6426,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3043,(R Z7243 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z970,Z4494,Z970,Z970⟩,⟨(R (R Z1630 u16 16) u64 64),Z5615,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6594,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3211,(R (R Z7501 u28 28) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R Z7660 u88 88),(R u65 Z127 65)⟩,⟨Z1161,(R (R Z5195 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R Z6821 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3826,Z7800,(R u72 Z386 72)⟩,⟨Z1375,(R (R Z5283 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2203,(R Z6247 u88 88),Z2203,Z2203⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4230 u15 15) u79 79),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6460 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3076 u28 28),(R Z7320 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z995,Z4587,Z995,Z995⟩,⟨(R u98 Z1751 98),Z5695,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2526 49),(R Z6628 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3293,(R Z7520 u28 28),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7559,(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),(R (R Z5064 u15 15) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6672 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z218,Z3618,(R Z7698 u28 28),Z218⟩,⟨(R u56 Z1208 56),(R (R Z5221 u15 15) u79 79),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z2000 39),Z6094,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2783 u120 120),Z6865,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),Z3877,Z7833,(R u12 Z471 12)⟩,⟨Z1401,Z5325,Z1401,Z1401⟩,⟨Z2240,(R Z6360 u28 28),Z2240,Z2240⟩,⟨Z2987,(R Z7144 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z900,Z4310,Z900,Z900⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6502 u28 28),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3097,(R Z7350 u28 28),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R Z7587 u28 28) u64 64),(R u1 Z43 1)⟩,⟨Z1095,Z5099,Z1095,Z1095⟩,⟨(R u98 Z1848 98),Z5974,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2639 56),Z6714,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u72 Z275 72),Z3716,(R Z7719 u28 28),(R u72 Z275 72)⟩,⟨Z1304,(R (R Z5242 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R Z2835 u120 120),(R Z6958 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,⟨Z1446,Z5351,Z1446,Z1446⟩,⟨Z2274,(R Z6400 u64 64),Z2274,Z2274⟩,⟨Z3018,(R Z7187 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z932,Z4386,Z932,Z932⟩,⟨(R u29 Z1568 29),Z5576,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R (R Z6532 u28 28) u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3180 u64 64),Z7386,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R (R Z7637 u28 28) u88 88),(R u1 Z99 1)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨Z2678,Z6775,Z2678,Z2678⟩⟩,⟨⟨Z298,Z3764,Z7776,Z298⟩,⟨Z1349,(R (R Z5265 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6198,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7017,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4203 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1473 29),Z5406,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R Z7264 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z980,Z4518,Z980,Z980⟩,⟨Z1639,Z5622,Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z6604,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z7506 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3568,(R (R Z7666 u64 64) u88 88),Z139⟩,⟨Z1172,(R (R Z5199 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u98 Z1957 98),(R Z6058 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 Z2737 56),(R Z6830 u28 28),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3842,Z7804,(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1381 u28 28),(R (R Z5301 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2218,Z6258,Z2218,Z2218⟩,⟨Z2957,Z7091,Z2957,Z2957⟩⟩,⟨⟨Z722,(R (R Z4235 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1495 93),Z5448,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z6468 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3080,(R (R Z7332 u28 28) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z1002,Z4618,Z1002,Z1002⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5714,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2549 113),Z6636,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3302,Z7534,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7570 u88 88),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R (R Z5071 u15 15) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z5860,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6681,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R Z7705 u28 28),(R u65 Z233 65)⟩,⟨(R u56 Z1216 56),(R (R Z5225 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2032 39),Z6114,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,(R Z6877 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z502,Z3881,Z7844,Z502⟩,⟨Z1405,Z5329,Z1405,Z1405⟩,⟨(R u12 Z2249 12),Z6372,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2991 106),(R Z7151 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z908,Z4323,Z908,Z908⟩,⟨(R u93 Z1532 93),Z5519,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6510 u28 28),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3102,Z7363,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3433,Z7608,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1107,Z5113,Z1107,Z1107⟩,⟨Z1852,(R Z5984 u88 88),Z1852,Z1852⟩,⟨Z2648,Z6751,Z2648,Z2648⟩⟩,⟨⟨Z282,Z3729,(R Z7723 u28 28),Z282⟩,⟨(R Z1328 u28 28),(R (R Z5247 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6158,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2839 u103 103),(R Z6975 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4166,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1454,Z5362,Z1454,Z1454⟩,⟨Z2285,(R Z6406 u28 28),Z2285,Z2285⟩,⟨Z3030,(R Z7216 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z941,Z4418,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5585,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2479 80),Z6576,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3197,(R Z7394 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R (R Z7641 u28 28) u88 88),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z5164,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6022,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6798,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3774,Z7785,(R (R Z321 u8 8) u15 15)⟩,⟨Z1354,(R (R Z5271 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6212,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2893,Z7055,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4210 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5411,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,Z7279,Z3051,Z3051⟩⟩,⟨⟨Z984,Z4546,Z984,Z984⟩,⟨(R u80 Z1648 80),Z5641,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2514 113),Z6612,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3245,(R Z7510 u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3575,(R Z7671 u88 88),(R u12 Z156 12)⟩,⟨Z1192,(R (R Z5206 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u98 Z1963 98),Z6070,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2749 56),(R Z6834 u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3855,Z7810,(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),(R (R Z5306 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,⟨(R Z2967 u42 42),Z7099,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4246 u15 15) u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6476 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3085,(R Z7337 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z1015 u28 28),Z4702,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u39 Z1771 39),Z5738,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2553 113),Z6646,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3311 u120 120),Z7540,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R Z7574 u88 88),(R u65 Z31 65)⟩,⟨Z1065,Z5078,Z1065,Z1065⟩,⟨Z1836,Z5868,Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6690,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,Z3656,(R Z7710 u28 28),Z255⟩,⟨(R u29 Z1260 29),(R (R Z5232 u15 15) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6126 u28 28),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6910,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z506 u76 76),Z3885,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5335,Z1409,Z1409⟩,⟨(R u12 Z2260 12),Z6382,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3005,(R Z7162 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z923,Z4346,Z923,Z923⟩,⟨(R u93 Z1536 93),Z5541,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6518 u28 28),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7373,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R Z7617 u64 64),(R u65 Z69 65)⟩,⟨Z1117,Z5125,Z1117,Z1117⟩,⟨(R u98 Z1856 98),Z5996,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2664,Z6756,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z286 72),Z3741,(R (R Z7729 u28 28) u64 64),(R u72 Z286 72)⟩,⟨(R Z1333 u28 28),(R (R Z5253 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6170,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u56 Z2846 56),Z7002,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4190 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1463 u76 76),Z5377,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2299 45),Z6418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3035,(R (R Z7237 u64 64) u88 88),Z3035,Z3035⟩⟩,⟨⟨Z962,Z4458,Z962,Z962⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,(R Z7490 u28 28),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R Z7654 u88 88),(R u65 Z117 65)⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6814,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3799,(R Z7793 u64 64),(R u72 Z380 72)⟩,⟨Z1358,(R (R Z5276 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨(R u113 Z2933 113),Z7082,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4215 u15 15) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3060,(R Z7308 u88 88),Z3060,Z3060⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5646,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6620,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3260,(R Z7515 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3593,(R (R Z7677 u64 64) u88 88),(R u72 Z174 72)⟩,⟨(R Z1197 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z1969 98),Z6078,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2769,Z6849,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7819,(R u65 Z440 65)⟩,⟨Z1390,Z5313,Z1390,Z1390⟩,⟨Z2232,(R Z6290 u64 64),Z2232,Z2232⟩,⟨Z2976,(R Z7111 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4254,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5467,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6484 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3089,(R Z7341 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z1023,Z4730,Z1023,Z1023⟩,⟨Z1800,Z5776,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6652 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3315 u120 120),Z7544,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42355 ok42355)
