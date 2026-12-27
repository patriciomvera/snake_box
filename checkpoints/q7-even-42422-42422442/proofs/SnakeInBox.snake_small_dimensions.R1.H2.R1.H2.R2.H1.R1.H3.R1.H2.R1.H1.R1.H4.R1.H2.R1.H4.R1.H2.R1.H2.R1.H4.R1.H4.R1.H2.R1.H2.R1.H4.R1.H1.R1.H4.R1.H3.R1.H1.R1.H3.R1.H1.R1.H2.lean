import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s30505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 8855256902879259574312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 118757658394672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 130852890460196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 17046683715) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418967) (lf 9150485876150976970798) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843421) (lf 76974940848136) (lf 1843421) (lf 1843421)) (node (lf 135805995245751) (lf 130855172161606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153933104447496) (lf 1080976068271767619) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581121) (lf 9150666042126304673878) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 7305649320498383061004) (lf 7986864231) (lf 7986864231)) (lf 9445881521099734106302)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 1130512367651176462) (lf 1925323) (lf 1925323)) (node (lf 62129722712141) (lf 1098959680723877908) (lf 62129722712141) (lf 62129722712141)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688745) (lf 8855446054063609479208) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 15838961772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 140748628820006) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 864785697394393132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11585104751533025017898) (lf 7896071253637961613364) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583272) (lf 134155988795496) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 352291) (lf 94569274638376) (lf 352291) (lf 352291)) (node (lf 1646725) (lf 85221278351368) (lf 1646725) (lf 1646725)) (node (lf 1908841) (lf 1153030365653811212) (lf 1908841) (lf 1908841)) (lf 141304224686305)) (node (node (lf 92919873962120) (lf 117661166649416) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040681671) (lf 1071941933398343700) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091597) (lf 8560027923010472411158) (lf 139104396091597) (lf 139104396091597)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043081) (lf 1130533262130511942) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662517) (lf 13288128560) (lf 16443662517) (lf 16443662517))) (node (node (lf 9530605704) (lf 1135002774548742190) (lf 9530605704) (lf 9530605704)) (node (lf 9224227824150015983770) (lf 9298239976024551850036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 9127198728) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933528) (lf 1153049061244076102) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 1098963530357309448) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404841) (lf 8707601871202370748430) (lf 132506789404841) (lf 132506789404841)) (lf 3416479)) (node (node (lf 8633859947400709554314) (lf 139652339056726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791060552) (lf 891802896575283236) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 127553416003606) (lf 69826438324271) (lf 69826438324271)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 13423108168) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319574692) (lf 9150593961442522431532) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827027) (lf 1044953871208480856) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 130849266335792) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 1116992774085738550) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 8265105225299742343240) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 1153030365385375752) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131228) (lf 1153051262549065832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952352403462) (lf 131953073193006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877768) (lf 972862741059141644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 1071934784022380558) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424537)) (node (node (lf 103915460010125) (lf 8264916056523206393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443400341) (lf 1130512369261789222) (lf 16443400341) (lf 16443400341)) (node (lf 16040911023) (lf 1153056754604359702) (lf 16040911023) (lf 16040911023)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 7379562412976084877352) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 129752774836272) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 7969885242734605287460) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624270987) (lf 819747502097350696) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 9298122879135705120814) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072797) (lf 7969633025762309292040) (lf 2072797) (lf 2072797)) (node (lf 135805189939383) (lf 15838576720) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153937533632520) (lf 1080981565829988419) (lf 153937533632520) (lf 153937533632520)) (node (lf 1441187619047702576) (lf 9150666047623862812768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (lf 141304359002361)) (node (node (lf 57727112241161) (lf 136351656640566) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1044920335231418382) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 127553281785876) (lf 68726792429613) (lf 68726792429613)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 9372062974519473537064) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288983) (lf 16375832692) (lf 6510288983) (lf 6510288983)) (node (lf 68727597867123) (lf 127554489745446) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 148437156880390) (lf 1080958479508570156) (lf 148437156880390) (lf 148437156880390)) (node (lf 1548443) (lf 9150485879449511854132) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 1153003977105915912) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956300021) (lf 134156257230956) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 125358017413252) (lf 891797947497889800) (lf 125358017413252) (lf 125358017413252)) (node (lf 66528037642313) (lf 8560262104693537964044) (lf 66528037642313) (lf 66528037642313)) (lf 141303956250817)) (node (node (lf 127554691580040) (lf 138551887888456) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966907023) (lf 16845553686) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 8781397859094644441110) (lf 139104127590573) (lf 139104127590573)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 136350381572163) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 8855301941074556616748) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930377) (lf 1107994370387132486) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 15838576688) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 918833290969448500) (lf 12013707411) (lf 12013707411)) (node (lf 532541) (lf 7527136373262611120182) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 1062968266563715152) (lf 1040507) (lf 1040507))) (node (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 698136016963354636) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1153012773601722382) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130531060825522212) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 135249997512726) (lf 132507192090799) (lf 132507192090799)) (lf 3293511))) (node (node (node (lf 2751537159) (lf 13690830915) (lf 2751537159) (lf 2751537159)) (node (lf 1098981675319459988) (lf 9372062976718496792620) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728715) (lf 1098997066737025112) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 1071975465952673840) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 900825483422752832) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 9298239987019668127816) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445)) (lf 9335178535360133824700)) (node (node (lf 100616656707719) (lf 100067638165556) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906183) (lf 1130533258238197772) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1153052356020912142) (lf 1925227) (lf 1925227)) (lf 3440925)) (node (node (lf 1062952877763674276) (lf 6715398561528040243240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2007257) (lf 1044926383417786406) (lf 2007257) (lf 2007257)) (node (lf 62129856946281) (lf 7969741127546529169444) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260774) (lf 9150485872852442087464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 138005219033136) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 8707836070477622345764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5167489035) (lf 1080956280485314600) (lf 5167489035) (lf 5167489035)) (node (lf 1107986125593821334) (lf 9150666020136072118318) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 6124985639985762959368) (lf 8523620447) (lf 8523620447)) (node (lf 9150697582724241866934) (lf 127557845188696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 156136825323532) (lf 1144031964036055126) (lf 156136825323532) (lf 156136825323532)) (node (lf 17248559293) (lf 9372081019704308629600) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 972854491231944716) (lf 15638257863) (lf 15638257863)) (lf 141304358969585)) (node (node (lf 57727649128457) (lf 112163071557696) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 140747891392526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 1153030366190682132) (lf 132507057873101) (lf 132507057873101)) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333661736) (lf 7379508371979579588652) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967257) (lf 2097307) (lf 8120967257) (lf 8120967257)) (node (lf 66528306044981) (lf 17181229094) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1171591) (lf 810743601377476654) (lf 1171591) (lf 1171591)) (node (lf 1564827) (lf 8265060178308352278580) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 8560027915313891016712) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456473) (lf 135256305746036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88253503491431971867082756) (lf 123156577386536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 972862740790706184) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487820872) (lf 6051207674188580175886) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 9482770506747171569856)) (node (node (lf 7181033515) (lf 131955086458956) (lf 7181033515) (lf 7181033515)) (node (lf 130855441318030) (lf 1071941933532561430) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368016167084) (lf 972859988790083606) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 9371846803936382615596) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1007709) (lf 127553751547984) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 2097200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 1135006070465912884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 8265105215404137693238) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 129751499767816) (lf 1925283) (lf 1925283)) (node (lf 2056435) (lf 1071984262045827152) (lf 2056435) (lf 2056435))) (node (node (lf 8412526037914533249156) (lf 139649520484396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899561) (lf 9530114062) (lf 136904835899561) (lf 136904835899561)) (lf 3293449)) (node (node (lf 90673421238059478307651620) (lf 138555109113976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 140747555340310) (lf 17114734831) (lf 17114734831)) (lf 3457357))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (node (lf 65424633159703) (lf 8855247898978539700270) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (node (lf 140204444672231) (lf 140753058463792) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959222418) (lf 1144019869408149568) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341871) (lf 9150548943038434689100) (lf 8523341871) (lf 8523341871)) (node (lf 2007269) (lf 1153052355618258952) (lf 2007269) (lf 2007269)) (lf 14093884496544902398014)) (node (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270217) (lf 1107970729880502284) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 738671705970737172) (lf 16040960235) (lf 16040960235)) (lf 3178789)) (node (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 1810581) (lf 1130534359494672422) (lf 1810581) (lf 1810581)) (node (lf 62129856913457) (lf 972867685371478052) (lf 62129856913457) (lf 62129856913457)) (lf 3408225)))) (node (node (node (node (lf 729663413244969092) (lf 3482023) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941189365801) (lf 8855401018067335692328) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571270) (lf 14496784472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 91264834207782) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 783720904101576748) (lf 13758472331) (lf 13758472331)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 666607517010395144) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 135254426697816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1835200) (lf 1144046257687216240) (lf 1835200) (lf 1835200)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015)) (lf 141304358904001)) (node (node (lf 92919941079177) (lf 136352327729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 10403086356) (lf 15906611405) (lf 15906611405)) (node (lf 130307900154029) (lf 1153049057888632852) (lf 130307900154029) (lf 130307900154029)) (lf 3260721))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 972886381565771846) (lf 14564384969) (lf 14564384969)) (node (lf 16712114419) (lf 1071947978161913894) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597722761) (lf 918829992434565166) (lf 9597722761) (lf 9597722761)) (node (lf 2056371) (lf 9371909858729212428340) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 747672310303211528) (lf 843877) (lf 843877)) (node (lf 141303956185305) (lf 1062958370958999622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 1062934733338279944) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 6125057700878335901710) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195139)) (node (node (lf 15772000427) (lf 123159664394326) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 90170355744804) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 140747555078166) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 8855401020266358947884) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 134150821412944) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 140750776483888) (lf 2023543) (lf 2023543))) (node (node (lf 434197) (lf 918834384642531382) (lf 434197) (lf 434197)) (node (lf 12953559221) (lf 8855401031261475225664) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 17180983304) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050138345532) (lf 140753461166160) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30239724199943) (lf 109962840309806) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852041) (lf 10403020812) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 17181032462) (lf 132506789159081) (lf 132506789159081)) (lf 3211535)) (node (node (lf 90673421238059478307602444) (lf 7084324435803647606824) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443449555) (lf 137999849750566) (lf 16443449555) (lf 16443449555)) (node (lf 140203773485231) (lf 1153040261929697302) (lf 140203773485231) (lf 140203773485231)) (lf 3211601))) (node (node (node (lf 13490266249) (lf 16643981379) (lf 13490266249) (lf 13490266249)) (node (lf 11437512784544503480342) (lf 9150404811357684154414) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794717) (lf 1071986464089030764) (lf 794717) (lf 794717)) (node (lf 136905775440055) (lf 140753461166128) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1543675913) (lf 1135017065582231619) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 9371954907919625748556) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 82472767504396) (lf 7449944167) (lf 7449944167)) (lf 141304358953183)) (node (node (lf 8486322021408760414342) (lf 138550545711156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181279307) (lf 1130494775464869902) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 91269397528596) (lf 16040943787) (lf 16040943787)) (lf 3162407)) (node (node (lf 61026184060967) (lf 6715425583125804515368) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254343) (lf 108862053597232) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722499121) (lf 11006509092) (lf 62129722499121) (lf 62129722499121)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 91277957943850287122169870) (lf 9150404808059149271080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 138003205521456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 134151425392676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476770955) (lf 774711505823563816) (lf 11476770955) (lf 11476770955)) (node (lf 105015642742935) (lf 9298059828740921819182) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 7969624018563054534664) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323415) (lf 17181491270) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056275651919880) (lf 1135019267223158860) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047702576) (lf 9372026971011221946454) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927751) (lf 7969732107153134878732) (lf 7449927751) (lf 7449927751)) (lf 9445881521099733975230)) (node (node (lf 57727112241189) (lf 117659958689846) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 85221681266702) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 108861583835156) (lf 68727060930637) (lf 68727060930637)) (lf 3424553))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 9298167911833444024360) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 16846258284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 108862791794726) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 7305586267904576503816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 135255500439656) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 1876173) (lf 137997836484616) (lf 1876173) (lf 1876173)) (node (lf 62129454227529) (lf 972854491232206860) (lf 62129454227529) (lf 62129454227529)) (lf 141304224686273)) (node (node (lf 127554691580068) (lf 123158724870216) (lf 127554691580068) (lf 127554691580068)) (node (lf 13624729743) (lf 140747891441684) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091565) (lf 747680004737122326) (lf 139104396091565) (lf 139104396091565)) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 16308920467) (lf 8855256905078282829868) (lf 16308920467) (lf 16308920467)) (node (lf 15101272265) (lf 1071965573368102982) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 655408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 972852292208689160) (lf 1925349) (lf 1925349)) (node (lf 1153058410315186392) (lf 1153051260267364422) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125905424130181) (lf 109962706092076) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430036103) (lf 1130537656016338952) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915977) (lf 91268994875406) (lf 136904835915977) (lf 136904835915977)) (lf 3449251)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 1513271052884082760) (lf 1130512369127571492) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13503521126143666995246) (lf 129752439291926) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319574676) (lf 9298167914032467279916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827019) (lf 1130531064315183192) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 17180524592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 9150548940839411433544) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 972852292208951304) (lf 15906709733) (lf 15906709733)) (lf 9445872513900345131196)) (node (node (lf 100617059377319) (lf 136351119769646) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 1044920335097200652) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 140747018469390) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490073)) (node (node (lf 130304812884133) (lf 9150359772062875484200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810649) (lf 91269867634726) (lf 1810649) (lf 1810649)) (node (lf 17114718383) (lf 747687701318516772) (lf 17114718383) (lf 17114718383)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 131404458746023) (lf 7896107275837910876200) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415303) (lf 138004547862576) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 8560181053094384680996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 9371909855430677545006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 8707502788712033533960) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363734) (lf 15972810832) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269907) (lf 1117010366271782998) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 9298240000213807661152) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 9395634188) (lf 6912794663) (lf 6912794663)) (lf 141304359002353)) (node (node (lf 26940786647049) (lf 138550679928886) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 1071941932995690510) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 129752305074196) (lf 68726792233005) (lf 68726792233005)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 9372080988917983051816) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401673) (lf 16846323828) (lf 5973401673) (lf 5973401673)) (node (lf 66528306159669) (lf 130853024677926) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222795) (lf 1116987276527599660) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 9298059832039456702516) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 738665108900970504) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554793) (lf 135255768875116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8707836057283482812428) (lf 66528037642281) (lf 66528037642281)) (lf 141303956119745)) (node (node (lf 127554691563656) (lf 139651399532616) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040648847) (lf 891797948437413910) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 1153012774138593302) (lf 130307497500845) (lf 130307497500845)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 7527172396562072010796) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454570696) (lf 140750777180230) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641205941) (lf 15972810800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161191059) (lf 918833285130903604) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 7896071254737473241142) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 9127460872) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 1071975465952673872) (lf 1007723) (lf 1007723))) (node (node (lf 6641602578041397330052) (lf 131952938975276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852103) (lf 698139315498287116) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388489) (lf 78070694674446) (lf 132506789388489) (lf 132506789388489)) (lf 3178761)) (node (node (lf 59926672416805) (lf 136355548954736) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761491) (lf 1062939682415673380) (lf 1761491) (lf 1761491)) (node (lf 140203907735783) (lf 17181098006) (lf 140203907735783) (lf 140203907735783)) (lf 3342663))) (node (node (node (lf 4899020807) (lf 14362001475) (lf 4899020807) (lf 4899020807)) (node (lf 1499191) (lf 9372080991117006307372) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 1108004265991782488) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 1108004263508508720) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145159) (lf 1080969474624847936) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 9372026963314640552008) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 8707836055084459556872) (lf 16443613413) (lf 16443613413)) (lf 2089087)) (node (node (lf 127005875314855) (lf 105565196386356) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 1071941932861472780) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 675621311187435540) (lf 7449976939) (lf 7449976939)) (lf 3473693)) (node (node (lf 1062944631225090188) (lf 7084333443002902364200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777813) (lf 1130531060959739942) (lf 1777813) (lf 1777813)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 9298059825442386935848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 16845946950) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663541484) (lf 8781695104366632828964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5167751181) (lf 1116985077504344104) (lf 5167751181) (lf 5167751181)) (node (lf 1107989974220062870) (lf 9372026949020989390894) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 666607514862911496) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957162926262) (lf 129756868477016) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 156136825651220) (lf 1135030262339436640) (lf 156136825651220) (lf 156136825651220)) (node (lf 140750441922748) (lf 9372081032898448162936) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 140746883989516) (lf 15638257831) (lf 15638257831)) (lf 141304358969569)) (node (node (lf 10920688686960707141640) (lf 117660629778496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12249124504285601153036) (lf 738675560972320788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873069) (lf 972858889278717972) (lf 132507057873069) (lf 132507057873069)) (lf 3457327))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 2097403) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250681444) (lf 1153030367398641702) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1433743) (lf 819750800632234030) (lf 1433743) (lf 1433743)) (node (lf 2056383) (lf 8855355988668131672116) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 747672308155727880) (lf 17248821469) (lf 17248821469)) (node (lf 141303956283625) (lf 17181868148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274378863047984037892) (lf 131952670539816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1130522262853320712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820840) (lf 6124994650483552600078) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 9482770504547611443392)) (node (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783528078) (lf 140747891458070) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 1044917583901753366) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 7896125292435443646508) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 138004279394384) (lf 778315) (lf 778315)) (node (lf 16980549813) (lf 972886377069330480) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 9371909859828724056118) (lf 499757) (lf 499757)) (node (lf 1990819) (lf 130851011411976) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 140753058463824) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 98967723868206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 747682759690207244) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 118756785979406) (lf 128108474212521) (lf 128108474212521)) (lf 3326217)) (node (node (lf 90673421184014633310388236) (lf 139654620758136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 1107975678689460260) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8560262110191096102934) (lf 140203907735727) (lf 140203907735727)) (lf 3490125))) (node (node (node (lf 13490004103) (lf 16107462768) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503578662) (lf 9297969756748374245422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956932425629850) (lf 1071984265065775208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672215) (lf 1071986461069115440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870385950048390) (lf 918844280247222339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 8855446073854818779212) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 1153056753664835592) (lf 16443547813) (lf 16443547813)) (lf 14093884496544365527102)) (node (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012041) (lf 698140415144149006) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091)) (lf 3195173)) (node (node (lf 26941189349415) (lf 9150368779262130241576) (lf 26941189349415) (lf 26941189349415)) (node (lf 2007189) (lf 140748629696550) (lf 2007189) (lf 2007189)) (node (lf 62129856716849) (lf 1044925280483147812) (lf 62129856716849) (lf 62129856716849)) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 9150548923247225389096) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 16846094424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 972868784883105830) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 810742501865848876) (lf 11610988677) (lf 11610988677)) (node (lf 516147) (lf 9371765743541136310324) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 8559955857719852957704) (lf 1827031) (lf 1827031)) (node (lf 66528440393817) (lf 17181638744) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1335331) (lf 1135043456478969976) (lf 1335331) (lf 1335331)) (node (lf 1679561) (lf 1130493675550572552) (lf 1679561) (lf 1679561)) (node (lf 16577781959) (lf 17181016076) (lf 16577781959) (lf 16577781959)) (lf 141304224751857)) (node (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738445) (lf 9933119508) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 6125057705276382412822) (lf 139104396091621) (lf 139104396091621)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 9297969755648862617644) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 1044943975603830854) (lf 16711885015) (lf 16711885015)) (node (lf 136905641320629) (lf 140748629082150) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171597) (lf 1008901984982138926) (lf 1171597) (lf 1171597)) (node (lf 1400987) (lf 8855446060660679245876) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 7969741112153366380552) (lf 876645) (lf 876645)) (node (lf 9445854497302812360920) (lf 140750776565830) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95119098552453) (lf 95669054717996) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 1130533257969762312) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 738668407435853838) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3219847)) (node (node (lf 11745452171) (lf 131955757547606) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 137999715532836) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 9150548925446248644652) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 138005084799056) (lf 1810635) (lf 1810635)) (node (lf 69827109511271) (lf 118753162035248) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12147925139) (lf 963870386754863158) (lf 12147925139) (lf 12147925139)) (node (lf 12953559213) (lf 9150548936441364922432) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 891787498379329544) (lf 7047258149) (lf 7047258149)) (node (lf 114852565098911132447113276) (lf 140753998102608) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628540203047) (lf 112161863598126) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 16845471756) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1153030365788028942) (lf 136904835670185) (lf 136904835670185)) (lf 3244303)) (node (node (lf 95119232770189) (lf 7379472340983537303592) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352149) (lf 11141341222) (lf 14564352149) (lf 14564352149)) (node (lf 16040943791) (lf 1153049058022850582) (lf 16040943791) (lf 16040943791)) (lf 3244369))) (node (node (node (lf 900812293645844612) (lf 16912769148) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730988573316399126) (lf 9371765740242601426990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 1130534364192292972) (lf 8389369933) (lf 8389369933)) (node (lf 136905775308983) (lf 13288210502) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5972877333) (lf 963882481382768716) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 6125057699778824273932) (lf 7986815079) (lf 7986815079)) (lf 141304358953151)) (node (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 137998239137806) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 9932505108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211559)) (node (node (lf 61026184060943) (lf 8264952085320225423400) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 138001997414448) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 118758262374436) (lf 62129454063665) (lf 62129454063665)) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 9297978760649094119464) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 127553751547952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 135250937036836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 783718705078321192) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322663) (lf 9371846805035894243374) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980386013) (lf 1152998479547695112) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323383) (lf 14496235600) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153937533648916) (lf 1144026466477916236) (lf 153937533648916) (lf 153937533648916)) (node (lf 1441187619047702576) (lf 9298276023513268551766) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 8560027917512914272268) (lf 7449927719) (lf 7449927719)) (lf 9445881521099197104318)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246155) (lf 137998239399950) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 9932767252) (lf 68727060930605) (lf 68727060930605)) (lf 3457321))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 9150666016837537234984) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 15973179502) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 11140726822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 148435076464646) (lf 918828892922937388) (lf 148435076464646) (lf 148435076464646)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 675614716265152520) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988264484952) (lf 17181769832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (node (lf 1679493) (lf 10402988040) (lf 1679493) (lf 1679493)) (node (lf 66527500738633) (lf 1062926485121794060) (lf 66527500738633) (lf 66527500738633)) (lf 141304224555201)) (node (node (lf 1044928033423917192) (lf 131954818023496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040681615) (lf 747682760361295894) (lf 16040681615) (lf 16040681615)) (node (lf 132507057627309) (lf 91269531746326) (lf 132507057627309) (lf 132507057627309)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 7896071249239915102252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 1130534361642156102) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 14496235568) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 819754099167117364) (lf 3422724115) (lf 3422724115)) (node (lf 4362575925) (lf 9372062981116543303732) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1044909887320358920) (lf 1990885) (lf 1990885)) (node (lf 1153058410180968664) (lf 1153056757825585222) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 1130538755527983112) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 747675608838094862) (lf 136904835915945) (lf 136904835915945)) (lf 3482023)) (node (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271053890756684) (lf 972867689868099620) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203907735787) (lf 130851950936086) (lf 140203907735787) (lf 140203907735787)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 13690830883) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 9150666019036560490540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 1071975468972752984) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 1044953867785797680) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838921751) (lf 1135007169977540662) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1044909887320621064) (lf 16443580645) (lf 16443580645)) (lf 9445872513900345000124)) (node (node (lf 96218610196615) (lf 138550143057966) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012103) (lf 1130531059214909452) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 8781623034677966864398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375389)) (node (node (lf 130303739076749) (lf 9371720700947792756776) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482329) (lf 137999850012710) (lf 16443482329) (lf 16443482329)) (node (lf 9372026984762366017710) (lf 91270471270436) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 8265042157312772997160) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 138004682096688) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837160) (lf 8707755005684329529380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 918826693899681832) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 9150593962542034059310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 8781289765007005958152) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 16375513168) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 1135024764781297750) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 9298276029010826690656) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040927463) (lf 891789696731316236) (lf 16040927463) (lf 16040927463)) (lf 141304359002337)) (node (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504266) (lf 1130534357884059662) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016382146554406048989228) (lf 130851816718356) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391789))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 11216124826914795126824) (lf 7379481350381815316524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120901719) (lf 16510050422) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867109) (lf 134151559610406) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171595) (lf 1135001675037114412) (lf 1171595) (lf 1171595)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 90169080578056) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 17181802604) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 85221278613512) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129453998121) (lf 1153049057351761932) (lf 62129453998121) (lf 62129453998121)) (lf 9482770506747171700960)) (node (node (lf 1400875) (lf 117661435084876) (lf 1400875) (lf 1400875)) (node (lf 130856783528134) (lf 85222218137622) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127393965) (lf 10066722838) (lf 139104127393965) (lf 139104127393965)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 11544059948) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 8855337969871575646252) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778333) (lf 118757658394704) (lf 778333) (lf 778333)) (node (lf 16712114357) (lf 16375513136) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 963869287243235380) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 9150485880549023481910) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 140751984590928) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113757855906) (lf 136350985551916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874311) (lf 698140415009931276) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 972855590743572494) (lf 132506789388457) (lf 132506789388457)) (lf 3211529)) (node (node (lf 59926672416781) (lf 138554572243056) (lf 59926672416781) (lf 59926672416781)) (node (lf 1990867) (lf 1130533259848810532) (lf 1990867) (lf 1990867)) (node (lf 16175194343) (lf 1153030366324899862) (lf 16175194343) (lf 16175194343)) (lf 3457353))) (node (node (node (lf 4899282953) (lf 15033172003) (lf 4899282953) (lf 4899282953)) (node (lf 65424633258023) (lf 7379508373079091216430) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728667) (lf 1130538760896692312) (lf 1728667) (lf 1728667)) (node (lf 136905775538391) (lf 1062977062656868400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100065692762246) (lf 1116998271643877440) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228309039) (lf 9372062992111659581512) (lf 4228309039) (lf 4228309039)) (node (lf 1941733) (lf 8781623031379431981064) (lf 1941733) (lf 1941733)) (lf 14093884496544902529118)) (node (node (lf 127004935774343) (lf 109963242962996) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 1130534357749841932) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 82473304375316) (lf 7449960491) (lf 7449960491)) (lf 3490077)) (node (node (lf 1062952877763674252) (lf 7379481348182792060968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449493) (lf 1062940781927301158) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946225) (lf 11006246948) (lf 62129856946225) (lf 62129856946225)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 9371846801737359360040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976533143) (lf 1269840) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663541480) (lf 9076843009546522525732) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797121270128132100) (lf 1134999476013858856) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 9372080992216517935150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 81372987424776) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 130856380121176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 156136825651212) (lf 1144037461594194016) (lf 156136825651212) (lf 156136825651212)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 9395896332) (lf 16577847527) (lf 16577847527)) (lf 141304358969537)) (node (node (lf 10920940888539839889416) (lf 123158187999296) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906480331) (lf 747682760227078164) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 140747421122580) (lf 139104127639757) (lf 139104127639757)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 108862053679174) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13724918087124272316468) (lf 972868784883367974) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 9150503893848021368884) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 91268592222216) (lf 17248821465) (lf 17248821465)) (node (lf 141303956283609) (lf 972886377069412422) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88255274414891845003001860) (lf 136350717116456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1044920334828765192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807456308923179341512744) (lf 675618012652552206) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9482761497348356702400)) (node (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 130856783495310) (lf 140754333909014) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368015970476) (lf 1071939182068629526) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 8265060173910305767468) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844770111562) (lf 130852286480464) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16443547829) (lf 1062958370958917680) (lf 16443547829) (lf 16443547829))) (node (node (lf 172051) (lf 900819991971561526) (lf 172051) (lf 172051)) (node (lf 8389107757) (lf 9298167919530025418806) (lf 8389107757) (lf 8389107757)) (node (lf 1089999768121016482) (lf 134149546344456) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2072701) (lf 1071986461069115472) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 85221546786828) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 130851414065166) (lf 136905372803273) (lf 136905372803273)) (lf 3195149)) (node (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309182611) (lf 140748495478820) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 8707836062781040951318) (lf 16175194287) (lf 16175194287)) (lf 3539277))) (node (node (node (lf 11342520453) (lf 16107044931) (lf 11342520453) (lf 11342520453)) (node (lf 11437512784544503578646) (lf 7379517380278345973806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 1130534363923857512) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 140753326932016) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959222406) (lf 1080973869248479299) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575599) (lf 9150593979034708475980) (lf 12953575599) (lf 12953575599)) (node (lf 1876133) (lf 6051171644292049518604) (lf 1876133) (lf 1876133)) (lf 115457101795695841518534718)) (node (node (lf 8486322024707362447522) (lf 131953475846196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874296258696) (lf 738675560569667598) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726059) (lf 7305649324896429572116) (lf 15906726059) (lf 15906726059)) (lf 3227941)) (node (node (lf 26941189349391) (lf 9297942731852075089960) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854691476) (lf 1269808) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722695761) (lf 140748494602276) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 62125695688749) (lf 9298122875837170237480) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 15570526312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 1044926379994775590) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472325) (lf 819749701120606252) (lf 13758472325) (lf 13758472325)) (node (lf 516139) (lf 7379562419573154644020) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 6124994647185017716744) (lf 17114587351) (lf 17114587351)) (node (lf 66528440295513) (lf 129757942218856) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 303139) (lf 1144050653250650179) (lf 303139) (lf 303139)) (node (lf 13758963845) (lf 747682759421771784) (lf 13758963845) (lf 13758963845)) (node (lf 16577781927) (lf 7969885229540465754124) (lf 16577781927) (lf 16577781927)) (lf 141304224751841)) (node (node (lf 128104447402121) (lf 139650862661696) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 16845537300) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823949) (lf 90170020102166) (lf 132507057823949) (lf 132507057823949)) (lf 3277107))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509769) (lf 1130531063107223622) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 8781623047872106397734) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171593) (lf 1080959579020197934) (lf 1171593) (lf 1171593)) (node (lf 2056363) (lf 9150593965840568942644) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 8781397851398063046664) (lf 843811) (lf 843811)) (node (lf 1153058410315284712) (lf 8560262136579375169606) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1071941932593037320) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 90169483231246) (lf 136905372803303) (lf 136905372803303)) (lf 3227907)) (node (node (lf 15772016811) (lf 136353804124246) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192781) (lf 11007123492) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 10066984982) (lf 62129856929839) (lf 62129856929839)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 9298122878036193493036) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 138005219033168) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 127550328799280) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147925125) (lf 1008906383028650038) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 9298122889031309770816) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 7969885227341442498568) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719085) (lf 8707908156658962727000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811084653856798556166) (lf 117659421818926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 891797947766325260) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 972855590743834638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293455)) (node (node (lf 130303739125925) (lf 7527046293573482151976) (lf 130303739125925) (lf 130303739125925)) (node (lf 2007251) (lf 16845684774) (lf 2007251) (lf 2007251)) (node (lf 17114718439) (lf 1153052356557783062) (lf 17114718439) (lf 17114718439)) (lf 3293521))) (node (node (node (lf 1006739467) (lf 16912449603) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 8855301942174068244526) (lf 100617327796375) (lf 100617327796375)) (node (lf 761933) (lf 1108016360619688046) (lf 761933) (lf 761933)) (node (lf 140204310421719) (lf 118760544075846) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972877321) (lf 1008918477656555596) (lf 5972877321) (lf 5972877321)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 738667307924226060) (lf 7047274567) (lf 7047274567)) (lf 141304358887615)) (node (node (lf 1384489) (lf 105565330604086) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 16845488142) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 972858889278455828) (lf 1941613) (lf 1941613)) (lf 3227943)) (node (node (lf 61026049810471) (lf 7379517376979811090472) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 10402529328) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992464) (lf 127554355527716) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195235))))) (node (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 9371765736944066543656) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 138004279394352) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363565) (lf 17181212708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11476787339) (lf 810740302842593320) (lf 11476787339) (lf 11476787339)) (node (lf 135802505322647) (lf 8855401021365870575662) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810637) (lf 78074452492296) (lf 1810637) (lf 1810637)) (node (lf 140204310192311) (lf 15570108496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 153937533648904) (lf 1080981569252753494) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 9372081014206750490710) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 1153011673955860492) (lf 7986798663) (lf 7986798663)) (lf 9408965512754617893054)) (node (node (lf 57727649128487) (lf 131953610063926) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 972862741193359374) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 118757188632596) (lf 62129722466349) (lf 62129722466349)) (lf 3506473))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672361) (lf 9298275998224501112872) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 16846274670) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 118758396592166) (lf 2007157) (lf 2007157))) (node (node (lf 1215997189164187654) (lf 963864889196724268) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 8559964864919107715080) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267224) (lf 130857722298476) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 1876101) (lf 16845438984) (lf 1876101) (lf 1876101)) (node (lf 57731139051561) (lf 140746884251660) (lf 57731139051561) (lf 57731139051561)) (lf 141303956250849)) (node (node (lf 1044928033423917192) (lf 136352864600136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845511) (lf 10403102742) (lf 16040845511) (lf 16040845511)) (node (lf 139104127590605) (lf 7305658333195195957270) (lf 139104127590605) (lf 139104127590605)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1098987171132375110) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028021) (lf 15570108464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 9372080995515052818484) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 140746615554056) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 1044953867785797712) (lf 1024123) (lf 1024123))) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 140747891343368) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608430249) (lf 7969741115451901263886) (lf 128108608430249) (lf 128108608430249)) (lf 3514795)) (node (node (lf 24741897609229) (lf 138553498501216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890756680) (lf 1044925283906158628) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194347) (lf 134150485868566) (lf 16175194347) (lf 16175194347)) (lf 3227975))) (node (node (node (lf 1122313) (lf 13691543628) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 9372026947921477763116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1130534362850115672) (lf 1826971) (lf 1826971)) (node (lf 69826975162455) (lf 1062968266563715120) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832446984211) (lf 1144014371850010678) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592311) (lf 9150666034429723279432) (lf 4362592311) (lf 4362592311)) (node (lf 1908965) (lf 140746615816200) (lf 1908965) (lf 1908965)) (lf 9445872513899808129212)) (node (node (lf 127005338443943) (lf 139649654702126) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512009) (lf 1062934733606715404) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052578913616040) (lf 1153049057485979662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391773)) (node (node (lf 846771849111306380) (lf 6641611585233067819048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832836757) (lf 972868789379727398) (lf 14832836757) (lf 14832836757)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 8855337967672552390696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 138005084799024) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011731837160) (lf 8560262117887677497380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3020005387) (lf 1008898686447255592) (lf 3020005387) (lf 3020005387)) (node (lf 1107989974220161174) (lf 9298167915131978907694) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 1152999579059339272) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 2097232) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 156134677839884) (lf 1135024762163740739) (lf 156134677839884) (lf 156134677839884)) (node (lf 17248559295) (lf 9372063005305799114848) (lf 17248559295) (lf 17248559295)) (node (lf 16577798375) (lf 76971183046668) (lf 16577798375) (lf 16577798375)) (lf 141304359002305)) (node (node (lf 57727112224777) (lf 109964048269376) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458444) (lf 1107970730014720014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104396091627) (lf 17181081620) (lf 139104396091627) (lf 139104396091627)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333678120) (lf 7895990184446622285868) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510288969) (lf 16846340214) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 135251071254566) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 7896125296833490157620) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 7969732104954111623176) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299993) (lf 134156391448686) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 137997836746760) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500509225) (lf 81373390077966) (lf 66527500509225) (lf 66527500509225)) (lf 9482770506747171700928)) (node (node (lf 3154485291) (lf 123158993305676) (lf 3154485291) (lf 3154485291)) (node (lf 122059348295822) (lf 972862741730230294) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368016167116) (lf 891795194289455126) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 11543273516) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785684) (lf 9298059827641410191404) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761939) (lf 138003205521488) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 16509747248) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 1080962877555081268) (lf 14161207443) (lf 14161207443)) (node (lf 499765) (lf 8265060179407863906358) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 1062977062656868432) (lf 2089211) (lf 2089211))) (node (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 140747018207246) (lf 136904835899593) (lf 136904835899593)) (lf 3227913)) (node (node (lf 59926403915789) (lf 139654083887216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 1071946881670430756) (lf 1728659) (lf 1728659)) (node (lf 132507192058031) (lf 972859988790345750) (lf 132507192058031) (lf 132507192058031)) (lf 3391821))) (node (node (node (lf 9740205152082650513412) (lf 15033720928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65425170161703) (lf 8264952088618760306734) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056395) (lf 140751984877656) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 1071984262045827120) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117657878806662) (lf 1135012670153392192) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341879) (lf 9372081006510169096264) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901)) (lf 14093884496544902529086)) (node (node (lf 100617059360903) (lf 112162266251316) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143177) (lf 1098963530625744908) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 675621313334919188) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3522845)) (node (node (lf 1062952877763625100) (lf 8264925063722461151272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2007261) (lf 1071947981182058534) (lf 2007261) (lf 2007261)) (node (lf 62129856913489) (lf 891802890870849572) (lf 62129856913489) (lf 62129856913489)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 8265060171711282511912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 2056272) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753663525096) (lf 11140464678) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11610988683) (lf 1144006675268616232) (lf 11610988683) (lf 11610988683)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 7305577260705321746440) (lf 1843423) (lf 1843423)) (node (lf 2039929) (lf 134154915053656) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 1135039058432458864) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 698136016694919176) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047)) (lf 141304358904033)) (node (node (lf 10920940892388331913224) (lf 131954281152576) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13758980237) (lf 137998641790996) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639725) (lf 8560262109091584475156) (lf 139104127639725) (lf 139104127639725)) (lf 3244337))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 92487031301390908245950482) (lf 8264952087519248678956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 138001997496390) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028083) (lf 1044926379995037734) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 900815593925050414) (lf 11745222791) (lf 11745222791)) (node (lf 1466523) (lf 9298077846437966217268) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 7305658325498614562824) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 136905641238745) (lf 1044943972181082182) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052551) (lf 1130531058946473992) (lf 14430052551) (lf 14430052551)) (node (lf 108807751456828358694338600) (lf 8781325797102559870990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162371)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 747687708499165220) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298226494919463764140) (lf 1107967979624464406) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 8855355984270085161004) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 138004682096720) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 1107994367903711280) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 172037) (lf 918834390481076278) (lf 172037) (lf 172037)) (node (lf 1024061) (lf 9371954895824997842998) (lf 1024061) (lf 1024061)) (node (lf 7315726437) (lf 135249057988616) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675216444) (lf 140753326932048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 30239724216359) (lf 105564793733166) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 137998104920076) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803241) (lf 135249460641806) (lf 136905372803241) (lf 136905372803241)) (lf 3244301)) (node (node (lf 90673421238057828838834188) (lf 6420241649148895789096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777875) (lf 91269867372582) (lf 1777875) (lf 1777875)) (node (lf 17114718443) (lf 8781623039076013375510) (lf 17114718443) (lf 17114718443)) (lf 3178833))) (node (node (node (lf 13490004101) (lf 16644333688) (lf 13490004101) (lf 13490004101)) (node (lf 11437512780695877238806) (lf 7896026214343152943150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389402717) (lf 140753058881640) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 1108016358136594480) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963870385950048390) (lf 1135017068199903304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 9298167931624653324364) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 666609713886167052) (lf 1892455) (lf 1892455)) (lf 141304358953199)) (node (node (lf 8486285992611741450374) (lf 136351522422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8560027921910960783380) (lf 16040943819) (lf 16040943819)) (lf 3309861)) (node (node (lf 26941189316623) (lf 9371729708147047514152) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 2056240) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 108862657576996) (lf 62129722695729) (lf 62129722695729)) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 9371909852132142661672) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 16846225512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 1107976775717486630) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758734477) (lf 819749694678155308) (lf 13758734477) (lf 13758734477)) (node (lf 417835) (lf 7527136372163099492404) (lf 417835) (lf 417835)) (node (lf 2089183) (lf 675614714117668872) (lf 2089183) (lf 2089183)) (node (lf 66528306077785) (lf 130857453863016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 1876169) (lf 1130494775062216712) (lf 1876169) (lf 1876169)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959)) (lf 141304224751809)) (node (node (lf 128104447385737) (lf 112163608428616) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 85222083919892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 7305649325995941199894) (lf 132507057823917) (lf 132507057823917)) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 1062958374113345606) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576181) (lf 1153052357631524902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155209) (lf 1116988376039227438) (lf 1155209) (lf 1155209)) (node (lf 2056347) (lf 9298167918430513791028) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 1153012773199069192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284696) (lf 8707836089169320017990) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99517145063557) (lf 100067101294636) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 1130534357481406472) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 7305649321597894688782) (lf 132506789404873) (lf 132506789404873)) (lf 3293443)) (node (node (lf 15771984011) (lf 138552827412566) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192777) (lf 16845668388) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 118757322850326) (lf 69826572574767) (lf 69826572574767)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (node (lf 846776247694688404) (lf 8855446056262632734764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 17181139024) (lf 1810587) (lf 1810587)) (node (lf 69827109511223) (lf 129749620490288) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 98966046916740) (lf 1080963977066709046) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 9298167925027583557696) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 8560181037701221892104) (lf 7315693605) (lf 7315693605)) (node (lf 141304224653533) (lf 8781713156148537688168) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120682653817520134) (lf 123156980039726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098593321030) (lf 85221547048972) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9150666052579048063144) (lf 1044913185855504398) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408153)) (node (node (lf 130303739125901) (lf 7895981175048344272936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728661) (lf 891803996086911014) (lf 1728661) (lf 1728661)) (node (lf 140203773452463) (lf 1153055655092715542) (lf 140203773452463) (lf 140203773452463)) (lf 3359063))) (node (node (node (lf 2885787659) (lf 17046986878) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 8855337970971087274030) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024093) (lf 1130538762373087342) (lf 1024093) (lf 1024093)) (node (lf 140204310421687) (lf 127556637229126) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972860937) (lf 1080976071694614604) (lf 5972860937) (lf 5972860937)) (node (lf 1144019871287656622) (lf 9371954913417183887446) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535)) (lf 9445881521099734106334)) (node (node (lf 26940786663461) (lf 109963377180726) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1062930883168043028) (lf 68727060930667) (lf 68727060930667)) (lf 3309863)) (node (node (lf 61026049777679) (lf 8264961092519480180776) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 16844980272) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992432) (lf 129753378816036) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p30505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ee02f8127051205ea82ac4fd0661414e1358f36a0a302d400c433387f60cca7fbc11f1fed413e27f9004a09b0214239504b8ae611ca824c40d01e1411e18d80a090171d4c4058534a08b202c3a94fe580c23f921edc3db08e5410e1d48472a083018420b8346a07f121c1fa4f6589223d921dac37b08e50ec61d88463076940f6016807a8ef31de4116422f823e08ba40ac5c30f021ecc40a47ab907a1eac150503b8aa21352807c511201d401608f8185200940e624b84b6a06f186c345503589c615c430285b29e53049c794503385b6079a818c0a70eb61f1a3cac46908c61062117c15d045e1de63ca8778a05f0a9c107502d898a1a2a812c033204940ae1bd83b29fcb14441b48fe4a053133400c4ff1862a09c47f890071fff3ffc3e4502789c600cc1b29025873a0ca21cdc39b072e11ca807c4e7201d408e24d8472a04312b42254f5b8a1e0da47ad501f8a060cc280ec66b09a9406e0219002a033127c383427f84fe0a14160501789723e5a80ac3650ac11ff641587fd097d05e60938178a02714441b284e70ac5404600980a0a01f0d942ae500d8a163e5a805c41508e540260de82c082bf047c284827102bd401e08f850b02bd40160fb815ca0070c5428383f9066540061e584229fff1fb43bf4ffd899e17927fdc5371ff33e0c4014ff783f20572210c7530f661f2c198432f862a0cba20fc41f08c210827fac3cb08393fce30d84f109a93f7e1388fde9fe3141c1ff83328ea31fb43a84fef80a601ea7f6c51b0527015c1a3429185220ab41494fdf823e3f7a7f5c02b1fd3015c03d4fe78efa1d6e40f875a9fcb10341a34fe38012001c0764fe1800e03ba7efc4ff0096057a7eec6730cea03c2134c13f01ba099613482a504c93f6e24d833708313ca60318f289fb3127c2e886fe9e630bf479840f588ba115c17d870281e303d400780f09faf19d47ae4fd586f60eba2dcc0c701bd16d62dc84c30b693f4e41a878f90321e3a7e8c4fd0a6d3f3e27a81529f9b0f7c2394fcb8c36195a7e4c61b09e2195a7e3c2f905153f1606380ee9f87130426185e48d271a4c743480b8f66202a7e0c4ed1e3d1f0e41487c3066104ce08e8025039e04ca349ce850d3e3a32347c68f09961a4a2f4ce5f1cc217a472e4fbf824e05ee28e817a9f7b0bd479a4fbb908e1ec615087c10f613ee613a8fb790821ea641287a89f6b1a34345828908351bf637e82f50bc93ece1e68624903720ac40d4f619ec2391a7d8c129036e00627d7c6f70bc93e5e0218f969f3f0474270802100863e7a7d6c01109a93ac62858331862a0cc274cceb10d3e3a627d5c315009e0cca40ec81310393ea611c82c09f4f1a6c7484fa5824e146426a4fa38f7e1d2a7c6c34f1f193e8624b83ae9f3f04cc7cec06f0ee71dcc415874c9f37201c3cbc81f0f2d3e5629a815d0f7e200a3eec7ed0fb91e5641487949f1b3e347ca806e9f333e0c3eb4f97862a0cc403787c31f2b20a43a54f9386b60d345954f91836a083a7c7c4d50da2187c2394f8d862a047c3bc87c302be19841994f8b86de15727c4c50d0abd20be17483048e8320bc3a08f878fe212927c2c2c9060d208e41986a30e871d0c4114f8390521f0a7c0c11d02651876368861c9eff1d5c3ba461d8c3a11ca7bec6530dc93dbe7b784a49ef71b3c24e86870e053de62aa86169e9f0ba47a74f778c9e18f426a4f758d9219743764f7385aa162c36c4f71894e3dbe1848f6d8fee1fe43de4f6b85ee1c12373c48b0dcd3da61c086d3093e175c38282af0af51cee36686e50dce186c27584d48e73001439d87389ecf1b3c335870308c218927b2c4a70de63d8e41d87ee8ec320943b04f619c8a1a747274f5f89b604ca7aec2fb0e013d6e20583469eb30f741f784729eaf09041604f55890e0e7a7a9c64d0d813d4611c828c9e9f0b2c1844f4d802603ba383c6cf0e0d3d2e092803900312e362438472902320a44084b8b971a2e2c2394f499e8a20127a3c4f500720ca27a2c82b0ee53d0e06482c08117043404547e390261f8a7a0c13b003103de00980f69e7f1b3c0bd85190a3a1c1a79ec51d02f13cee093817a9e7303340764f37818e03b279ac1b504293cce79284a69e631b3c24f85e30e093cbe093851f02f53cb62be81d08eaf207c3ab480f903e203a523c70f0b5a291a795c6cd0dcd3ca628f81788fbf20f43ef4f278ece1fc23c6c8310f193c9677487f08fc31fe43f04f2385b63c4a380c6cf0e013c8631782d10dad3c7e2b885b09e3b1e8441288329e3706d410845678a1e15722b2c5650982159a78cc30d106d205e046857d1e251d163a288169df70b4c77d4f17907620b2785c2cf1e153c56094812b05813c4e0da81ec9e230dfc2394f0f8d9a0b8c2d686e89e1b14ac3014eef8d8e3bba785c6c708fe18bc36b4f099de60c1a783c7b70ecf20c43b34f059de60c12781c1391e030b7c0f3479f90621e7a77fc0d30c4e0fd277ec58503a93bee23f85850db13be611c8ef7836a0b7c1604ef588fe044a779cee90f6d3bc611a82749ddf11fc36b47bf90521de23a4c7490f7d1e4e40c87928f2320f43c84eed818e0062775c3cb07e93ba6418882e907720f441d4ee7811a07b2772c2df03d11db61848747907620f43da430d8e8e1db2185c30d052e0c2a255c4790592044a254c4ab089a12a2771c3810759) (ReplayFast.packedGroup 6 0x1e405f817703e2029c03e8cfe9e430cac1d84e098472097a6fbc51d02ed37ae1f982609a7f09047d94d3b837a1352408c46108d20eca2e1c46708e20eba298c4c90b5d12ee27c87d70fb6204440385c3097614c269cc5791a63020c0e040a9815234f2580c431160102a66f28005069233f475887c70eb601246f681f701512c062148b0099fb00141b38df699f7128408c44bd830e12f267ac4e50a1e1aac2af478785f60b023b1ca4720711d663b384aa8a73120423944bda00a17ec3df8538832b0cc42f79060808b186c35490568047200c7c18eb0800b34f401180551bd6008c02a903d1bf2413c00280231b3a011402a8efd02fa37dc6f68075017e06546fe84fd0bf641cc19886971e4106566fe8dfb09fa17ec1988cf50f8e10c47ff40e381b60342052c313054a0a2a011c0231a76382483c8d3f209e34c40028df9014a34e41358fb4814b0e1c6cf40239c121484002904f00ce3dcc7f38315009233f46cd892b017e33ec03e81950f0e1d8c05287590eb61f1c198832f097a0fec07187390046042267ecfe7000a02fc67e4fe79fce38227b9c17d1fce37940248f731bd93f9e83c8df69f6b2684072897e9e43112c3e384a11ffd382600281a320fa24aa6f3c1f702b9001669e800500aa379c6f5c19d2079379e00280551dfa3f9c6fc4d9f805a35d6273832881cf17541d84005800a38247c68e06800b41dc704904f1bf2367c0228de7023e37ac79080bf210a3ed483a807d03ee0c54053875b0f8e1df419a816101ce001401183eb1ae93c866f58df9209e367c02280bf210a3ed4705c07d1e4137ae27f850b1c15379e6f3834d1bd54216682834d1a013c860fb8f20a0ef015c77d81a3207938266fc9077005a015c77d8e0900f53fe61988ff90971420e304855ca103143c3559036a0ff049c00c507d9bfa37940c38dec8a770ca427883f48a73200c25cc53b097214e283dc4ed20c941e602b8efaa0ef37dc1a58dfa97872f045e184729b3f36841a68d9ea0df36741388e049a7341bc69c8fa71d62142c3e387cb0fb61e041e1822102c1413e029904f001203ba67ec0491d621f1c3ad80a5015201f40fb8cfca0eb382c6f381871bdd416602980eea09f014c03d8053209e3bec0be819d1bca34f46f68df70a1607dc023815d0efa1d6c053807d017e33fa827c0531bf201ec05f817d20b2413c69e8dfd1bda37dc2fd84fd009233d419886970f8e1f6c1e384a10862112c6fd50738bf633d282ccdf920b23f9a836c38307654166029807b209f3bf40d15005808e07dc27f815c9fff1f6c1e34ff18a2e0d1a7f3cdfd069a37da7dacdef069a37ca7d3ceb11f2b3ffc8034f8d896a1ae42254f5f80923dca6a0cf5f1d6133d627e85391006201c7c187db06620f0c024838719ea0e2c6a08f8b89da0ca27bec46108d20eba7bac383003138260d18efd1c113dce758850b03ee3d7a790c0a71fce0572704cf211c120d347074f5f8f961e040ae4f3f8a3205da523c457148d35de24b8fd49aeb35dc1a68d749e430d5c1a58e0a9dfb147c1a34efb8a220d1a523c45b075d20f62848f8c906314747da482b86ce41b2414c70d148d209627f8f94903f145482c4819824e3cfa409c2d51df9203601e904e9003010480247ff809e3fc23fcc6991f4d1fde08e8f5e8fdb1b1c7b947eb8d9a3df23f4c4931ee91f9e2738f8a8db71b1c36d4137823a04da098c11d026104d608e813482c3047c0b0415d823e0572377c6c90ddd1bd636486f48de31b2437846ed8d921bb23f2c6c71df51f063638f208daf1b1c36b4335862a0cd236cc6c70db11bce36486f28edf1f043b7479d8ff21e723e9c7f90fed1ece3fc87d28ec71fe43b147538f661d4a39fc7ed0e7d1f263f687c88ebb1fb43ae47d190321f423e6c8190f991e1640c87848f4320943d04783904a1e0a3c4c8310f111cf6418873c8f9f20c43e7456f907a15ba3d6c83d0f591e9641e87a4846f204c11b47db903e1f6a3aac82b0ea91cde41487368adf20342b744bf900212fa3d7c7ff097d11563f584548f5b1f9422a479d8fd211523c4c7e708a90a863d782a08e7b1eb415042378f3a08da0d9c7890365001639e80048e6f1cdc002473f8e7e0012838c4cf0b61407e024901ea00f013c803501b86a6406a7e7c1251f9d3ece3688fb28267137c0994fd98d9e3f62758c04f1d611b9e36686e69ed71b3c7b540d182160342312c6d10c49070609481c08dff1b3c37f47038d9e1c0a382c6cf0e0905de093817682eb049c0ba4153824a054a0a8c12502a10536092814c829f04940a74173824e05ca2bdc6d30af51b9636686e48dc71b3437146e18d9a1b82122c12b0489052e092814a8dd31b343744eef85ae3bba79ec05f1e79410628d90409ef70bec7bd4f2f80c63cba787c48b1e1d41be024804f1a713fee15a82af05190cb627e83151ff60cb212bc3cb083107be12b82c083d707ac15381eea0db00b4278832907de0f741da506b8baa18427f6c02d06ce01ea7cac1871f290dae1b5840b1fd941a62b885aea04b13b48124ef985f23be2833c0bd07611e063d98780a0cb0dec1cf50578a2a415a7cac11f03f217c47ca50638ae23b8a79ec12705123cf2830cff90a69417e2348422a0bb0dec1d6505b9e0e0c0a199c315066541667fe868a9f9b0fc47e6442189fa108282bc6f70d15)) (q (ReplayFast.packedGroup 6 0x7b48c68143041e2ce4085810d231e1f0c00c518f96a62d245a781f7039646223e1cb39039a0aa415d81ed1672050c8c687c31106131c2388467231e0eba3e1d18d08e2117c8cd839f0f854656085810d2329466e0be919a82872ce415482bb03da4634238845f073e050c0be87c323372d4c0bf8187169e42145b147c3821604340e6919307163d2c5f1817f1bf1050e1d5810b021a050c0e6919307163d2c5f18c35003237e4285804f098e04cc194877106921f0a0a1c10b021a2d7c2fc9199169e072c00c84d3098e1334268888311520ca403c8142a333042c0868f4aa32f3e8c0375195824a00628c9c10b021a229400c4b1da32605fc0c58b1ca3272edc0c28b18987f30fc0c68187176d30fe5e3817f17d12ce615482bb03da4634085810d16ce2fb400c8125098e2f2c0e4817f1106463c61f850b16ce04945e581c911060094263919106520d247cb807916714646238845f073d463e238845f231e0e7c194518f86ce0d940d2518d8216043483f518b89fa3e5a8c4c10b021a226400c518783962d3a3f5c48905c21faa80fc51f00c6407a8c2c0930229050e2ac81a5024a00640a184d48b3b16442ce84d4a3071ea43dc51818da615dc239517f8252049c107517d88f2439a8bdc4910d9211e43c451798376085286ec63f0ca2135214cc49103b23d8c25241d985de43720e9c1d90532074a82fc49b20be0eda8bbc163042545d605883430761445e3639116a2e7178c10942178ce612743814213842e0abc10951718166175410a516f80ba0d1a8b6c71722cf174c8b35117a22e1b628b5c1631ff608428b4c4e902a5459e17e8704a2a312148a851658b76055417a8210a2c704b40e851618a3a05d28afc4770f8145761e980d0a2b70d0c7ea515985ba3caa8abc05b02e5455679483b084a30b340978250a2a70e0c04550f981a643e28a8c7251e553ff62658ffca29f11ec36c514d8d92197c11a8fbb0de1208e4118eeea297127c7b5514980be05ca8a3c4ef0299451633a8702a28716fc377514182c6084289fc14d09e613bc37450dd8922437289ec1af043a07523f6c47b0fd944ee2ea80b3076544e638e91378c8e1b9289ac383015a022a899c6dd03d544c60b78fc6a25f167c2c984d4a213124c884512d85d61bc278ec47f1e39100e3f08402a25704e411d825ea223121417184990e1a0bec79587030e0a165c88850f185c643c288fc09b223d449e0da80b30bc6449a894c1b5224f0bf410a51258272097a891c5130ab944862df86f2a23f025c00c511d8272068288dc23904c54466231839ea22f1e7441b4f059e0a1b5a182c305222b3bcc36c47b38f660e327dbcfb70de143c624290f0a22714640ba51118a2a1cea887c83b0de538760c08e1ca21b05bc057820ea2171d2441350f18e4243c2884c65d0de1441e0f3910589de0542881c2d708fe15f436c5101827243fc36e81e8a1ff04e413050fd8796106a87dc34109a943e63138262a1ef055c13950f581a60992879c05b0031133e26284cea1e3168c79550ef8b4a027c0f650ed81663ef2875c0611e6d43a62c287e51fa60742873c0d902253c7611a82d10c5e1f0406c8f1d049d439613390e3856a07a2870c2f504290f661ec8472a1bf19a437850dd8cbe1bc286dc24903ad43662898174a1af1a8486ac7431065434e86781008fc31f8442250d18cb21bc23d9c7b3106d433e3b3875ea19b079c0dc85aea1970fd401b8f8a899f133c2d750c9806a052a863c0931295369e0b1820e996f13a40a64c9d9b4e32dc027804d193932de6d38cb70096328a6d3c03f0082010c6d350c589d200ac0a7507986da41e280ac4e7202942fe27290be9ddb016477650c39f3a424a69ec05b1a7943060108f9d217542fe28686090d66157a1f3c05b07cd42f62748f88a03f13d401c901e84bb00d4279825d02a142ee26d9092a1731edc18350b78f2e08b285ac4fd06aa008426d880aa167070416050b18af20702841c4db09f217c48419092a15f007401e806ea15b10341b18efc9017202c03744078812101c23950ab83fe3852854c3a307523f320cac4f90329429e01c9031833640c284cc4e72131410e1d190429fef14147fb50a589ca1acc2ae50a38a0600747cb50a184723ce21bec37d0af5427e11c828ea13b3e8c0ae509b80be40c284cc3650651425e28f8176a12b17ec1a685349c17011c7055093804a07247c0509189e60542847c3eb04c93e6e1168f9b0971423622b841ca11700ac03d508985be3c4a843c05500f54216274814ea1073d144028534a0ef121c1bd9075817e0e7a811c3cb204541ce24390648047008c29a5061808e07dc27f822ea09f143484150318a2613a480fc17902ee054477c814ea00713d40a84fff855e07b27f3c4f5029d3ed6015814a9ee7126c8154f218936106270ac4ff031205726a0c50b009e07e46a04e138a3e02cc0bb4d3d841a146479d43e7841a3cfa1edc3e707b50cce0268332815318dc26a40059a7a02a41b98004815300141b880a89c1f077c2ba8d309b430e1c2d74d0585e60c4a67ec4a50f121fc2054ccfd009202a402a800506923c847078df300f202fc682807d1ee6384c28c817702f207c4053875b0f8e0cbc80183fb1c2a0a246d04f738092407c0fd90309e4333f40028049015201541a484fd06621f1c3ad8f210a32) (ReplayFast.packedGroup 6 0x3f9407c8bac845f0d640598f2f18320ac415b8f5b1fca0a3a098cb2517ea04c40c28bda826308bc0988b5300822fd4085810d1e96461c29a8b6b09f301bc7d18ff6845f04c45af8b1506b22d841f58fe518f104c658a8b2902622f8c1ac8be707d63f945ca80f9174904c65948349162a14448c38347026231541ac8c6507d63f9427c413180820aa415d810d02163d2c0f3801d17ea0ac42dd81f90a0a3fdc108877b0efa3d143cb813106b217cc117822d0602072408c8437178904c6086810b1e9637e40e481312312036401b8b9e967b18dc31286ad0dc92ca65fa8b1502860aec08582a9021a3d2c1b281e7230e2ca40208b3c965304340858f4b16522cf65f18bef176e17cc0e48a4d0c162fca594c01d00de1d2c3df810d02163d2c7fb8bcf039206844ed4b1580062fd45b18b3518a22fa458a918718e52c560208185021604342f981f91fee1df43cb822d03923d2c5e346b783162ef22c6c2a908be1ada29ac021003a2d3a001c53500061634596834d230e2ca22c6c0030a6a0d6c1aa919a8a6b042c0868f4b00062fd429a8b15167a2c6459685f10392063485d83570eea2cc43cb82310602046425a8b468a6b042c086835d03220d6c1aa8c4d16be31546fc8c350be2072485d87750f2e08b40fc8be3024e42b400c8bad006e03e45cf44f9974203e45d8400397ea2f4c0c880030a6a2d845af85fb09f114d6085810d1e962fd45e980030b1a2e3c5de853516e52e3e0c8852108e2119c22f846d178643048418041007a310c5ef8b7f03560f9a5b9c1912182420c01e8c6507562e1a29ac1912182420c01e803f17962ec41d58b7289f342d48d38b4f09b600848d28751101214d427c84fb06c62dac5c7840b1fe14696037803f2349469e0c890b5021604340928019006a2d2c07c91a597962d3285ac10b021a3d2c85a458d803a163285acb4f16ba010c85a51a388e2119c1d6519f809e2092857c18d21752f4e58a8bf502860aec08582a9021a3d2c0f38b19039206348418b3d0ae22f4c3038b4697a713b4085810d0b662cb42fd8a4d11522d0618e801880072fd40a182bb02160aa40868003162a13b47a581e71632063485d90831e8a2cf4402857117a61a7c5a08b470dba181c2d84bd3821a042c7a58b19031a467c25c400397a62fd40c881430576042c154810d1e96079c0018b4f09b6008485788051e8a04d412380fd01fe2d345a591a1806e16e2857c4b90bf62d7a001c4ed000631f6086810b1e962ef2001c01d0322072485d90c121061dd43bb8f450006010c3ab8751100a025425c83870bce17ec2d990af0ae2310a5e9cbf50286042c08686970d3e1a747a58b8f234230a25c7c19116e22f4c8609083008600f463e8c4907562e3a8d0cc3107e6186c086810b1e9613b415482b70dba097c32b50af96be315485783ab1705467e2fd8b2ca33b15c47d24bcb82162f2a407c14503cd1ade35b880ea05319143724f49817a0eca52bc10b021a40a2525c4c90b6d203e35c86e4866b1dfc3e483348287050c5fa458d8322462a0a1cc21028600b452b81430b1a203c5258b5896cf01f404a4a4b9662073415482bb03da11c422f839f165a0e2c060832114960eac1a58b2894af0aa415d81ed028616344078b59039a11c422f802d073e2cb42fc838b14ae03045b38f4914960eac594834d166a18245a34f4989be0dbc1b18b351652063427e90951e9204ca604c3e904cd1ade27286b70ab9203e5ac80670b1a3024407838b233730d48c3c3ab0181203e604847108be0e7c40780670b1a050c15482bb03da03048c381cd231e31661ad83ab18753026238845f073e203c0e6814305520aec0f68c0918b20d3c8c7c32114953166021810b021a31442fb8191216a3d2c6fc4c0980860e2c62880390bee064485a8df8901f07342c6814300360aa415d81ed08e2117c15b880f025a047426f818b21261dc48c7839f18120c5402190c3069e316401b8267173e092c519809101aa1cda604d18f0a1a019c06083ab181218246254c0998121f9c35c8c4a9813117c2368c08a31f062c26f90930eea1d5c0e6801b231e025400190c30692139403380c10756464435b904f18be0d3c6255191a32230d41ac8c38a3230d3c1a98c4ca31f00dc1c583e9173e463607f8c4ca30f0eac61a480f8b1a042c0868f4b101d2f5606c8b98901f073415482bb03da203c5ea4c09806e0fd25eac47108be0e7c6fc85f914ae18245ea458d85760ac42c68bed816608525b3c039005a2c622c6d1990b1a2ef2407c38b1bf1163660491990b1a05f458e818b031a05dc2898b348b1b2d640a1919917da15ac5b385ed09be04cc3ba880f0b1a0e2c60a4c79969603e45a64c09805a050a5f6c02d006e2cf45d084710216119c07f80f918ca2ec41d68bcb881a03ba3e1c51302ed050e085810d1e96050c15482bb03da042c158810d0f8646445e5907f04212f2e5b3810b021a46245e58c0918f207e483f8bec981346248c9810b021a0e2c62a81f920fe2f8a5e5d189021604345b581f920fe2d4a5b3cbcb230e2d9a5e5c1c9039a2f2a5c5cb8b03f607dc5f74b8b88e2119c22f846d16ee2ce60fc8b8a8f870aa415d81ed08e2117c60487c316a9050e15482bb03da11c422f814318122d548cc87c3873e2ee40e7919307162ff20a1c10b021a3d2c15882a90576))) (q (q (ReplayFast.packedGroup 6 0x65a984f90d6e308408680010036008400f87ff14ae17ec1ce902501420d8c0e181e5178a2e4c5db83f30eba2f4427f869f097a275e1d589d696a713e40338c2116aa2d4c00d8021003e0e7408680a103ca2e4c81283eb06e92d4e5b08b5318692d8601986b716c21d340378043007a02ec5bf4b619e8a019c35b8c2108e2119c22f846d021a0e7481280a106ea0fa40e181e50fee2f0c5e8804309fa1364037904521292d5635b8c21021a2fe402187ff00de1d347a28b55073a2d7e01980a096ab1adc61081c303ca1fdc5dc47ff821a1ffa5a9c6b723152d3e0e180a0969702840f28df889ff043427f8bce93af043427f8b748fff006c0108bb909ff0e740f280a089f31adc0018b49169e016c3ff8b7309f22d4c5ef90a317dd13e635b8003169e016c3ff8b4916e613e427f801d003e2d545ae8b6b1696467c26c83f316dd13fe27f800300761adc037874b0f7e385461281f91f2e2fe227cc003007630145b18be918e6007427c47ff80062d3c02d8b4913ae1ffc6028c3b16c62fa45a6c01d13b91ffe5a48b4f13ae000c02c803b0d6e1ffc3bf87510f9201bc00e801f16ba2d345a583eb09fa0ccc5b047ff8d6e2d245a78b8913ae2dc461085710006016402d803b00220aa422f8b9109fa3e5c198801d0f8e13b45aa8b5f0ffe1f6c2fd851517161cec6d083c297231adc5a48b4f16e23084001805900b62f7c5d58fdf189214545c58c4a96e302bc00149d793ae31441aa8c348fff2d8c5a68b5316e20d543ff4b89971200745ac4b8980062d245a7805b1842181c6258b91180a2e244ee8be8972b119c15882b708da189436e8702972313f41aa86b71f2d2e2e2b886f70c0e17925b9cb7306aa2e261a78c5096e730ec1ad8c34969f170c5a4c06700062c8602e80c08ef33ccc36c46b7984205f435b8779162f00c45a446b7962e2c9459086b717712c860c58bf4963b2c745eb8bb903022c825a4c4ef03ca053a18ec10b021a0c725a0c10b021a134400c4b17962e2c6605f8002962f11c4233877580a21dd252bc10b021a049c0318018945b0d9482749ed9f3a3e024ebc34f18b122de01a9194914711fc16b86d89053018c84b477988e2119c00187790eea03023bcc0b100051dd602b83ae8eaf000c3ab80b1162d1d760fc87791fed1d5e05180c08a6b07342fb822c863b131c00c408f94fe27b41138a2c8007000c0478127116d050e85790b70ee9023e5b98b1905520aec5a081e713ae000c5fa81430562083c18e808f17161d7461f8b49004a07245a790af0eea1d5c276802d0a6a01e4194838716ce2dfc0168a57116e13b41b388a31052181c5c84b4f971207dc5f448298ae216c42f288a90bf6088c1df882918ed2d265db81f716e91d762b884710552119c22f84e30c0a14342d885e5075e2e7c807408f97ea0c7415882bb041e2c641548b4103ce050c238846708be2d2426384cd09a222640e4808f17822edc5ba80470766029c3ae877f17422edc61f9005178d2d2600188b78216043445b431d8006042c086831d116f00b400c431d8286119c238800313ae0ac415d820f16322d745a08b4f17ea2d4c0bf8b4903ee0ecc2b8831d0552079c22f84c7110a01e47f888b7172a2d8c5d0c605201e16c42f28b9f8c8a1c243724b9586ae17ec8308b61060210dc08c4b8f8baa08425a0c003021604345a04b73817a000a4ebc003021604344eb8b41824a00ac00c49d797c62d7c0018bf505760aa415881e71bf207240bf80bd041e2e0c0fb89d700ea462258cc32b00062c5623884670eab02f41d74535821604344418018863b000c0168a56845f02f410741318656468a001c31d165a04c461a80430a6a2fd45af8003183a11c423383ad075e2c544ee8be307ce1d540be822f1bf12c56098831d165a000c60e81430576042c154810d069246442c68f4b03cd27760c2900c8a6b042c0868f4b0a690c7618e8387000604c460e814308e20aec08582a908ce04347a581e716290c76085810d13ba0c747a58b188eab066c1f340958eaa0252594c0b301810c76098847108ce0eb415482bb025a079c0a18003183a138c2b886050a1a40d42d8831d063606842b0458d89c616324eec143000604c460e84e30576042c154810d13ba0d241a791911e96079c5948c430b1b15c4302850d0b6216342ae4b2988e2119c2dd83ac93bb2d645b98bf51652062c15482bb025a079c4ee8b41231e464a5a0c2a9057604b40f38bf50286000c0988c1d09c6042c08683250032049c26888a30ab216c45a0818b003a2f7c62580410dba430c2708c469683062c00e8043045d2776085810d110627745a089da96532fd40018131183a050c23882bb0552119c22f846d2332079c5e186b70086007427190a300de2f3c3a585710c0a40d47c18b2896e72fd40e48c7c967b17cc1e14b298b620c747588bb6863b143408582a908be0adc236810d024e3e9400c831d167a157258ad035075908be80b90c28263000c60e810d021604c4093801902860aec15482b708da138c11785710c0a3e9458a819b03ce16cc2d8831d201e3bf433686370c492c56302851f20291dee0cd855e845f04340858131024e00645fa82bb05520adc7a58365006e079c117825f16b21dec0e48bbc8ef72f54518422f82622c942338471076604340858127003200dc1178b9f231a) (ReplayFast.packedGroup 6 0x17c82f51ab9efa106a8d4cf2f22ae0ec28cdc23921c63be4368919aa34f0b9c18351a58476031c12f51a385961b5a8cfc6870e0d2d4e2d1871b16a5450e32f9142a0a34144377419382ae064a8cdc2391df20be43698c48a32b19341315193827207aa8c8c5a503d53f3e7e7841aa31f0e042eb857aa313055c8c4518d825a09828c5c6dd04c9462670b90d91c8d430e2e890c2a30f1684373518598ee211a8a8c33707612dce15682b516e5453e2ab860ea24304b413250ff82563f7a87ccee90ece11fc58a86d9011a15f484450f388ae4462874c2ad04bd439e36981b90581438e16f81470c9609825b1cb630401437e2dd8610969715f45a550c5856a098a861c49f0e0943063888fd6a1770d5474350b788fe1b6285ac2330f55414614f81fd04e502de05b9050a15b042c11d8ef6a15711fc16b811321473c64777509b8f1e1daa84bc05f02ed425631386a2a10715c40f4506185be0ad412981e6a0330bec80c504582ae385a813c49f0e05407615a82a7057634ea80ac2b5054e0982806c23d0c4940161308263006a053a52ac58514a93f9e1c0857a9fbf08ec00c4d9f8d0a367a7e7c46907593f1e1088f9d04293e8e17e86cf0d0a19fc69dcf151a760b027cec05b02f13d96783830a9eb708f41604f3386760dd277ec2c11e2a06e426a4e9980be206274bc14703d5187e30f84d49c2b0a7c1004e13810e07026f3c14503d5369e31a881d0f5d36862ef84d49b3f19fc26a4c7d83720df263cc2e71e1131de3a4830698e7160c8a74c65828206aa62ac64d0aaa315262cc1b51dc9315622386c49893135462181710519311e2ba82c0988719bc33c84d4987f171c2e684d4987704e40d54c3589360eca612c2df028e173e0da81e88b9317242e784d49843062c8614c1985ae43a2602c6c91ec906561a6819497fb066c84d4bf985e2448227dc4d909f504d62708134945b139c5164bf3859e439a5f7c2df21fd2fa60318e1297c7016407746cb808242aa023c0471bcd15be365856e846f048c11b41b3824206ca5efc2d317492e261778b8897af125c8154bd3892e2daa5a9c2e116a52c5616b8b148ce3127c3384bd1890641925c5c51517152f3e0298fc4979701848564bc7830e40125e2ce990d321a7474b439989de0e625e1c0391fcd2f0616e91509773067c8624bb786e6367a5d8c0631df92eb601c8fce975711d41de84a6974b11f48c24ba188fa0c1c7839184973f11e41678431094a3c9c8be4b959e8e40940f34b9385ae11fc3b38ee9022643e47774b9182c63f1a5c4c49321bd2e0e33786790b392dfe24c82fb0e052dde24884a496eb19341fa4b7384762d225b8c7191ed52dbe247847909492dae24184b696c720ec377826d0f552d861d9845b096d2d76111882e96b312947b186f096ab0be46d34b538c8e1b8a5a5c2b5054a04e40f44b498422085404090f2967b0b7c871826096430b7c09c90e321fd2c5623f81148ce3177433886fe95c304543b788390db1277602d8fbe904b16b4373480d85fa174c38047ff8ce240721ccc03103ca054a1cac395073211ca13cc4eb233909de13c829b04ed1d5e83c849b06da367c24383cb07691d3e243837b20451d2e28786b10ac51ade2198431085a2b822c6c10b021a007a27dc4fb0d3214da09ac24b026912f60308bca8003000425e8057163113e604f85ae8003000459244bd962a00045a58756865f01441d7415f817e0682098c10b021a221400c4001984204c4000806702be016c25e80c082bf0d24812800280033084000813102be46441a484e300ce0cbc302850d16aa16342b087ff00050cbe8d1815f89f2000461084710576119c1588a57065e000c02e820f02be0eca197c131069240946104131865e2d2c098432f826200048138c2082bf004428884e30ae218142f284d506762d4c2ae413196921adc5fa8131000630540af803b0022308400084e316ba0074037874b0f7e170c02d8bdf1fee310c2b886050a1a16bc19784d482bf0e1c001806702be2c84001803b02622fd400086b718422d745aa801d00de1d3c3ed880c82bf0e1c001803b02622fd400086b718420d945ae801d00de1d2c3a787bf0fb6203428685c300b601645ef8bab189620940af8c48901b2cf46214131826200744068b58826304c4406c32b16950cbe40685710552117c5ca86f70e7504c60018001065604c42e1805900b6010c35b806f0e963e0c5fa804313ba0cbc5d283fb06de2f9a098c00306560004610813116ab004427185710c0a143426a855d101a2d4e23382b1056e11b43358703214a1892406c47108ce20342f24b4b88e2119c4ebc0bb075d209623884671716203605b83ae8fff07940d047f78176000a27fc0b3041d13e600380330005000661084f9000212f61a49024803f049401880188003307427c8c21021a000400f801b00420e745a5401f80022d4c27c801f097a13fa00fc4f916a6007c25ec03314ad007e5a98001097a042c0868f4b1bf231545fe8be309b6007a25ec6b70076018c02e8bfd097a2f8a27fcbe300822ff435b83ab097b2e0c8cb880c803f0104412400189f200cc27c8c21073a2d4c52b800109f21adc08680a10386007c3fb87770ea201bc020803d01762dda00fcc21021a02840f281c314ae1adc5dc8bb70bf601043ae806f179e1d2c3df880d13ad)) (q (ReplayFast.packedGroup 6 0x25cc4e482dd06260bd417282af03e6270a0fac47d17e507ce364898512be0b3c11a85bf1ca208744a48825135e11f45f992af0eca04b43d581e703d207d40f980bb0b2e350c8f68d54a4c3270c4b9926125c30b6c970526186264b844e382af24c22612971cd0505ba0b6c97152e582c613fa971c97313864b864a489c725bf11fc92a87e4a5bb05ac0d452dba46a261278fc4e31e3d4b660b18ffb16a94b5e2778152a1ef17d4731461f8c3e11ca14ac12b002e004407782948c8716a432186e29c2b055c70a90f6a5ab017c79c46f585de1bd252fca21025e297a969c67b01dd4a7616e82f325394b4616e829ea59f07fc71052cd858a093a965c43b0d754b261628308a58719b496152c78cda0f4420c52c58cda19dc89752c38cee16727c7c51b1f1d4b060d782cd0e792c2e26084ef24212bce1c085b284931e3439e824903a1295652a8af714c6161c5854a5595e6160c52a4af395e6297a412c2e310494afe7b28bf2a30708d417391a7230609ca95ec2e30c6e1b9295dc2e305814ae60678472a3a715348e952b783ce15c495ac4ef0b5d4ace17d849f0c46175c38352b18afa07aa957c2cf01b2497e92f8bf28c47127c26a8d9f0bba1c1a1e9c2f70e2a0c4a122c62307a60912956c241051948c6175923087ab0f5431252ab9e3242da954c2b71f654a9e16d85a30e4612247955261846a4982952c2c525311bd624986f4a54716e420e5051846a4142943c33706e93bd677a8eef01a64a1a950c2d118e54a7e6f98bf2a053049409381a2853f12248144201853e08cc100529d8e3e0c4a94dc72906253ee60728fb8a4c30364167847f24c23bd2828c6c90cbe414294cc2eb060d467e245919ea52f186c3465295835a0554107519f8b4e190c370463185f6467a054c48b0dce1b942ca85a7015118ae3158631097d4a4e28884d4a27b0a94147509b8c8a1b825d2d13d21362e92948c4890e754a3e32e8e4ea51b1224372522782c62d5410982b5244d4a2e2ad81a8a42f485c5aa528985f619d438a8702a50f189c9005217856a2e42813c2fb0cea1c54813520ba42e1da2103c08d2415021e103808684030a340aa8200a4d349a49324fb985de19a47dc8b88a50b0364127527189de49c2941c16f041d4a0613e820ea4ff08fc160527d836a3c4c93dc1e924f300c493bc4e902a149d612092738c723eca938c02b02a149be06c90d2a4db3c2c78b9108a4d713a40f552698ede20e478552678c4e1afa932c47f17e53e762898f9ca4c71edc8d3481785ae11fc3b38ee9102d09d611a883f10821e7c3d48743049e09d407d86a2a4c31da43b787a11072093436c812d0afa07a240bcb15102e1b62801c0392005497e3b487a1049949762728656a4b706b43d5525985ea0c4a92bceef08fe495641b830d17e5192632484d4a3b711fc16b91db1629494e0f681e900624242928c18d0316333a927c031005e097a57fd24f161e198457f524f8cbe19a457e524d858e07426d0c5d91b41492e17092130dd14926131803504c1491e3878f30a48b0b84329924389121ba2920c5d520552bce2c58af2a47f0dec2f183b2a47b0cf41ba50f58c4e43d291dc4e909ca099291cc3372357126c8d552378b76084a91ac0e5137145568aa8212a46713ac2d8414982920992348c51d0d2148c68c286f2a44f1bdc91351538376454a917c129024e0842898c16f22620164109521f816e487a916c381204548ae24e87069a1739246f681cf1a15063e0c78cc0a453097c279814e8deb19a437a4c498472192c31d8c48a0131b4c8045227840a0a32912c5db0bc21352911c0c704c5488626485b0a43f084c8bc816f00313d6e3688f5aa43b00bc0188264a1630854107851902f1021e04390b08fc30f2c1fa8439204910063f08400a4371d1c90cc2c70611485e3b08104a1f70ecc1d8838121f523f647e8018a28b0bec8a244f384be13cc131521580c203ca909c26109de4012908c1a30356015479d520f9c9617bc723520d8e461faa0ead09b03a92d8e178879116c5482e2be9072a4130bac184520780b203b2828c2ed10761e9482887aaa40b036c13150b585da42d2901c5131e75480621d8eeaa243034c89051ff8aae42128fecef31ddd47ee17882038b7e080a8fcc51b0d1947de17b8719062547d62ab8616a3b71dbc8ed51cf85e22722867c2f7219d42ce2378089070242ca867c7192185387628691ce9be73c1c1834cc5a19e0422655ccab1be638746624cab995606240c78de2a3e70ad412a81e8a3e3194c5f7514385da450a655ccab030632ca8f7c70f0fd547b628c85e4a3d714ac72351e98a26157a8f3c191030a38a28f2c2d71de9478e19c83b0a3c3144c0d5500d87a219b431d900ca3bf44bc7f3cfe709a943e616b90f8a3bb08e41454ae185ae11fc57050a3a1462c528edc8390db5476641d8b88a3af18241d851d58c9a09828e9c54109a947467c4855f239f143c38351cd866e126c1d651cb856a079a7e7c49b1f9d472628e805b02ed471e2af8f890a1e1c028e2c50f0d19470e1789108a1a70b5c8698ef4a383094c16051bf82ae32d28dec05301e546ee28a8ffd0d1946e60a38b3ca36f444c8b08700a36b01546fb51b380aa05e27dfc1ab034601547df51b18cb216ec37751af89262fe2612c59f184946a688991a8a35b11ec1c586d8a0bf) (ReplayFast.packedGroup 6 0xb6497e8a4b271a409419b8b5f084e4d340d4442788f24e34525937b0afa000478a808d26a64e6c7e391e712420b4c08a92ab084d095606082d9076218442888729261e15349b9924f0ab20ca406082d90762184428887230e524c3c2a693730ab202341bd902b186a123498b847904a9351e069811087530ea46a38d6503f235321d4ce3d1cd2386a12ac4a50fe21d9c08a8b9305a6253a071c4a104aa0ea47f281190c1606ac09f8c6503524cac2be8001015a02c416c87230e523dd400c83cf1796038a7bad32b26aa4d6c225849b0e9e292c7ba4fe599f60ea42be80010c16095405680b10166109497e84a105b21c8c3948fe51052479c187923b04723d44909840b0a3640da91dc47926ad3f969aa935326b6112c24d874f1dc64c842db80190caa302606e932887534bf425086110d724d3c30886b904aa02b405884a105b20ea42a093070ab21534225849b07964dcc7ba8fe501c6302400c4f759dc60eb426a837b0c824ca4134931487530b6430886b904aa02b405884a11eea0ea41b48fe508964d2c9a984c72476037400c4f7584aa02ec30886b904aa02c499b800326aa0b641878f150e4602cc05887c30d7202b497e84a126a63dd49a98479084a006406e923b26e6158c80284390c4e42049c48f51094a1fc49a487671dd23bbc7c6cbdf13693dd629f850f08963d4424d80ed2001095697e84a1076220449bd80c104aa182c35c83691f1a3f949a7849b186a038c16c830f205611c41c18f15264e08f47ba425589420954902c7290231095630883b101824dec250939d265606a463281ab00c6147c09f81190afa000416c830f04aa4d349028018a69b020c8bc934d05814e76250811907621284308857d000203049bd842525fa0b64391830f26a63c549cd8099013a1d3c00c833b08954e6e9bd857d00023c549a9808d08f24e345258fc723ce4e5425287f10ece24849ccc2d302293dd61d8849b1eea43ec90ec65524393f1e0bb81791f8e493c90f539785ca0b029cac49112714e4e151828ea72325f45c4899ca71f16949484345944e3d6c1a28faca71b003400380a0a71737cc08a53898922123c4e0538788ca0eba6f5cdeb04bd4e1678c87eca7070abc7fd909f2703017c7e2537f8ece2c5404682df03da0ad45c94ee797262c5415a8ee684ab190412a8c4709a94df698385629eeb30d41a18f74a6f7119423783b2a6f3126c20d537780c20d1a9bac51f09a94dce0958fe6a6e30fd432a936f80660ca29b6cf5b187d4dae218842f15d93f9e15a823d1fcd4da679e8418a6bb0b7c99e8b3d04c6051c9ae5333a66639128efc4d50372477a9b3c46908b60fd29b2c2e10dd14d8e88787eea6c31244896535f855a0a8c130535d847a30fa7b8c49105d63dc299ec12526794d6e1ba83eb07d20c8487f8262a6b30bac6025357926a249c14c8938a6834d045fb535588ca11bc1d64fc7856a08e47e35205a1fe48129a9c0090476036c9145351824a04a40f3534fa48a1cc29a6c2391e754d2e2b1874b0a2240029a4c951127e0a644a65347879e038a98cc23d26314d1636985b6a6274c4c19086d30aea289a5d0c2d317414d0e2d19244a6832c9c0c88c1ea5f32e4c3f851e7a3ce4be299fcce31b9e03e46c9533d825207a2904c2cb24114cee0d4861114963cea99cc51f0b394cde1bd839f261e4bc299ad1571bee427a692c1cb03923492999cccd03223a427dbc4e509d2098213dcfb704f53c161758f049e4b3c9436b533185e60bd479751f385be47ca997c2e121ba1ba2978c45725e12d662488b589be337c470d81811985479e8f3932f030e32d2997d1e7199d37a66f48cbb02fe32ba6f4c18b030a37a2996c17b0831302606e813f18114cae0928127034d4ac616f92b0a60f049498353299e8e0992993d24f01414c965ef8940a647027400c40e38476038a990c4c709a216da525c4c114954c7e0168328a63b1954130531b802e135298cc6411f654c5e2188429085e2b8a98ac0db00314c4e18d831f0b6d0f96320826287b30f941ec53118c82481277ec2df1df94c3e8098610a61b221410d8882a6171354984c01701d94c1e09381a0a60b1d9c5ef53039d6a3b1c1aa8ce29957087c65550e585be439250ec2df03ba051450e53018546099a97fc2fb0cfe4ab297ec4a10e3204623c3c6cf04721e1a97dc431085e284297cce171982062472352f780b2016c8ee4fdf89da16da513cf15143b3f7c1604427944e109c50e52f59de60c2a71ec1fb03ee38f2734c1ff1cd14bce0ab8e24a5e3116c1d64f0585963c12977ce3503f23b2a976cee90fd9344668881cf1be14bae7228e2703f23a526becdb1198603e46be52e98fa612a2973c4310d494b8e7228cc101fe35ea970c42908622b6a958c1392349192631c8648a5230dec04f8f54a4c30ecc23983cd244943265ef8f0724313da6244849f1ed21b847958f7705461774382509b8912426a3b6c76d17f12e960498587174942de03689a29fbb43246bd4f2d85e60b741894f1d89123ddc3724d5582e217841094d439e5a41920f9c1f312e5209616b87671dd22c5485b808d256107ce0f9849f05ee1c0c7b585dd0bae3cc44e18d431aaa209416e886f2521355617b82171fba0f4c96d82db1b5a257c10e89489a87270c68282dd25c120964c289c51e3a271a0f9d2e324c2)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1fb91bc984330cc61887571d0602e47af8d58804f121c7598d8f207e480401383cf01e61dc413587bf200d0f0e02983732079011e3568c331862200466c87571d06139c3588e9b0d563acc1b98bb7070e00b428783fb008e15842f3807b00aa38c47d587c70fb60f0c747404787f605f40cf819d1c0e394471884e10a163eac3e287cb1e8a1e0484980471a3602e46ac48018d621ab474d90b30d5a20047418365208120063568043184220047184c218d561ab475984e71e7a156c2ab819b1ca2381c27080211842346c01990251d1e0ca475685f90396027c52648018d5a1ac474d88010f963ac2400c50b0f02414c6ac88011ca1414e02c878120a60614728505381fe401c8298d8ea20301040c2806ea16703f46e54fab8a163eaa746cdf91d1a092c6c24abba30a44b252fca5f157542860978deca1331d9c8f2507f892a43f2825c461096d411e6c58e9301fe334281bc2d926be0c4a7f3ccd11c92062c6ff4fe580aa05da7e3cbb10cf63ca27ddc09f03d53ee616e86e29f1b10c425447258e4a1b92775c481086e3baa7bac4ed0b5e1b4c8254f33846a3ee271ec229243131de63b87fa96e708f49128b729be30b2c1148585222a48626f4c71f22b1351e2d08c349a7b0b74391918698cb1c7c9684c4785fa1c0261ac71b21350df62ca837c8c9f169c32786e896bf1b240d78fbb17f12d2602d87c28c870bc45ac413585c6190a013c02702692cf6167917c87ab02d48a9424384860f52515c2bb000215f415481ec943b48bc5a4483d8596445a3bcc2ef2299171e16f91008b2301647e24417809e20f21a2c4770ef10956164938a83bf06340bf8e36813b37a46f84087810e4d0c67d8087013a182461d82df0c0e4cf42e385cd0baa16ec97e872903be027c23c825501620c3c1a291e7082e109479992fa882f4e549ab84a51ea21fbc3f8865910764dfc3768a2a868b182461d85cd0baa181c41490972226427c1a291ab06ea01147a38b3c868b171c2e683451f5a051c32a8b3c868b19041f5935c84ab025c04d8c3b05be05dc8f3825525f6447c87f831f2622135212acc3b02ee479c23c809701360b7c187911f21fe4d5c7a891dd068a03a434541df98760b7c99e80c103d607b405883ab07ce0c3c0a2814723ce105c15a82df247613541a28fb0813b128408c8087013a077c30582550176464a12ac09d01761ca404381df0c164cdc16f81ed056a07ac7a381df0a7e021c0a282df0c164cf4071809d015a02c400c825523bd0d167a891dd0c36488a12ac2df2621077e04e84790176021c308857d000230ec05680b101660b7c9a8830f03be0d1404391e7061e18442be800118761ca416f92fd21fe00642c8825506724c448974255a5f609549ab4591a1fe0b7c9aa8a27143a30d480a434585be20a483f933526aa28748d241df810e0b7c0a281e7056a037412f409d8762021c9bd80c1061e026c04b809d0c22027c84c40e389ca46e204ec2df0afa164c2cf81df00020d12043c0e30c0e49140718609013a06a46328591010e128408c8d3d0162171c16c82f30176000c7ad8fa48b23038c060809d0c1206ac09f8c6503524cac25081190baa34e416c830f0b2202845af8a5726d92d7e7ea846726d91646086936c8a9712449b184a4884f10349bb409d8942027408c4417884a0dd497d409d85b2038c304809d082e02c405683ab26b5105e04e830f05b2038c06085d51a7200cc8238015021a3d6c18f8c3e813b0c3c39482d901c6175430492fd082e02741f391e725f611e49ca9357094a08e43f88b93126d105e41491e704aa4bec91d409d81c617540608d39061e0b6420b8099013a3f54232846709360b045138239222603c4032441781c617540608d39061e1ca416c85cd0c124bf42508479271a05dc8f392fb272a12943f88767082e3df4523808d1a8e4dc220bc44b09360ebc238846f07063d6c5138f15243a30fa12acf5120824772071ccfb188e152c2be80010c16095405680b101661ca439182d901c64bf41878b5f0b22384c7ad8e3d2626479c0d4847905b24bec2138417247538f6093933896bf15f40008a4b08f22d7c98983471c7a105e7a8841723b92d7e4148b5f18ca4d1271ecf2f2676479c97d9356988f4d542a5857d0002182c12a80ad016202cc394872305b2038c97e830f188e16447098d4d864a289a623d35506ea15f4000847916be06a421391e709364bec1d69357047242ca213c1a9262e4ccc21391dd26ad2d7e525857d000205dc79d8c650472311c2db454b8a96095405d90728a9718445af851104aa1ca439182d925fa38f42ac854b066e2fa49b9900521020b64187828d1a9a10c421489bc9cd310c42148a5a9a9b11e49c484a5269235343f84e3d8c222d7c288872905b2404c983854d1fce386e7a38dea9acb10c44a64d4d8ece2e4c7c64c3587e6097a5afc25525e22d7c05d906496bf184416c8b5f0ab214fc2a58bc326e637aa5afc2550176095405880b305b2038c001830f16be126c7e783ad214242ca5afd355061e0b6412a80b100061844059872901c64bf45af8541186a3d1c0d04c3583363cec11c82c104c2097c840938296bf4c5c16c87c3084e477491d84e717860ca401b8de91af9109e5f180c7001208ec9144255818209541ce82550afa0004305830f01824dec1d887290e46) (ReplayFast.packedGroup 6 0x311463f83f918cd06565fd8c1107f2300a0b0c18717b902e602080b906e6307a05cc041017229ec01c846f08ca0cbc03d40b986ce148a020cb2702c2414c020851f182501060b0802314f6308c58b8c1320a613dc028851701722fdc613804117b9058619586d30da213d425f905302c2065459187510be62cdc2868b3e832b0584011805114f62fdc2fd85f3032a31ec5f88b43162e2d342104195a0a6014453d850d18e22fac58b8b4d16c905865fb805120a6065426b802309ee29ec0b0850d18e22fac58b818501723e5a0b0cbdd0046414c27a8a7b1786014436986d1024a06146a08c7b18ea2c5c287842118fe007420b81611e8e169450744d7865618d459b442196ae35045b64195964e2f742908b3b00860cac011805109ae10848cb81948843010c02884212201135e53d80b9162e308a210c051084102e600e8b5a8047414c27b84f500a229ec2378465024a15f427d8b4501722cdc59185f509ae149459583ad0a322c7c0c380228a4b2c8c59b82bd0566316c28b8b1f0c222cfc10881870a4902e653d8bc30afa0af415581ed181e11bc23280b9075d303e53d8bc306ce027c7a34b45986e414a597c41b0d1d13ee2be84fb20a62cbc60785170c212cbe8298635165d2d0e606818517e12cbe27a86d1024a30fc30844fb965e019c8298b4509f630f431a8375168530f62fc85eb180e14346064c37981e18d25a2cb2f00ce414c29085f516860ce41ba4b4380a229ec9a08a0e965f29ec5978bc30afa0af415581ed06c602ec3654b3b80ce4d02597c57d14f62f0c237845d1e8e027c1cf404183f2010234fc69f185501060c28041213a440253cc46f08ca0f9a40dc6d30d9a4ad2365c46f270d0f9e1f383ae8c6b14349aa46198c124d520b0c61902c2289230cc53f09a9149e7d283ac897f3e949aa41618a861352028c3491e8e12fc028816107d618d225fc4bf069229ec15582b90c321594293927904c601440b083e90c6b304c31a8b2f06962cca31ac34f06a6313a293ca7b0a4e2f0a30cca7b20060aac15c91948a4f11bc22e85a5073d12fe25f805102c230f459b44bf82c201447c98b2f06aa30da028c4bf00a211940b0846f075d12fe1a48a7b211505861a484bf0a460582292c1f913e1148e53d8fea897f12fc27dcc0f024a13d462d8beb14f62f0c6038185235512fe1ad835d097e148c27d8189024a13d462d8be48a47424c232812508ba1b4c23782bf09ea3e3c62e44fb824a13d48298c5b0a2e2f9462b905309ee13ec29985f117fd13ee02088030f7e0cac36544bf94f213ea0b0cc0f069229ec59b8bc320063d1c0b0852709ae1364291852516762d0c2d2864d1449058609284f518b62c7c8298517167e119422e86d308de0afc7c78b45181e2cdc597905309ee29ec801824706ae17bc59983e916861a6430c86351036201429981871645047e08f861904e212fc3c08160981f0494274915294f729ec607851f20a5303e6078c1298b71b4c3689374981f40f45938a7b0336307c53d90530a3a1b4c36884f51f4a0d5427e804302fa2fdc6138c2f0be2424c7fc4b978da21b3c28e868a90131b4436791f88ea317ec59746cb97fe2f1c7fb8c57186e0eac5c244fb89b2316a0cac6cb20a601045fd81950ea2303a0cac4d909f6304428a8c0d032a2ffa3a8c3f307d22e5c07f8c028d97414c02088031f061b2c606851720aa2fea365c6cb16f620243a8804100de007405d8b56987b30f41a78c52a37317b43ae51aba0a6145c63a81c30082301c3ae85f318a5454e36986d1252529ee81e905314f6304c88ac5110351424e34c90932165406e1ad8c1694f7414c81e8b2702fa0cac53d8c1f0a8a1504287850d17ee30bc88a877f0f92406c60d9117186529ee81e8521035129e61f48c1a94ef29e453b865d14f545361388ba8a22f1b3436784b50e5941263348c2ea07b40f488b9049229a146c829514da2720dac8a6511597ba309c88a8ff6a093412488b903d0332454c89c846508d6108c1f483eb185e0aac15c826305660a2c5ee8ba918262e7413883ff01b22a5a89cd1391825454e824903d06921194235805722a610747f89185817a4dea8a9d04900ae00ac15e846f057211ac09280bf017a022c00c83eb01a1412681e834903320acc15c915320820a348248c1b207a445c8bec357182d1a7634e8c2ea2a7445c81e914d98260d3460b513986a2306a88bc19f183d40f60cf903d183d4456609804f17b940f605e8199207a2fdc3df8bdd178e2df2859c69d183540f65fb88030332067c0be903d183d414e36986d1024a13d426a503d8da611bc15f846508ba049481e84f51f1e414a849c3e9185540f681e86d30da2049427a84d50a2a414e8298c2f0d3a12e42fd8c16a0a7306c61783e909f630aa81ecc13184e35045ee472585ba1c927c0c1cb1f01340e0e58d029f5713c47754f5f8e52496279ec3bd0b060d12758c50d0c12158274dc6ab1f95356615a92809a372ddc7b691a6984316fc6024b8d85aa16141a2480185b6205a1e1c2e1090a44e2023c37b1719009e01386ad0d623a6c1a4804719b20d4c74190412165011e6188c330eae3a0c1a58e8e804f1aac3568eb3186230cc358880119b22edc3ab8e83008e372c02983c302fa067c0ce8e071ca238c42708027018e308468d90930ee21efc7c190071f56)) (q (ReplayFast.packedGroup 6 0xacc15c828b004614840d1819508ca1b3c235822f084210745058a291406286c3348c6d06ae317220dc08f18661ca401186190a42068c91580230a42068c0ca82b305720a2c1178421126908be23286cf08d62022047c6190a42008c15e82b3032a068c93c841b141e276c5fb821d045e023a20dc02d05660ae4560828b004614840d1819508ca11ac597845d1fd2106a22ec2b9005a49e4159828b0da61b4436686cf0d2a130419485b108de117483a4b2f8a421194367846b0842107459786c1140628a45128a1b17ee17ec3348c5c965f11ac232841d005a49e4369845d0d9a0ae41f9923301a22da489c8057068e133490c9064901320245974a0b8d9e285415982b9051627f4232846b083a41245054ac1804614840d1922a956f1aa47e44ab3a2fa306a519cab7156628cc2c18a389567162c2c28ab2956f2adc51d858715811b2e0118bbe8c33307c365861897ff4c1c8e94619986618642738bfe9e833d045934bff8da21b4c5ff8023057a0aac1598eb11e92049c266922f0ac2182c39481e917ee471481d8f411635471698685229e931b443698bff1d62454c9aa4f418046062c5df4bffa60e3d0230ccc3309ce008c36986d117fe454c26a85130c3206842b246198a8218625ffc4cd26f92fee359925c96af008c5df8c2b04962e725a8c02316a22eec5ab81cf18151b2e60f86d30da21b2c093851309ce1352365cc330d960af41558023017e079c369846f0da20acc22e86cd05722fec14686ad1e9218248278565098e2ffa7a4cc330d962fec15c82b3051a41049aa4bfb88de119436686cf17f6471439686091e9147165fd86d30da21b343678fe300a601ec08b872f01da15042a6931a97f71b4c3688fe300a601ec2a2855126151b2e61980bf08de117436586b9222e182c1cf8bb68d9730cc237846505660ae423586cb0d5a2fec8e2828b08360674414913b0ac946ce289819d23651b2e05e86caa07705fc5ee46cb88ca11ac20e90790d953d062a2903a97ff139c5db84d50a8216c41cf4bfb8d5a3d025f5d2ed0f6d2f966038bff069a2fea5f0c47f04a92e160c6817f17d52e065c2834d17012f365f58be1069a2f923aac46f08ca1d525b4c45d08d614ea59cc46f08ca117423581f716712d460118b6916a22f325b4c1cb03922da293cc023057a0aac0f390251f2548ee05f81e696a307345a846198c321592915c02d1fdd471636886cf0a1e1a2a7a0c6d10d9e4712040c1ed03d202047a0522785f206d411c8ef9215a0434515924f00324bdc941522385ee48aa90ec2b5054e097a0a1c18d0392050a0e9c12f03a5486604c9322a4273324667834d199547e6277919c9fc300247f051bd81a612aa8dcc2c9234d46ae3f593430e65465e23c8f6d96ee3db489247598eb21fc28c2c2cb253144de24c86fea24b0b2494c427b846a09ea880c4310c8543a6179909ea16712445fc509d8862300a610c2f118413d8e17b8f629a9f353c9678e789cef0bd478d4e1f9c3e07fc73b50938aae1852845c2db24b1128e25181d8a0fb034c0894ff98e1e3daa714d07d1ff206340bf8e2896bf0bc45af50558166084a829c5550c29397e0e781c91cbd1d063a086d89f270af47c9503d8d62185a80fcde51bda06146564ff99c2e060c7234ff785b23412683c1cb1a0d3fae1778c049807300c59e4f0d84423c327c9c02303d13e460698f8f811a04427c0c2e1226d3dfe16981cd02292e961698ba49ec70b7438783129ebf0b2c6394f198ece2cf2784c2d906253c1e18081189d574bf48614e6ba60a1fc219ec33d1d0d395611a92ae9ca703640824defa1d20c4a6a0c2e30b461b8a695c1090ec21ee41834d0d8e1e07ca63fc7230b4645622e7c5a30b9d30660d7821d183131ee3308dc898eb0b64633c64d2235315e16c911a988b0b841314c418ba2184a61ec65f02ae38ba61bcf070225309e16591a6982308e4179828a981f04e41324c039e4e12a25b6c2f10a952d9e1758b5889473d8c2514151833e05425b2c48509321c3425b46358c6a394a5a6ce551bde073c6864b4585ea3e4226fc4df1f012d0e2428b3f892a12da40ac50310292cee17d9226966f07246954b2ba5d220da591c2d923ed205602781f9102a3fda3a8c75123c92c7e11c82df22491cf69c28bde87a70b6c1e94123891a129a090c12102461cf258bc2d91ebd29ee1118f4e8f6711fc3d988a293db0b64445c2391725206e16b87758ece3ba48d68b148ea33c6445147258c4e034c855469d811a2b8231ace6b07fe36c22bac5710aea0852292c4c1099216ca021c043004227b2291d307111513ee16a858508ee1b6226bc1c9004a0e2c0998f7f16cd12fe0e691b8867b0634721432f890a1c9205cc51b1fe5014601c802314ae407a011c023182d010633b8418804729ec01c846f08ca010401183710eea01ea011d0530046146c28a9354804702e4290905314f6400c028846508d63d4c011832f0842286c508833d08311086859869d18d90cbe05c9053065e065428f9354882f0b5c78488a2865f02e48298519032b05845fb40238172414c01181950842008c05c84f5024a0cbc6068c5b02c1065628b851902c20652011c0b918361a7453d90030a423d4c020802309ea01443688125142210841b3831b065e105c61f881a884316ec8c28040882f31041fc8eaa865f) (ReplayFast.packedGroup 6 0x23c448a8a310e56449422687b50f6e20ec3d587670f3e1bc4379810f259a19940fe856d038e01fc2708633103a06ca48ac30f10b923c6172891514620c3c4784a31859e4a7a48ac47908fe245438e891e943b0bdc50e4a2981b22e7250ec71302311c1600580171436037c50e8855002e004438280ed024e04945ed8bbd174e2e64138824b185a30a43548c30943b005c382800b1436037c5ea88c48e0b0ac40938011002e04ac3824a1b825604948ea489b9156226c31788ac941b036444d49d78d5a157a382c28b25a60a322bdc2a30515116e2c7845b0e0a115c2318f2b054e15ea22dc2a3055e3cac22d857a8b1b367c7ae447182c63d42129c10b021a00643fb917e80630bd416c81b504a600c415b846708e228ac12f858d141a275a509cdbd1b0a03e466540b5842a46741074031816a094c17a82d9062600c450981e52315284e9228031816a0bd45098ef705b23c540da8a1b1dca051c0188b72943702d404f8253016a079413284eb14360bd42d780bb0ae9286e05a82f5036a0b647ad8a131e2a30942e480bb1f7902d65098ef905ea3bdc0da82d91e06079c0a28a1b21fe02d48584a1b85b206d40f382f5142642242778f5b1e2a48947de805b1ced094e0da8a1305b20bd4129906114560b02506c05d00c6083a129c2f5036a283477282d91426094c1608139267a489c05d820f1e52170a506c02f14260bd485681b5143a0b642be857100023d6c27680bb1419063e50d8e47031e37b250dd2511bfa06446564a1385b20ae40118dea9423068c7148882941b3e941074a0b80460af47c981e70c0e2872504c67b25b1281e24d83371fa92816174821b21910df60de837c940716ec602482f843620ba4fec5e31f7927e621484a493ef108438149f58d0619f426a49f388522dba4f7c08d1e0527ae1758747a2121d1c892430585960c124f3c33726f120c60da8f35041e3c4c8fc81e690130b2461b91249007034c84c475587963f6a3a0c49d0dfd1cae17582c50d9711fc94f46b5890a40e234fc7671dd2479477f86d68c331264242870308421c120f1c5dd0bae13520eec1dd03c60b0229bc481096e1184293d1a107e912e6287862109a911be7be8fda88d716143f28835106e1e3c186924d2242479222ec2e3257a04d4795859709a9108628a8f2b0ae21cea20dc67516fd0f9e2b8851709a90cce23f82550666105a1dbcb1511460cce046857d17a1095e24a8256865b127c1c085d7076509be16c8dee832b00b402b8367068e1d3c19441518056054205cd14d17b9023e04783330c3202f480d8b26811f09bc19980b9011e18642908c3300460af436882b30346083c1968195076e2f645bc81fb17e2415c2058bcc876f148436883b716f607fc606905708162f921dbc6d103ee2ce482b840b1701065632c86190172065404784251866008c15586cd0d9e0ae44fb89f513e61a7c13089e70c5e0edc25a89ee876f11dc2488b59094a0a5c792432d87d20acc15e820f004614840d18195065a27cc5fb8bdd03ee2df2137c6190172065404784250a4230cc01182bd05560acc36686cf05721abc35a828d04c2068c107826f17ba2df45fb84b503ee27dc4fa89ef13ce27a44f5847705a2346a137c2bd0566083c011852103460ae414681950e561ca41db8bdd0d9a1b3c6178b7d17ee09bc0fb89f713ea27bc4f884770be2152a1dbc02305720aac13086cd0d9e27e45028a07140227fc5fb82d10bee069a199c0b90c32148401181a30c3202e440441a788ee12443a040b98c32148401180b90356069a196cc2b0d3230ba05ccc33011e02e43aa41a7811e30cc05c8a79011e30cc9aa80b99762069c21d80b8834f147c5d882b90566109c205828f1e5e0af45f640b985722ec420582b30a3e109c1478f2f0baa445a047c6190da6023c09381a70842106c05c8830834f069c0be808f0c32148419683330d823f1c0be846f08ca0f9c0be846f08ca0edc05991c88667049c369846f0da211942788c5b0a4d0cb622e89a684f737dc1478172834f023c093827b18b613c422e86190836008c15c82ab04c214840d386c115522d5c01b846b1762119495141a78c32023c093827b18b613c420d8c1b08ba41040938c5b09da1b2c19688051e8a2ea407e8c23164e04cc0d3432d8972308c2fb8bf684f71b2c30c84db011e20c422e86d10da6049c13d84f109aa147460d8c2f18260fe4196427b8c32136c04788311836117409381550a42008c36986d10556119436782b908d609844fe84ed09aa13dc28e853708321b044018ae314222bb45548f83092605ac6098333159a0fe4177827a93fb308c01182b90556098430c84db011e20c460d845d13fa304c5ab84fd1fa200dc4018f83066616e45d449fd80460ae415582610c32023c418845d0a422aa4360865913fa3e4c51849fd8d9e117455686cd155630cc0e58585154e1c9c3948aa5153a1244175921b225920c636884650d9e11ac34b88310841069e05f8b5a811f186404781a718360d7459349db859631e48d141a78c321484011808f034e20260ca892a8d3f0fcc12f8fc888371a7c60d422f906e0c3459e408f8046186429081a32456106c01186190a42068c0ca808f18660acc36686cf05720a2c117872708ba27f45098a1514162834504865926c20b2c4238749234d11765598618845f))) (q (q (ReplayFast.packedGroup 6 0x10dc40e488381a63baa43bc1ff03f63862430cb3d1191209e351910b06151bf66b88cf7039e35fa371c2fd024e04a45c7432f865e4c1c03c8860865f0cbc05c884d0dc621749838011017a02fc8148129002e03b45aa84cd098e0d242ae812510a2086c685860b1ca11b8e98380bd00ce40a437e885d024e0a4426684c70692157429082c710ee10cc371882710de086c42885d30425209e093829110b11b8e0928a1d0dc60c1c69587b901a61d0c353862704ca036446246e390fe197c37146fda0521484093812b0cb21bf414582e510ba21dc163843308d711ac18346fd8cb2217443b82c708661b8e35288270e9223c2235d10b0d490cbe98390290172049c09481250aae1b8c359832f026202f437e432fa052156c37186b30d5a155c9838011002e02f423580ed20521b8c35686b30172049c0958125065e0a32235c0b9024e04a40958125052221bc44188d3113a2354442826126be0b8410788e3116606bc2354885883623741df8e429107049c148886f11bd1b8e8148557260e02e40938129024a02f43718e5102621bf6107832fa6be0cba371c64d01720cbe20d8118826304c444c88b5045222f2098c1311142088c45441318436087447540b9865e04c405c82a314350cbe05c82f710fe134c05c82f705e61334346832f024e1b8c37e886f9c9e36b41388e168dfb004498446e3824a02e415181310256097c13084d305ee0bcc266868d065e0bd409386e30ef21bf44558c3d11051de60938125117e221432f8e2f02fe381237ec2190ca6034c31390ab11291b8e09280b9054604c409582610c4e0cbc81486e30406156443d887710c2197c21988228407131c9839029099a080a371c131024a02e4151812b0ca60982197c13101720bcc151812b024a098412f865301a6189c85588e2840701e42ae41d985aa16141df8344826302e417a8851109a04c442a82f310b20cbc425801700220bdc43f80ed0dc6087443984cd09a640a410185570d1a21dc0ec865f1aad1b8e179885905ee049c70b84cd205236b472682711c9e1aac94b432f824e049410c8157025e378a101c4d109a640a405e8bfe83b3005c00580df098e049c2698125002a07dc6bc8e2d141a195c69e80a11bca0724684413183b204c443d41c58b76353c0fd81f91a9104c619781c508ee1b1c05c82f505e60bdc172884d10aa21fc42c885105aa124411a81af04061eac41686d90afa04c437992c1107d080e428887f04062132197c30f0171080e11a82d50d8e0b9415982b1035e4b045af87ab107e20b45c48aa50e9e241a0e2c1c5083621ba0eccc65038b2134313888f01720a8c0e2830f0dc5071644784d301720bdc17984cd0d1a15f443b862705464a3417b82f305ea189c197886f05ca134426687230dfa21fc3648491038a237c46288b3043a2fe416681af049220fa0e2c491024a197c0ec88430f26071409388b1119e06bc10e8e1f0405071632f82cd0ef2393c0e28e04911f221c43d488987ae0e6a443c8770c5e21520b0c443207104c62dd8612817304c444980b9002e002c06f84c709a61b3432b8b5710a902e6449841b02620aac36686cf09a2131c18987290b6202e40b090291422225444b888f112212442c28b8d181617ec63840b989a2131c36685b1011e049c00584d302562fec356855b051a226c5a88bf7114a221c4448b57185e16e405c48a5817e3d0244dc127024a220c5fb903b177d224e09882ab025604946f546e78256049422fc2610e4a097a0b0c127024a05846038bbb03062f620b0c127024a05845c28bc88263226c0058015002204a409582dd0582000c0508d3d08be00042be86e90dce1334098831b214904c6094812b11360b74160845f000215f43748de900160054008800301421b9c3878d3d178213442668127024a02fc12981ab031e17940988893111e0fa421892ea91372acc47b857d167e2b8c456889b1152160c83b88a496b71bcc2f584a69137284416c84c709a62d6c32b889b16d12d6e2ab855516b52846093812514212da61888eb295c72acc5718b3e96b7002c008807a967f04a4008812b16320b02571c311156623dc05f8ae29673238c2c288de95c704945718d071a262b8e09281cf039a37d2559cab305b24c1c571884a963b055c6d24ab3862604a40958311058204940938b1d156523de00088f71e292c9e6ff8e490392346247bc1270016004409288f702fa38a45938b2f86e601ea593c2d911ee2b8e42a82d9024e04945718aeda03e060666081811c2d2b8e0938125203e005c00580df024e04bc0bf818b141a324247bcab310960b640338855022e2b8c489807908f223dc06c8bf3085e3312571c855159b11fc560d25511452ace09381250342212a555c5ad05c64cf2554c011002e03ba552c8a90fda23fa48ac49712292a764129262876f1d9c77483b694f3023c0234a29888a40e250ec2eb10fd245639384b68837106c2b6c0d910a9106e08b856d10aa2174167887b0e56479443f87670e26106c3db88f1a34e216240ec481167d1c1624c86658902111425b456d888a15b2319c71d0d6915b600b800b01be1c74242864503fb412c1fa41b3890a2dac2d0911880ff286c42a80d9002e002c50d80df1b1e08d400b800b1436037c3828697024e04a4095812514520b041728a1d01b20b3c5cd8d731af2) (ReplayFast.packedGroup 6 0x15c430b48d7835200ac0d148d5850609f41604561847e45721b6c151177213a409290790a220db42b08563201a2182469c0630971233e2608328919b1d3c5d848c98c9a1afa462c4890c8a1c6c61a859b0b1e1b9435d82a50a7a3ecc26a48c3879a011a460c627214522fe0f081db04fd03ce004800701e522f601590869177042c88f8a2a91731244918413182622cf244ac58315c10cf619e8df89063225436982f91e6a06d410786d11f4a138c1558831117202fc9a048b985f245fc15586d1106206d444a857d116a2d540468ae1126d22d617c81b5041e05bc36682e3116a447c085927e916b0b8c36682f9036a28ac7ab883091670b247b748b19b0e03e466648af9cbe343a43dc2c5230515b617c887a88c7118c2b641dd804607720d9c721036522b61568d589157008c85348a980462ff225cc02320610586240816088b71c2c22d412b825612e2453c6051e3d095e21b8256914b0bcc7a848a1805e16e2327c48b0c9d22762728e9a90b30abc42c415189d2054244ac2ab1f25224e2cc8c7c911b008c58d4249859a0922443c2d71de90a6e1768e1484030a6c100487f8d922d8a43dd22f243d21ce17c8c4890cf126c87d4861987e477a311c2fb0c4521762718b0a81c7138c0714859857a407242ac74f0b8604340858343064a0062426c49d13ea1c0a3bcc49d0dcf0b7417b85ce8d1b09043124619879610e44f345cf8e1e27dc7fc452389364902268c70b230d085e17b8715042d133663b84a484db1c3430c422585c61b9a03fc09f2321005642684d1099a049c094812b024a173c00a82db267a079c2be800104da08942d186cb0bca0bcc187807f017613e60e28d6903ee38fa03fc2db267a15f4000826d025204940f384cd09a6230c45980bf00fe4c1c346877884db04a409586cf05ee0b02112c87b0252049416d81e7011a4cf42be8ae0802b213400a933d05c6089442e40158b9e213409481250afa148c13682a305ca079c046801509f22aac43f885111710056094812503ce02342be85a30b4a214400a426d8afa0004094812b0d9609b427c46cb8d9a4aea27cc4f905860b7c42a885905d2088c365891690b3046c46088bb045e228a136c57d025204942d185a50236005413688c111762b84451808d106e079c18682df10c109b62d1812905920ba410f885904da22544288307011a1edc781876710c32cf442a485985d215f420b40158252046c0058011002e005448188b911fa2b84451821f011a20dc446830d1e062182291c57d0b9e213442c808d0a462b844774523916a168c4758221017e148a42cc57d109a04a409281e705c60b7c4778acd118d173e2e7884d024e04a4092885d05b6221c5a245cf909a173c094812b024a212c42c86cd05c62aac99e81e710ce15f4046847d00024e5c12a485985920494094887b153a2164371c2f925c9173e1648125045621cc2e786e310f6287441290b8910f02ec0f344f989a2131c094812503ce13e499e487f844623fc428c47d04a91d1e093812502ff407c0bf818b19691b9e2d1933c8b9f0b8c2e7456d88d20e8420c446f866e11ba181c3c308350a56164847d022509b608d8912844b046c78341318ece1fc44f9411b823610dc08d887b044a04c4093812b024a0a54373826d05460a34343887e84db049414a826d113a239c39e889711ae224c46f426d85920b9c8d38303112104c60988886844b04c408d84c70016005c26988510ada21ea098c87b0836286c16f82a3023604940988217044a0a5445742258236106c50d82a305be0894098c30108361c9c3898131143a09b2112c73d08361254092821711421d1c112832f16d62232450cb6b1141220e31388829143241439e88ae910f046c263800b002e134c428c65701be3baa136c1250e8e09b2424c713042d15b616f86e68237046c43d8849110e1c5c44d8887059204ac092856d10a20ba444883070f6e189c3b391e501a64c048614887914215b623f82c90ada20e444386d68adb1dbc2b691e4914304a409288a5162a023478088a0914b1dbc41c88a30afa04a40928ee5114321cc426889784524bd43f248498236200e38987048263049c09484ff02611d1e23f8f0524120c0e31387b710060992136c47f123237c437382df115d046e08d841b099a049c008801709a604ac136869514360a8c077828a852b0bac164847f060509b600b80110236106c14a80f30592049450d82df04da243446d891108fe0b9c181c89121ea2022136c2c9024e04943a3891f11ce22bc363847f05ce03946e48d9d1b4a09b44248303044a0cbc44b48498f6a1edc3d58767038e4e623a3c2eb0592049418387b50f6e20ec3b38b8911c6227420b8b15039e2ce43938e06852b049c3a3411b8592046c450887f05d60a54424891b1216124c3959125082e22443da84dd10761bcc896856b0cce198c6d3474795520a4214ac87f05d60a543a3890c852b21fc17584d3099a1a2c16481270256049423f89eb11222024313862f01a6233413382a30529228643f82c90256049417591250f6a1edc41d87671dd22284884890d082e22448f28b151e1615f431380d3011a23341338bd105be23ec04988a69143242c5c488e091271264449489b893245b244cc6591fb51d56339875491271c5c5b54891a3fa0c1a447c431053122162189196903b)) (q (ReplayFast.packedGroup 6 0x19de33b866d02352c6e16e870f0dc9116e2e2845a90e3057c4384b0b907623ca4fbc33b1ef923ce19b86f30de216ec32c8b0a91db1bdc21048e986864de244fc42910d5220e10b887890b70f2c21c8fda90af02cc42a48538cba1a8a373c4890dcd173e24f85ce909f127c37344b191d223d44798d3d11f111ae02b8ff08727057c43883bd219e21d21c7c15704ed057e0af8b5a8667034c62b43159c3a15720d9cee90ece47944418eee82bf057c0d9886282bf057c18a846b07260dec25a84b1084a125c34b913b10a610dc1c788810d9e0ccc44f446b862a12d421283930d2e21d4294843710d60e3c44082c91e62214c23586590cc22dfc42d415f82be21a218ac15f062a2f4c434431582be21a40d9808f07261a5c2198315071e220442b870d10ea21f444b833313ee213a18ac3150e9d15b624a856c862b042c086831518720d0c192c3250031227e43e91870b420aa41ec86e087270e4c43c483d8ca63c3a1c9c44509022aac440815f10d2120c222883d0726245443a439390d6124c1758bd30e3a0e4c43e483d8366023c1e1c74f10aa02c43fb439388fe20f20afc15f10ea0f0c38b881d07860e4c0d988578e2e12642e88fd916c212dc978851b22dd0f0e0af8875078612041c987212071100623e8a30878712041c9815f10ea245444081b310c621f423d887908662d7c1c7439387862204200885721e212d41c9884e90a70ba4429439388fa0c5c0498bdf0ed61f441c9857d11d9215e43e8499096a10048b3885305d2214420b838b1d1d10060af8874878710942228437071f21e4200886a86bf1c7414f415f83660e3c0af847d03660c54422887d1102218c1758a3110ae0f0c43c852908660d7c89247d585d628c20afc15f03660e3e1dd886282bf0b2423e8317108a057c15182e505fa21f442984850e1a088c7958b1b0611057e422847d062e21f4136815f05c6227c3ea838f0126213a44fc2c90e921dbc5ef91a7113d211618b884482bf057c4278b3984523d945ef435f8f761f341af4b1b8f6e15f458d41b396d206cc2f38b5b060222041758b6310f227ac892886b0f6e1d9c40e872f063621a423e82951462034c59c885696c7110c5b1863310f92d8e5ad81b316d22204175847f16c620f25b4c1b316b6110c5b2887d112e0c6c42788690b06105c4fbc2e9224e214a0d9c1b3093221d438b88e2836721d44408b5b036621f44fb844d16c7124c5af886a93ef2d6c3648319062e11fc3c487b7224906ce5ad90f1109e0b1c1758721090a110c25b849510d627ac43c83c310ae03645d089f710d202340d9440185d60c6418a84930cba10048844b5f85d60b2c404888311212d6e08b885e967f1f441c94b398ca63baa597c5ad25212c6e3e7838c96171e548e64ae3a39a1bdc7ed4ab38b06228a422c5830f6520f63638319062e11543ce883d0e92211490485ed0de52aae24c8713096d2aa616c8fa8954b190408d4a1d84560c2a00fc1b5054a08fc0f4801f1e25286e11c8c44942306d4197914f24a5283609c8fbe93ef37cc087434585ae0d124fac05d1df51ba624286e8915f3494457491f89121de248dc2f922d5246682d81148b9f0bdc16e848b0b9d1d1e3de87d30f6a20ec175849108ee2d6c3a349178e2644da182c5830609244e24b905c918b143c356855c917b066445e457389d615cc08d44db89b60634299400b8016231245ac00b116922ee00588ba8b9f002c2e746e780161b9a3bcc00b0ef12136005884c90ab002c42a458d801616321f3c00b07cd078e00581e29223002c4fa44218016108222ec00b08b909b6005826c921b002c913408180160202485c00b2431241e0058eec920b002c8a9486180162182481c00b265d187e005861e91ff002c78e48ef80164982476c00b1ed1192600586488c47002c31148c780164b0a439c00b2589219e00592b28153002c054484b801621ca3ffc00b24491cee0058da08caf002c43345c9801630fa05bc00b016d1676005919a89ab002c6cf44d380161ffa263c00b1705106e005912e865f002c2e443038016310a112c00b0b39080e00590dc8303002c88f415f80164442094c00b1fe5049e0058f76824b002c39d411b8016135200cc00b003100560ee814e802315f486f400b824e00540928e2902fa002c0088b2f030102e607d8dac802f03ec07f8c9e802b005408c884b024e04940af80b8802b212c1978015060608941014015822e131c26981290836195c00a811b11de231c476800b002e037c06c8d808253212c094832f1e06049c092815e802b212c19781c3002923b6476862f118d23f618488250f6d02e60948125206602e247dc1af23f523de2c18416860b11ec18248eb907642ca471c481088612da470c5bb221d1d1e23b83048adb0f2c21b841c8303049c092901f0e8e0602193cfcd064e0c7215ec56d0baa23c424d88e301660f2c21d8213057a3ca447090fc857b10ec33d82f91fea085445682a705760af447548f1879610ec24d8341008123ae0de92731a7619242a486c091cf120448a48e38baa049c82a456d8aae41ac2ab856d0baa19b481480b309da219a2b6c49b0ada0e0489d456d893610ec7fa83cb08320d0c47185d5002e002c2b680ec91c70f2c24d843b08320d042ab86490d812386794936891bf122c37448dda226458437f48db8c2a) (ReplayFast.packedGroup 6 0x30e619b85c318712e567a38b9503d130e619b849b22a209147be8c38909b1714426417582ea444c289860e9a9f17dc76b44f989f2353a562cc03158935c630a86130762138c19b83410ac535a62178431150135667d881e683bf15c428686050bc9060e0ef818284cf13ac1334d579b2a374407c8ce6909b0bdc42641839c32060c72e4d498372420a5b0c2f716c1007e0b7801f23320b02211c49d0dee108a695c0591e71007e1208171003d346e3668d1a9a4b1a1c4524d1b8912408a68cc4e324d5344e1c2808a9a1f12743184d0986ea1f362738f888f2b143c3ca43618fea1f341b04d0780a6015c87e4cfd92ca254c8af8962993f25ec8af89d297e3127474c81a9148f38745f845619e5e327a122c337148d04f6074856081a307ac0f68139027a0ad47d8824501a133de79d8bf0993f44545f84c7989360ec41d78795070231e2648c85d0ae216bc38785e497e306a45f881a098fb06a40d084e9209d31e628a8fae956f2adc1fa46bb804611ca020c3cb0c2a1aec28b804098ef49ec0f646bb8c2e236c43986490d7531c62758c4696f72dec6e54c6f836a0b6c8838f2298bb228c4e64531898214c22f4cc5d0bd131b617a81b505b63c8c61985750b5d317662d8ecf0be23b5262dc5ed0bee3b42624c10b1e85311e86681ea988b04e480a8f029887126c2208555066e185430b92c70b9a106a0b9cf2f22ae444c0b9916120bd30fe79b8f392402439c3244c3d881a02fc5094c39a302179261bc939124630844994c3588b22efc8758418986707b427781e6986324045de424587a20914873811a985f03a47d888d4985b091420c841d06863ce2615c235250930a630a86130a7a106a612cfa51ff5308e28d850f06e9306e19b8fce8e8324443a04c13879610640308ff4981b23c44304c0b85d60b9c4c64c07977a3a5a481c48b12052ff6343829097f303644a94bf189d215725f6c54d0c212f966a0863710c2172429e860e97bb00b47c54bdb8742101a3cec337239a1e741ba4bd9999638940c28e4297ab22c46df4081856a02025e6c1ed03d600d47d84bc980b23cda5e0c0eb01d200625dfc45921192ef62d5859902352eee34486811f592ea601191c0974f03f474245438a86153c08d4b9d87a218925cdc23f0d952e3e03381a0971b10e44794b85888223ca14dc65f05352e0e889916124452e060a2913324912dfe09c8f0303d61b7480a4b7d8b9a18525bdc0f91b1d2de621889bc94231c6c17185a31a8204d431b8a1096e70e040934919859224625b4c4d3188d2d8e2d4859702351a460ee82608c4309fc310869096371314838487f8b7e06bc43f882c90271f947e9881294a712349c48a0d8e32459a48ec7671dcd243e2c1858514a5242617582e715a524063688f5691871b44461415f85d6270208fc15f023d18ae0af862a8e6f057c39b47fd82be1ff23d7c15f0f5d1cfe0af873e8e73057c39c404787ae011a47cc2db08a923d6047904291cf18ec32585c891cb3b1c76484e306291126224903891b3155c7a948d194b61cf457848cb8b763faa44fc31b08964d9a441c7291e11174638885d0910343a49c088a490fb1f947798e3c803f106c00f487985c609b243ac557141a1b0a438c44d08a649142be838c88bf0b7c09c823908bd21ae39282608edb0bac111876c802311dc0d380110a9521a616b83451ee217b49ac486384724be2338c5551df517467ec85d10cd619c420d88610a921832103cb15040e228a422c6470e3e40da3bcc2a71a091d1e3a39208896339ac5d544558e5234121c9c44511cd0c661e79214862f1d943f7882d162a46b4253415f82be218c18b8871113e10c4441431788aa2204438847906320c5c258887d0d8e33f424786cf10d6433c43a83c310d20e4c42244b190e211e418c83170ef2218c25886e7091a33f2431c45511011de622a887118ca1de4218891c8ef312244388779113d217e34390e88f3b139c0f1415f82be0462258c4890e1e2c6c1f48c6e88ab1154438847906320c5c364849119fa10c443c445590e211e418c83170d92124467e842f08aa1dbc5f984b110c621c423c84550ede0a5c08a811301a6217c2488319062e45ec3f884a70d921e7441b8c650636236463a88d1235a232a46cc87108f211543b78297022a0bbc2488319062e45ec3f884a70d921e7441b88e5235a2362258c87108f20c6418b86c9092233f4217885f22f61fc4253879d106e20fc37984b1120223d463285eb114623e2480c4b112120c6418b887122f620fc24886f308f21b243f889f310be129c3ce8837120217ac4518b6318ca243a5b1c87108f20c6418b917b0d92124467e8425107e23ca480c31b120112c64848319062e21c48bd883f09221bc432c84790d9233f4217885f06021e7441b85e716c6189c7778b690961242618c831710e245ec41f84910de2196423c86c919fa10bc42f879d106e24245b186271dde2da463288f896d3217c3948319062e21c48bd883f09221bcc2dd9052921321c4248847906320c5c8bd87f117561b2467e842f13e6109441f890911e623d25b1c87108f20c6418b86c9092233f442f84250e521afa42fc319062e21c48bd87b7224a217a5b0c5d7109923fe16e88fe96bf122409386e088ab21c423c8319062e1b24248845496b7192435e854924ea046a59fcb3f0ed5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239609c8181232631c462243d999f612841a0872d05ee0b641e584a90fe61d8424e808f11ca206437b85d70bba29cc21180e104d2019c03880bd00ea040c2e183af01a60e0c00c8a2716a60702134c81905ee0b6424e8a4717e2284402f80e914ea0e9405687f700320f641344a75875e03041c18181264d29ce16c83a10686109c874934719ee02fc03a800300320f6c1ec90c52269206617b849d1a1e1c1c8ba88190816419c52348e599f60b641e584a90fe61d8425083410e5a0bdc24e808f189a396c47286f71826107420c83ab105604e48d280ed030234940608075185d20ae1d580e1093a29cc033810301a63d1c415826494e70b6417b8a470182158469c88d491cb127476589610bda17c447247f5980625e2300c4a90fea1d143f8876717021804538cc03127929b62c18587129d27766018a73156629c247fc2f70d0e343c3cacd25213e177484b459b9cb6127468787071d9638e40fc89dd1c690d0667d8c65068115ce17884218a9616ec6b48e6322ea07e479d8e3a868333ec2b9872305ba1b34210842509123cac372857d0b1e166c31e88ff0002408c2e483410f2a1852210ccfb0ae61c8c2108c5b08ea2b9c1dc8a6d13561c8c23a849105e212942a587f10b761d9c30985a317be250a536ca851502124414c8a751fee2e7c5364ae795ce33ec2b98c5b09521fc43b3872305ba12249538f2b0dca163c2cd863d023631e423a82f10a9635a62dd861522ea398c2a087c31b3d2b9e67d8ae70ae52fe6601895295cf1c8c16e8ecd0912483437283ed17f236522b9ccfb18ca108462d84750ae635a41dc83bd08622b9a6b4d36b1ad2357e610842f134915ce210857307720ef44d245738ae633ec7298475092212943f8876705ba272c5c084a31806261c6af89749ca711d46108df785ba11d44b18ee50946300c4aa89531abf0bcc92286530472317e130857d000207722b9cc5b12ce15cc4e74603980625ea2b9cc5b0842394c2448cfb05ba180c62f8f2b0dca346c6bf863d0ae6398c6af8ed9074a47b46fb4d5f8be207e476985131c75180e62d84211ca63b547e1904f1ca612a43fa8745091226ac4e98e990a5202c43018d5e9dab45d474cc4a90fe21d9c63c88bb1806346c4bd83830ca64ca406d8e3781ba0062301c5bb1f86180c82781f718a238dc6bf91ec9ca70ee41de8aea971b4cb49bc442188421a466328cfa884333ec16e86910e462e34212812589120f2c7958fdb0b1e1084092853f0c292e3667d847518b61a449538e53092212943f88767171a0bc474c4b8d892212943f7883b1719394e953872318f21da43b087eb0c3225ec0708e529d332f7c49d4a0385e2280c74c4c7997be2542348cc5b19f631e43488ef308ea317c76a8ef79dee258c251909d12aa3fdc4a94ef79842190c4e5865f213a261c7fb89748d2331e43488ef3877a3bcc77ac43113953bce1de849108ea12943f7883b12c23bb61788b8c8d2331e42488475094e1fbc41d8691084a23cc1788ee78862258a348cc7908ea1a44772c4750922129c3f8876717023084258893a97032f7c4a5469199f60b745c08963094642744aa895305e608e421c92450ca631343484b8185ba0bc46108643180a272c32c865f0b7642744c391cd22ea25d4179909f01d20e0c11c801903022e0263cccfb18b631e47598c5f1da23b562128c3909120f2c6bf80bd1fb6308c47f4ed188723b3263ccc5b18f23ace1de89ce98f3316c63c896712a22e944e74c79866e316c1e5861908723f6c63c817b016222ec4e989671a3610c41d292ef1cb53a6676c8e991cc53a6e71d8b491ac53a660fc81fb0c2a38ec6b18559169139861108c369c733b2c72d81fb1ab935867308e3903ee358262dc91f19f523763878b63212a3ee245fc9b1077e267a318c63111b900562778014823f008c45f404b8096047a1f3cffd07cd213638c884c985717e462d4bed8b3e2fb25b0cb6122952ea61678c2a84b309645d44b5385be44aa47dc21d11f52aa61798aa8942309f496a4a0b96a62842469c1b516a9224652b88d288e30be4238436d833e0db2159c2b3141514261648890823f142408f42538562094a486c2df12193a5e4d98885136d39de174895a9873454461c851508dd38be71788f29cd70ba417589669cbf11d44428a31174225ec9a189509cbb0ba44b04e4d8116006271fc431099938c64ab89992202267270ec4411c3938be40d883e8eeb0b5c3ba87f09c5b02f48a84e1f8862152a70ec3cb09360cdc7ed92c7063e19dc2e48ee29c2b0b7c445475598e620dc3e984a91f1a109421789630eaa2562703c73d12812bee5f9896a94d329a439e8afa9c0b026c6fecf4703d5221e3b38ee9110d37de6b18e3b03ee398a6f9c4a10e661faa6f7c221208937a616f891c8617087c1854de585921332300c5870c0120be163882e9bc706040f64601843a1802251c4910945192e9af900d0c96046a6d3cf2f1e7617341d843e79f860f9a00fc1b5003d368624d8d819e5e36049bc4d9f83f238ea48ecee912392eee16d82391552439c7d880eb1775363e2dd915097772eec84f4d879ca238c40c28cd891bb12747bd88dc8307060c6fc463182e6126c41486310a32425c211491da20624725b6c5bf16d93606797932c9aff1b4c9164a47893a06a410b8a469af3126c31892ff03c5) (ReplayFast.packedGroup 6 0x4f41788491094a152c3f885bb0ece274414c89a91316454459e808712f10eb61c6842308620eb2211c3b9075a433c4d5833710361d7c41083cb087218647ed80e10cb2041c35280670a420dd2043c0871fed0eb686789d2871b060c21282f1092238bc1ed4183892211d43ba84a4827b10c44e840d193aa1fb44a84081810203441a0896112ca160c16b83450eaa12444b3408199f604f410b80d101020d042208475071a129c2298491139e103c4ea88350b06060a1c6c7ef0fe220ec774840f09220bc4479413d81a20d0409e8ef5086211d44e8858315660d1441a845303071f441c6413d81a202041a08cfb027a0bdc1e584391fb6166c37b8ecc827b1284396842282471fd416b8c73139642744ba40d181020d0467d80d1024604f410b8966827b3b9c09184a90fe23ba44b2896719fa1fb424e8b71109a04f449d412388ea124425387f11dd2048c4b28ee70fda155439483ad0c2a232c4aa412388ea124425381830fe1034667d8341010211d40688217088215543948f79140615f44ea8ae10126228c4a8883700821f4c09140d199f6020423a80d10996158424e8b71063e21322b0c43113a5132e212849105e2129c58587ee81a333ec1a080810ac203442658ed08ac315840404087817a021a2b0c49109521fbc41d8eec810333ec1a080810ac21fc421084a88ac3060c210c42f12b10eb647c893a83071d9c4b28bdf17f224ec16c891c810333ec040821708ea060c1d68d5f08410eb610b83ad084310bc4d543ad8e520bc460285bb1cc618540fc81fb0aae3a6a0c1ccfb01020d0425487f103060eb47748217081d0eb667d83ad030612a41a0847518421fc416c89cd123a3b921d6c18319f602041a082170759060e0c184a90fe233ec0408217068211d4394856105b23c2415682e508422e4c4ea442188ea10822b0c2170c061ca42b9418399f60d04040818309521fc43b38217011e0eb433d82f3213e03a4075823905b2085c1f190e311760604623814517750eb625487f11dd211d41d684a393aa25ec95089ce875b30846018974830712a43f88ee90e5223e47fb87f50fda29c209ec147104902060408e8e81a312a43f88ee901a204f43fa87ed103104f616d91f681a312a43f88ee908ea060a040c3db027a33ec06887190102259c23a89550946258a0c1c9d303062752040ccfb0682034409e8081075a132e16c84a90fe21d9c38c8794875b12a43f88ee90e3211d456287f503071f044bd408188ea0bc42a585bb0102021c8ba80bd1b4e060a040c7f508ea0bc42a585bb0c86196425487f11dd21fb41888eef05ae206431381a7002245d42be83ad17da15044308f3b04862e740408182875b0eb40b98183017a2f6209ec3db0c0212a43f8876719f6034438c8341027a158416c879505e611d432182f10a9619642dd88a5213e425c26584c1010e02f432b456189521fc4774871908ea1fd43f68819193e0b5c16d864305e2152c32c85bb22ea00443058c770f863fea09ec60109521fc47748cfb05e6034438c834108ea1c1c3fa87ed1dde189c40c82db193e023c32182f10a9619642b080eb01d222ec0c0813d142230bc5ce90e700ea04ec5ff81aa827b3fec0f6860b027a02f40d44561851e0a4415a823f048205ac0b48560903324f484e894c8e0f1d9c38c82d90e0e1e5663c891d13a91c1e17984750c860bc42a586590b76229484f816901d2126c0438075017a41b400c460189521fc477483410c0233ea318c7f11dd2180667e89ed12c9158620d8de2884f2dec66c40d187b633ec213849d01a23dac2dd82f706820c4c25487f11dd20b6416d860113b9109e67d834101a2108e25487f11dd211d477b840f93aa2acc4e7440b80be03b21f1cee518f1034606883db886210bc4d343d9817e44d20c1cd61027b21dc6a581f91a89034609e80d1068233ec250872d07960f645c184a10e5a15941e583db03062f640158fef00f60d0c21143db89521fc4774826887b3128439686f70b7612a43f88ee905ee0f644ee863109521fc477482911ff60a3407580e9054a1804134818103ce2f6493881ec87b30bdc3ca43af8a32425a134c937156624ca09ec4a106821cb467d80d11a1e2e0c2b28269027a0eb6601892484d309a425083410e5a33ec17b849d0e0e45d42cd840b081e3b8c1d6934712220e0c32a8c090031052632a80dd029109a625083410e5a33ec0688d0f17061594491813d9c52479c015917500f5034667d84a90fe23ba425083410e5a023c13489dd105620642dd80d10c020f2c24e813d074a02c43fb83e308e504f617b83cb0846177424e83af070604f46488bf1017e37f209ec0eb01d206041ec801881a312841a0872d19f612a43f88ee904d22774047882b1032177421383ab06860e8437b85bb05ee12741888561017e01d400183db027a32440688600827b0a3c09e82b51c991586047856101820a3c15b83db187920ae1e582f7093a313472d859b062216ec37b8c13083a10641d58d5d0c0207dc71a8da1185e026c1ecc075018109a667d83cb09420d0439682f7093a023c16c83d910321bdc2eb85dd14e6108c1348071017a01d42e183af0706006451392b103810f661ec8cfb05b20f2c25487f30ec212841a0872d05ee12740478c4d1cb6166c37b8c13083a10641d58d5d03ee38d46d080e91056)) (q (ReplayFast.packedGroup 6 0x23fa1c6c041071a049447988ff88f223ee4d9888f130123ce3918479092223cc4728081094923ce24888ca91e32fcc4b748e58fe227b44da48dd892200c4465c96f173e26ca3d6c3c90f5921de09f81aa90c301e4060484d89220bac71f482b94d22c4a3c3c4fb106e1f4c3c384a89033252c2c589cc900304b40d547c385f23ea2073c0b301cd1e562ea90930ee91e1e37583da8eeb02cc8aa475585d6274a383c16300f24a2a00fc023003d04960928cfa8ddb282c3f887fb0dda1d246058f848ddb1d9c4cd90f915f51bae2f1867c8dcf0ef47c646a3931a274c4ce82e71cbd19f605991508c63089c85041d597e62f7c51d4125824a085c0ea80410c6219b463289d48cdb124463289cd09462eac01887f11e3225e2318c2bd02490ee605985d522a904960ea8041024a18c41dc866d0cfa1a8c1de8f8d0fe21d9c7b18c788d47491c4e7467da48e274a336c9cd13a2253c1de867d17bd0ee6318866d0d4610c437383bd1f1a1fcc3a183b90062180a373c91f139d1a8e48f89d28cdb18c4336467d8ece1fc47c6466da24e2752318c475092218c432b860108620a644c384b1127d195e24884750cae10c414c8b9f006225a232bc475139626241de8feb0b7643b2318c49108ea04f42518601086212943f787f10fe620ec3b3874317be2e042eb863102c611c432c86ed0b764152318c2390862248429586a70c4e12249254601939612c44a644a3939a12c44a7413d806204f44bc8b9f13a10ee617a849d0e1e3fe438185df0cb219f446e413d816622d2092c041075a075409289d50ac24a9c63c87670fe212a41dc84a31355049623a8491038a04943f8876717be175c4a7894d1aca1c8c14c8ff7127d049623a84a5084a04f41ed82dd0e4604922ebcbf317be24f2251c0b30baa4542211cbdf0bae29ac122c7231fed075621181d50082085c36a873d048a25444a58491077a29b41a24245842e1b5401882450922128c117897a848b0b6c40b87f105ae0bd423a8f3d094a109421783cb134a02cc19b88f113ce3f6c5a282450b86017c33d8c3e862f0b5c23a83168baf2fcc5ef8a3c8b372fcc54d442383aa0af615e804086830a9c8b841d580820d0421181d5224e15ce218873d12960ef45958ab283ab449c0ea44238682010421184310ae61fc43b38ee910022c5455990c68ae711d425284a909223aca211c42314d21244265c73d05ae3cf453244238daa02cc636808d15c2160c4e5434180820d041d6c49d14190e3605985d522ee35c21a0c04105ea0d040e29171056a0a9c21884750e7a49a44a8893d09224be42524341808207140eac73d1299071617a81b522e1060e2e4861282b72f7c04981d482b30b542c586c717be024c3b2876b23b61eac3c790da81470bcc33d913d08a9020621889b2808302044ad80a319f6126c04089b700821b9c4da4041810233ec05189b7042e26cc020815b030618647f1926912de0cdc24d83cb0872056420c80ad120e19f434181c50caa078c771811a838b10e41e5936715c60c7c5b04183866e1b5410b89b30936343c2eb861901d203ac934896f05b223fc11c807911ca29d470987f70f0d056e0408cfb042e26cc21880411362267c45f85291f1a1fc43f98ee90ec21d0c8af84fb12de25140ad8105020e1a9c069806d0c4e303c496415b842e26cc24d80e110be2604352865904e240047978e2482b3126c19b83cb083219f48a8831f03c5028e23c82f10dd633ec24d8041010226c485985bf184221044218e1f0a9622fc3d487931366109419b8c39014602c41e590fd11f63f6c07089450cb219ec16d89811a563cdc778919512dd021e2df8e1e808302044ad8cfb219e02044db8479008233ec04081591c3a10bc4cf4041808233ec0408479092226d44d9872308620a644c08ff7173e25ba020ccfb0102021c39484770daa0564217899f00820e320acc72905e2152c2dd91750c2a155c3e1892d038a02f46c3408788ee12444d98431053212944c087f11dd2457c4f6896e810302041de808712c20d040438081077a33ec0ad89cd077a056410b89ce82b7021c0ad8081077a0ee41a082f1139a124416a87ed0b1620b40d3883b084a23cc4d2408799f6021c1d6808719f6056c0e1808107720d040c18729071a1cf4541408799f6056c1a080870e7a108a043ccfb02b6070c04083b90682021c394873d13520e362aa8f7911b63f7a043c2f108ea021c24882d50fda162c41681a71076109447983da82b702041de815b12c2056c67d838d075b433c4b3438d99f6056c04083b90682060c394893b188625620c1c4750922258c7738299094a18c44aa415b81020ef467d818302b6085c4e7815b030602041de8341139a0bc424883bd0772132c4d2415b830602041de8341071a27340acc3bd07723acc77a89cb134a206c3af87a710420f2c21c86191fb6038432c8687130e09dc08281070d461a940ad815902ae035c316880a871b060c04083bd06820e344e6418381020d0467d83ad0306085c1dc85731c3a29422b9c729042e0ee462189aa830733ec1a0808107720eb40c185731c3a293a2b9c729188626a20c1c2f119f60d0404083ad092233ec04083b9030601044a184cb903620fc5c24041884a126c39488f900821524606900d0cda18e46168b9c875b0ee423a83ad010e108e86789d4810f) (ReplayFast.packedGroup 6 0x10c421287b510764d8432c8011140a002e0058a5a857b0af48dc8a3e86171804068804109220c2c89287b70f7a1d9c3e98bab062f2f7c52c430b85d611d418591250f6e1ef43b387d316ee2e842558e6901a61582185c23905d6124423a82c9109a004418582f9224a133491887b50f6e1ef421285bb10761f4c9b084a70cb2195c059917122620ec40de867110961b02185ca2f0e7a2a22008c49108ea00443db87bd0ece1f4c2538bdf10362972008c475059221341758491105e0c2c52d8a5d13be0c5c2ab883b00224d84212865911b10a5e30080d100821a8c376878708ea10a45b3866916ee1fc49a187fb0e921d9c3238987143a0a5c0da8927059227bc08a429794ee0a5c4f4464788ea10a45b3866916ee1fc49a187fb0e921d9c3f7883b06020c2c8598a011be60a5e32382968f0f4d0c24891250f7a1f4c5d589ba8ddb1a8c30080d100824d0c18084a1224a1edc37687670e6646f42b04779836a1b8a376c49108ea1ed43de883b0fa64d845bb8bab0cb210944648b008d47180406880410c0644943db82df123a26fa336c30119f5195e40d8b048c03034402086010c0711d42148f6c8c0325c417584751461175e21491968ac3191c50d44b18716320a201c6690805103e87488a51fc2017c7e29228842b2f7c51741d3a3b21fba09ec22703a5034606884a1042a04f408c4297827231147c88264827b010423a9389138210a425287f10ece04f414b83e3006231e21f1c7f10ece2fcc4bd429781e211d49c489c1085212943f88ee90ece259c4e783bd0c0631e4207898d01ca0a5c422871f027239846dc4297931a03943478c7b13a504f623a9389138210a425287f10ece2fcc5ef8ee9052e07c41f18ab30ac231e494e813c87c72b0c0188a66852f11d49c489c1085212943f88767139e0ef41f189c112ce11d44e783bd271210a425287f11dd2180c2078239048a47c461b42458442390a10ac0d10082128408c849108ea091421484a50fde1fc441d87671dd22e2410a898717be0ef46108ab3127e25543368656842b0bcc23a8491085212943f88ee90ece1fbc41d8bf309622acc351866d027a180425185d722121fa405982dd052e16ec6aa8113042a034c0de812722351a8e23a8491085212943f88ee90fde20ec3b38bf309622acc1de8c2112ca4a746fb44b18ece2e044ba82db0062258448e91c3139a4a744e54245892211d435189bb175612c43f889470ece00c412246a388ea26ec1de8c2112b915865638a95006229aa211cab3137d0e36559898a848b2fcc4b841c5816201cc06040d180820914068838d038a264c4f987f10ece4c920e2c4751416264c4f987f10ac21bb2068c2450942046421189f30d461a443f88ee9038a0342351c9f30fe21d9c5ef87ef107611d45c481c5127e175c11c82d91fee2e4c391894e88470104211869185ba1c8c92c4423a71211d40e28779086212943f887670f29091612280410d224e2423a8423138227cc3f887671dd22fcc4ea80d1133a1a8c4bd442388ea108c4f987ef0fe220ec3b38b8917e62f7c2b0898b12d224fc4be86a385be220c1568b928ac31d9c5ef85611336250470a8afa8ac31ca447c8ff70bad108e21189930e52158421789bf130625744d0831705da2384829456188ea12943f8876717e62f7c4a382db137e24744b8442388ea128421184a7094a109408c82f30e52115447c8f09054a158441f86a30cb21bc4178895c8d471b0c147828d0aae14f484b45618ece206c0ea44238fe21d9c5f98bdf08462b745228e151541108e47c8946848b15840208475271209142118431173e12943f787f10ece1e1c35192a718f11e1e41d8431053220ac565920d152d108e3c389d2848b4e2423a88dd086212943f8876717be09144ce86d508ea4a9c2114245a712237421884a50fde20ec5cf88e50cba470c718824512a523964728a35241a2912472c4a1254e046246ec8dd13e61fc43b38bf3133209144bb48dd95b623463918f2c9057470c4aa4787937a27cc3f7883b171226222b0c0410ac211d49c48787105610c445fc4a50fe21d9c63c478788ea1e1c21884a50fde1fc441d876717be1e548e1893a8f2b2f7c4a347878ef227cc3f8876717be25323bcc8d116091676216865d0c851586020938908ea16744ea89d30ac226745cf84a505b625ec2f0c91d0fe1167623a859d094a27cc5bc459d8fde1fc441d87671dd22fcc2ce85db238625946f48cfc8bb726fc6f489708b3b27446f489768883167415f890c88330bac4db43619892037a199cbf3153d0af61639298824b3a5c4c84041808233ea040c71f1f0101060928081042e26dc0928041057a020423c80b3093626c41998361117e19f419b84410bb61784963831f02350d864c0847909220bd42538feb0fe216ec3b38ee91e6a251447887e51e121c7c4da43339362126c248867b141224b41e5843b1fb6106445f899f0656129c217806d0a5a0d82040c0410166020415e8125136226dc79885e30e1e27f433e89b5128a22fc3c340818922010415e81250ef222fc465867d08f202042dd85db0bc2129447d854b0fe2239414b876704060ccc0894779892226cc4658f8d08f21fc447d88dd0ece23941d6c94505a6044c069865318ad0e3639482f522e21de43ca42bd857a04941c68041075a26da1c6c38d024a))) (q (q (ReplayFast.packedGroup 6 0x71e17382c7038d11461bd8f7308e60f443ff424d885610b457241c781b24b2411a81c6849304bc49841c78f6e1e7c3b38113021e09341278451039e071c124432d8c9e127c245902b065a177447681e3024e4aa446144e589ca1b822b0c49f016648fa054c2fd0e12467c2b080a9054a15bc39d837d86fa046a2b7c7090c6e3d9a2b0c4c90bbe2da2272c5950b4e1352266c90b20c9132e2d389028957257c3e18972816b0ad411e80b4894f02c400c44a388fa2462246c1b9231d11d601b8906828f051c43584f2836f06dc89a43338a560cca1bcc3cf003106c61bc85bd0b0206c42b7429b8b7e0a6a227d0d50d490b861dd85290bf909b6170826c88471c448a2440581e236e214dc8430f2621043d4829a876727d41d9440389020fd21f1c2d70d3d0ef609c8f03188a1c9490e43338bfe0e2c78642bd8d9a2dcc7ac4277836a0be45cd4267988e0ad413342698c5e14220e9c673122d064e1408fa2824b19d40c98fd6820b04145f9410799f6002e005833303a5002e1348479020e0af4005822f0ff61d244c889b5184e2602083c10703a604940c4c2f70489041e23c804100160af44d6822f0fe61d0c3b087f11dd21d9c3f787df0f4a10a424783ad130221944da89b305ae479436b88a30cc2035c314862d04ee101497381070a16013c1aa818900de202c3a6857f0ff90eb60728980862f130418b42018cb2080215ec2bd0942074c08c8333a3de049218bc5cb0b190c2e8678124857b33ec020800b135a074c11c82d908f208bc15e87f083a711e4020800b135a08bc3f8876711e10496092800b136d04960e98125001601044d68429058a465c56442c58852124417786690616113c5ac412584d204940e9831700160b142b080d308f208bc3ac8990858b11e44c887d512dd04960e98317024a002c02084a10e661fac23c822f058a3c9c199438d8912194c92541d3801601041c689ad001610a424881d3089e0c2c4c041d3845e074c4c0438d862e04940058269136211e411787ef0fe220ec3b390b311e2256c01883ac862f11e4092800b04d208bc4d889b50fde1fc441d87671dd22e2447887e5130238544a2430b9712039420142c5858a10a41178b670ff619743a492a515690b165578af1058a2132092c041001604944d685d7136d004636482f10c861ec4331866700210496134800b024a11e4185871b045e1fc43b387eb11e10c2e23c822f0fde1fc441d876711e226444db89b505b2222c5c48980824b11e418580412712002c46581250e463fdc18b430b84d2002c23c812506160c5e47d89b68617002c020938908f2232c7fb8239045e1fc4250873105b20af65c989b484d3010400589ac820b036490540f588b631fc2d18d4101ea041426a42378ed61e3c0eb422f891e27e2091cb9f137904162728616801719b467d800b0246041411791ef00160af417b8237048b1c547844237891e128c2b984ca845f091409141d58166058c8b9412389420464082800b1ec611d4020800b219e048c214848f094a1fc4774876703aa2fcc51988a282473d8c1174105824608dc67d800b224e002c8f7824508ea10a424784a50fe23ba415e830b01ca010407887f30ec209a409c82df020a36f406983bd04be2d2c62e426981e209a40838dad030a46a46d2430b871a261a15ed0cf001509160058041219e47bc4dd89bf077a160c1a284530f6508de020823708ea0af44c94237824611d4020800b048a10a424784a50fe21d9c867830b0e1e03c411b83bd062e03946e8431797e625a2185c0410016091486784750852123c25287f11dd21d9c11b83bd15661fd2122cf63219e08be4dd8971045e108a091c4a10246091414bc0310231091667d8123052e002c7b18b2308ea10a424784a50fe23ba43b3823905be24744b289cd077a0914134813917de097c32a80d31f1e311a14bc123001601040af8f6316460a5c12380410bb61fc20c9c5cb0b8a2d6a091c00b008211d40c982bd02be048a15ec48f085212943f8876715f5048e23a848f085212943f8876702460ef4867823797e625d2091c475091e10a425287f105b63ba411b81230e1e341211bc2db0e3234120c9c193046e12344c990cf25120a5e4dd86e7137908de23a84a5175608dc0af85d115b1057e16d815e846f4b848678b0083271fc43b38b3d12e1057e38a8d0481a310a4266400b80160344020815f138211d42478429117d057e23a815f0326123c2148c0b1bc9064e23a823705be242456982c9234e09543db87bd011a1f3c77487d3052e2c1c36c81930afa3c4c5454297a6862c0c1de88711755064e16491a70f6e1d9c25580d30f7a1f4c3dd87851dd211d44ed881b0db2189c254857d01fe2c848728a1f025a087c0c94237846e123c21484a50fe21d9c6f282e70b3508de484823682bf11d40af89c1091e10a425287f10ece0a5c18084a10956034c2b091aa852f11d42478429094a1fc414b82df13aa205c4b3429785d237920afc47502be123c21483e30949057e23a815f046f28c455c400b81a2180c0054215856a0a9c1314011846e1eba005c2970c020344020830b09220af43db87bd0ece1f4c5d5831708ea0af43de87d316ee10c421282eb09221ed441d86f30b764d8432c84a70f6e1d9c00882150c8e2f7c00546478cae23643ba401188ea0af43de87d316ee) (ReplayFast.packedGroup 6 0x38e49789bb137a14ac11082d91c8e038c09e91e9208a260a0e8c2d90ae626fc16b86c7035e08743f28585105a20d441b878f061a07448f2812d01a6382412f90b5130515ce0408b79091611e45b6884f138114f630986150a7a0892020c0c50081152e36783c289d727345b689d4840f1d9c7748206857f0abc15190ee818b031415f83c28937126c8ad44d18afa47d2185cd3d061512a64a984a919f606244b38491001602044b2847705b2121c2688421894a0c6c21044d18fe2222c443895d058a2552254ccfb0952258c0058d3d219e11e421882d912ca259c248888f094a218c4aa44a999f6258c0058431094211e426884a90e5a259c7fb829912a912a6218896109a22594254893b013e28ac36784eb16de1d3c4ae44eb886225842688965095224ec16c85e089531f9441b87d3063612a41df895889a311e4218848b109e259c2488299094a25543f88767107a194c49d8c5709570b4c83e408189160202043c2f1010d12267148fb523cd116e0d188d725ad114e24387671dd2479458a8eef1146034c04686270afa227c1cf43bb81ba38220a0c1412639069e18d931682431af48ff935e818b1d3c18d808e80230bc436481af05a611e45b7854b0c86069c3f787f10ff6170433485890f561d9c0908011018a044a1c8c7f1085e1292170c8c306461722166cc0702350aee337927484ef11e445940d1891e0b9c165847701a101fe801807e849f2164108424d913a3f2c275860e8493451c65b860e84771d9c9324203a522230c5de41f586f63f047aa41d799ca4c0c1a88cda836300dc194416d80c203ba080c949049225ca03bc07700e6006201fc101165e00fa09ace951b1a03fc66940f5849a1adc57e40179afa005c6b580fd192503ae04d8de6807f00fc0808119006200fc3f58101023203ac01f80f50e3e1c8c387895f139227144c289310406270a07ac135047603d209acb7f02722fbc2e3863f0ca206e408d80bf23c24472082c515023503d6922865316fe2fbc0c0823d00e22d8c0b6911c81d7040401f823902320bcc171865318be491201fc119007e1a442c08973023200fc34881f30202046407580f5007e0bd40da82e30d9a04143648985046a075c17789af08fa4abc15d812d0dba1b7c1c881e6820b040408c80eb01ea00fc17a81b515f22b5c23e82350776075a07ac2cd007d03ae01f8101036a07c417186cd116a02bc45d84ab0202046401f82f5036a22d405788bb0d9608cc17182770302079c09689af08fa4aba01fc101023200fc38f81350b02168c5f2403f820204649538973007e03ac4af89c5130a0b3c828876503ea26ba075c573139100fe0808119254e25cc4d78101023203d417982e308fa2fcc3b2883b1386257c43689c9138a473c2df86c90fd21bbc4dc86590cb600fc11984891392270c4af85bf01b2040417186cd08a635fc147828d01d647b461780371b1900fe23e8bf30eca06c43b487a10ec21dac3a280d9059e4abc12782bb0d361a64315857d020a04243a985ff05c200fc010822100dd114e08588bb1732114600380de87772fcc3b487a101b20b3c08082e30d9a4abc127812d0c4e079c0f484890723026c1b087e081eb040408c870f01ea07ca1b7c0b30ffe084a166d12702010aee06c82cf255e044c096876524b607a214dc11b17fe4b72101d14304420a6a080c2030202483408c42758b421c2c22d84d116be0a8c2e587010a1e1832128c0ab22f108de152857a82b70b4c0ad42039292080c08081191a7a0b7439184890dca189c4b98ba90f460c345ef89ae8407040408c8203153234f456782dd0e4603645ef87690f4212248ac86e50b1e189c093825113fe15045be42038202234408c41018202270a100c0b30936114209ec2391f6e157c8f4850f1149043e13a86f08203252408c820105ea040411b8101040215fc4e48119138a04f408789850b1a075e96d8202821f04642bf89c9040204044e2813d091608e408789312496089c29586511c8e47a467a88a4827b0b4c4d7858717be11f404980b30eca1dac41d878f0fa204f44c2865f05de2e2437786f1137216ec229867d07220eec4d1413d80020b7436687c3047235540d681bd03ad040608c8c6512e60b3408c820105ea15fc4e486c90d9a27140808985046a197c1778f331372215c4d78bdf01661d943d287ab252a09ca080c9730232080416e8101091604f4498913f0c6104f608c820112e6040416e816309161b34059837b0dc6355490b82bb037a193c42b812711de3f8446f846125ae149c0d1836f0895040606c82cd135e161c5ef809301661dac3b4878f0ec204f40808930840304644af85a704021c7c7c0848b174a26ba100c5a70afe27244af85bf239e087408c89c50402261432f8e4b2376393a100c2d3035e0b7417982390b361b2441d87910f56080437745a7823216042bf81191392257c2df8ba5135e087436681f3138a272472583c31ffa26e482b928e846f1c7c78442038d1e03c457f8dc8821f08e45c882d305ba1b3405986e31aaa06b40de82031206315c130857d01a604b442b8bcf0182023411b810e83af075c101918c8b371e2c329924504c215f48b1458d8d9a215a080c6e302c6485c0d680e103ae04040968b8e8b031c7c0f94325815a02c4192457f8ae647bc08c45739a1a04622b7c5450235)) (q (ReplayFast.packedGroup 6 0x73c13a8131010225e20e7c131062e02041f383ed12f604c4214848f08ee12943f88ee90ece0204162896b12d21ca458a88a311f224f47bf81cf175a37d21f6c4290102465c4bd43e78852123c18b83db88ee15fc25243178262020418b830b12f10c5e098808112d604c40408107062e351c4bc4317810225ec4f5897684eb09d408342258e2243042118675062e171487986491a7e089203fc5a523ea01fa101c96112ca3d7c4ad41e3893e027c2439291024241ec2cc832509a640ac2ee81e304060adc9394391836e129a0e0c2fd03810e360be84888537121c266413d85b204f2057cb9705350196057806486ff01fc5d64121890e0482072c09b01c90c5e2648316848f12a45374011848e00420dbc097036d0ace23c88688553115c61a429b856a188214cc2ab0565096e4578df8848b24944b484a902ae08642bd422f845e34440e68d02845f384459b8e6684230ba44b241ef8e22174c406866b0a7907663d683e283a320441f38f7c834f118423688ee83330aa4461832303c5056651c8a4910f6290a07bc1af02b103ce079938d01ee0282090c10b079e04820c9c57d00020e520c4c2e7131505a652c890f14b905962a186c082930f5c1ca414187d20fb205ac25b03dd0206250824700220a5c0838cfb0102091c0088b17016a0c6c1ed40b5810202d423b824700222c5c25080c514a6074205ac0811a7a0204123801105ea02d475589d4816b253c16984790102091c0088b1713a210c417a82d909220a64252898b0fe208e43b382bf022a034c046911b1c1213cc3208023065e44c400190091a7605c410988a5182202f43448fe1053648a2040c107094204640a08247002202d40a482d9010205944e689bb13e6218c2c441658282091c00880b50292020423c89cd139e1244243831b110e0e444d24141848e004405a814102930bd4122414185b2020405a8479028205940a48947129e218c1174149a71211e40a489bf045e1fc463a8767095505960a08239016a0b6412380110cf611c40b2864d2009059633d823905b23edc21d8f528283020423c8041271205040a48947127e0b144a8414989f6076441b87d3045e0c6c4d04141831226fa040c107016a020467d40b5820e091c00880b5094205a408c40b5894206641238011023202d40b28141034e08420a0c23905ea0b640a4816308e2477459d814103260df605787f6829308e417a82d901324d4c20786f70cfe1a14898890b000600640a48d3a842312841238011023202d40b2823905ea0b6439686530c9e0e3488d816308e247740698591179e06a44628861011a4e2423c84a50fe21d9c088416584720bd416c809902ca343c42f84c30bb208445e04099837602ac1bf8099011502d612380110942046416c82f5093615840cc872d0d1e193c05a931906fa0e320b2c1990e5a4914329857d000202d41c6924904c60b0406d81bb003202bc03881650aa6084a05ad2450afa000432782b5016a02ac0578d4c86fb0dbc3ff816706f9103e11c82d9081d15ce7f092288937091c00885610935130e2ef86832445126e2508199048e0044396848b09860804059810b0936132e48580028987130426184ca8aa7281c63e44eb84721f0c011826080cb01c40b2806487db2f0c84743b5869e3af2176c07510ed0b567db9004859b4c6408d42bf85a611e408942a18a8e154c08d4211a492052455241c1856a08f439d821083331b3c366872c82d30b6492c40e5836a0b7c40740e3898a130434a401199f612a407180e5002205a43948ff682d3409c11c8107010210a416c8479045e4be42754011820e33ec25480e301ca020421482d902d206240cc82bf038224fc008898c838311dc11787d30fe21b1c17682c512a206bc16a8b9304660a820ccc18908ee08bc3f88ee908520b642c48b6d09f624744a8418993160b144ea416983120392090c6cf093e0ed2072c3f7020e039469e84a1219e11e4117812108a61fc2072c10709420b340728169107a06620b4c0e5059a041c1fb84a102d206663968ff682d308e424382d90d9a4914329864f249615f42ca8c5704c205a46088fc5001a07040008aa882d30bcc16c8169033205ac08d91991eb6383c70980c081cb0b34083842907ee1284078868f0b1216342b9872d07da11dc5b6898d01ca19846f0457387ee03c4083883d0ae516364c482c513a516264c382c5139d15ce214857308f22db22b9c98d12a208742b942cd8b120b322bfc7f1020e0fdc2bf4589820e16061fb8477045e1fc42bfc4a108a515ce0728dac859b47bc17b810708520b641fb84a1139a27441f682390ae6027c51590e70afe0b3487488a511023f8402f8e09097204e47b08221126d0b36342867f059915fe18d844a8ae747bc4e6848705b2253c0d7821d08f227cc16987f10ece1e349cc8113011a034c704812d1a850fb61fb80f1131603946d6821d0442253c49b809f02723c0c6228dbf07da4872090c9d50b3a2742071c04119f6038c09090cf27120c2c0838573057f0afc441457388f226fc2b98106824312a467d804101c611e41858107137e0b64591938913820bc42b987290c9a0c4c1568b93249220fc86881208ae712840d381d188a63e1a071c4a919f6010408389bb0ae626fc0e88947013e0b644dd83bd01c6247441f90b3031227022bdd1b71c41) (ReplayFast.packedGroup 6 0x147410980bd0a1e15ca279c2d904720944131861b09e6097c17c8d3b10b219a41be92828ae708e4344851d23ba06a42b9425185b2382412f88a521d205bc0b891991552081406ec23922620b64334823922620be41288fc501ba2f02336d0ab08a519ae11c913105b20be41288c1102e219a49a38e368cd308e417c825f1c12098c27991990c8234ea333cd1719f203f464046638cc20ca205cce45017235ea330c0371dd5197624090228cb7329c07d8c9a8caf37ec6ce80fd1959194673e8dbb01fa3322327c64f0a061414711464f9d02142c71546498b0a21fc36c4647858e2fac18346438b062b32133c2df04ce07aa075c2df01d60514133c26703cd18fe2ca85648c6f376c67780f91b3118c66de8ba71995025604a87d8873f15dc1cf462d8c560d34674462b83ae0ed41ab834b19bd0ed61ad8359076918a626a828c83af075c981835d06a63ada310c34f2175183e7f08fee8c1b033c07743bb85be05141dd43ad875a26b2301c82916920dd2284c4f10dd104c6098811a858b11fc17591250a121edc3138ee9058a1b12300c0d30ea1076623f86c70f6a07643db45ff8cba17f61758aba8bc30e243c445df9cea43dc73845dd8442087422e45db9bd21eda2ecc145188d175e01f84888ba31c8435a449188f204bc24845cf978218622e5c42d10a5171e26092208b8b370c6c580f919a117066508dbf01fe35b225dc5ef09760f1a2deca6d128a16144da42b9903226c212fc2b90046097a0b2c03f02ca108c2be847f00622b0426345ad898e15be2119269095115463608d3f0aa215ba2d3c09f077916962ac81a88b4700fc39a45a189ce13b430b459f8b061d422ced0430181166e61585e90be617ec76f45998846129c55984d08b2b157c7c491e281eb0a948e5400b801603d201fc00b007d163e0058a5e8b1b002c91a458980164b6a0f9c00b03e5161e00590b68b03002c52a457f8016473a2bdc00b15a11586005895e8aa7002c54743c180160f022a5c00b1619150e0058af68a7b002c57a43c780160f1a21ac00b0869148e0058ad489f7002c4dc44d38016268a268c00b135d13360058984898f002c4b944ab80162652254c00b1389129e00589c2894b002c56f44a1801628da24fc00b1561126e0058aa28923002c55e448f80162afa245c00b148112260058a62890f002c4a444798016298223bc00b13f5117600589e088af002c49844538016288a223c00b142d10c60058a20878b002c1e2442f80162a32214c00b1611108e00589c68843002c4e4440f80162c42203c00b161d010602088470e9246121f6d2690e56274a1f3c2eb17c10efe2be859f0002007a1a2c1b5256e3c4a193c00d07060c9a196c4e320d10c2e242871d096d0b7636886d302350b16013926723450afe6d28dad030a3282008c48500210ace274877a84ef0a8c7ff4245964e072c0e68cfe840f23347a341278746101a092c2430031048e00589b9139246bc4af4115813e2f42083c107178a3a82083c6270ff22f1475141018b0e2642068c00b020102063028c7680ff125c239404185d64422008c71d08b9002e0408011020e002c1228123001601fc4b8400b820e048c0088125001612444ba804112f203441a283bf063625b2068c57d0b0a059449e40418016049402081230022041c068893d05a60b7423c84a112e20b144f989690fe24a743b382bf022a034c046864f0166049a005c1230015049e24586cd06f63554832831b034e16542258127207d0496091800b0922081c16b897512d60acc09288b8840f048c0058491020e00444ba896b12f20bac16480d1117224f42dd80b304523dcc13b842912e1002e005897a8247041c0918429085e0c6c0ccc0c51341059604f8f228263049c69f4123820e11e459e87670fe21294062800b2711007e0da82f912020cbc0da82f912023c6c0b8801f083607a2043c44702c900460058107002212a44b3849108f22cf43b387f10841004600881070332021c23b812307ce01fc2148b6d12e9048e04384770332124408380c5024601fc10387f1094a0c6c1964123a4ca04c43b288eb1375021e0cc84910022041c091897908f2021c4b58885059225dc3b68d4712e9021e1858c6512ea021c4bb412389423c1c08380c5081e0fb46328122881f04c44df412383321244098812287db04c44c943e7818a25c2196c42f134106660838011001625ec06281311381048624f8121065a0c940cc902a865b0484192832c801733ec0058561020d078e0da82db1e4628ac618400b8016173c083400b8022078c005821712f225c486789f312ea1fc477484fb07a624f2005c00b12f216042a5897083c70fb410b83e7167a1dbc41c81310016433c4dd87e503c6251a1f6c3e70016433c59e876f1072228c2be926913961f941f6854b252239a21f6cc03077e0c6c4d343e782620f9c10b89be87cf002c2a589bf24d226f21edc51305210c5e1d2847284eb02f400242458166148a112c2a5272507be263903c839f484422d885d02a6001c79d41258be61d1a068c09f0b5a0b8c789407f826210a4247827508ee12943f88ee9039e020408380d1044a1c440f7807f12d624f417b81251146134412242258852123c1ed827481a304c4214848f04ea11dc25287f10ece073c040810707ee12840688969162a0234112845284eb)))) (q (q (q (ReplayFast.packedGroup 6 0x88c18487b7076e26a2020c041135506660cc89a5008226ac78387171ca1066605481fd0452269c0cc8a7f15d20ba410d821f059629340e38a0e833302a40cc8958849b02a44ac419983320ba44d48f070e2e105c2be8c408333269c0548041150a2bbc174821b043e0b2c5288a1504d206645564229808226ac78382290e4e1c12114c0411e0e200c57541fd934a02a40fe821b12b107f678390f11285071e0fe819988be04e454e897e815301044d581991e0e126444d82fd134a08a412689a90e1a1214136870312da196459c899f0152269c5b28425104e071c31384e512fd0936783887d05ce09344bf41fd95d209a45534199808226ac8938942822b1c743324041822a0664164804105d63c1c4a1899f04ba256411185bf09460c2412887b50f6e1eec0fe883b0ece1d144d382950666450c069892b12fe036458f896c84bb06640208943036a04544cf82c905d63c1c05988f7135207f417188b5134e25fc32f91a710a21ed4046883b1652079c37788bd246d04560cc8041011e3c1c241849706f6250c08a8b2f013e16ac4d48a2b076e1edc53d8959016623ba0ccc19900822ce44cf419980820bac71e87b5107609744d3910903310976783844500820bac43e8f07092e0c2c4d44041934a010412e89a71e0e1c848788943058e093c40e89a0808326a4020827985960bac18387b703663c1a020cf07134a010439389a9088a0b12020c9a7135201044d041fd8602121438e8645088a07f44c78645088a1c745b289ab053e0b0c404844d0bfa196435f41fd81a607f2139c4592095097636a82410e36121451442538af23092128c9a9060a267a127c4930bfd093644b8943049a1edc53d8a1d12b21de4495424d9dd23d7c1db899e849317ec770424585d6191a11acfab0651083e1d0865c83c7394474785fb1d49075e8838276835b197c17786c9046a20ec3d290510f561bbc1398561035a45920eac6f726321cea0c7c2d91c1105be38a81f2829f1c845a1412f85ae23f2055c2fd0e76093a04cc1d70c560ed43168cdc810f06ac89181a0800b045c002402b85ba34ea014c2db21cd00160a78005036a011445d82db00560bd4059820f106209fa002c0ab08ae00a401580ab010e009c33d8bc3031e02f40688004810f021c014803f02dd021e0558241007e00ac32c80290cea021c845812f0132129c0ea8e50825f021c845802b0cea02ac120803f0052174c126824908ae121c263812f1c0618bc25441d5844e128423c8f0b0c5e14ac86b408780561be437b87190d0e19d436780ab048200a417a8311010e07540da8f1b22520df413f41d5975a00fc04c818f04ea0cf42c784910a5606f672385f31d3d021e01f91d109d2138c93e80871c923a9c6ff858f0be63a22043c1bb24d2021c25041bb88f2161421440ab8376075405541bb85ea078c18940ab82c600fc0158029015606ec39686ad175a068a0ddc2f50056094415a8b91037606f4188803f02c602ac014929b048a45dc05e81a903422ffc2a686811fc2054a122c515048a068c46b8153178240b2128c163007e2d548a080bd0352091635686090e59078e15386e2815700ac17a82db036a2d1478d80bb015614547918c3303c60efc8344241807e108a0f4ce6d0bd639ba0c6c485007d05be39681f2805700a408b84c702de045c01f802b005243b425380d912360634932876f10721f94243418d88a612241138fdd214105c62079269080d05be08b814f807e053c394856f022e00a4263414f85f20d04189408b848a342a015c02b0052175404540b5973a090c077408b822e07ca043c48f0b0a25d2015c0b5008a0c44015407f89060dec03f404585f24432015c117007e00a40228009010e022c0b8814f02c6052c0b7802b0baa1602015ce491d3a06340c88dff005633420b7c14b02e2037430490bf196e16046ff8ea9025e092c3a88488829f0be405a84fe8297114c22e873d088d02d61028ffa8133114c22e847725be10c2045c0450012021c08b803f0536181c7e0408785f206d445d818112023c4c0f38c3323f20dba022c2f90052011415a8241047e037c00c80b70132083c4568b55029e021c0c08c6e810f045c01f814b01ba05c405a80bf00f605bc0458385010d02d60b885c5016a18242c0416f817e05ba0b8c6070b69021e2449269010e11e20b7c0d9048a1bf20a7c117007e2fec848827903d20f6405a40dd891e128439e849e816b063c2e2845308ba162c223404584a6045c01f82f900520a341478163041a08142dc82c11202008c41884c716ae189c5fd8045017e063c06c866c808b189c13c8b510912495c250402985f20b6411c8ff7022e00fc12880d300522294238816f008a08140a7862704ba42fc336818f017e000c80489010caa3e92022c029114a05c406e90e880530114144866b008a058c0b7825101a6045c01f8ff705b200c417c86f7040a053c313825d0c361aa485f866d04f21cb40c7832f017e00a418e80b516a242ac244414f82de08e413088b709d501161288117007e3fdc11c82d900620be48ee80c709e6147437b8573008a2f3c7f08be304c2083c2bc814f0e5a13d4181414f8dee1ca4304868b035213140a745738dee00fc11c867b0d021cb419784f51bd5147611c825101ba13ce28a868922623f12128c2d900620be412884f30a2a) (ReplayFast.packedGroup 6 0x304041805103b6047c0f0818111aa08fc04d828f2662046424b83811f9901460288083004600e452b802909ea147c0ca80c100263cbc5d68085155206fc050408580262eb427a803900a2020c014802314ae081c52b851f032a0304797806301960f2c0798019010a07a429c811881e703a49a340cb94ae147c0ca83630702032c0f48fcc8197018c060809b202203ba028c0230072295c103802909ea147c0ca80c106c6018c448890b073a04ec02883a70735020e011803914ae081c01484f50a3e065406080131e5e0d8c08d8083175a4c64698817b050a070c04d4083879a008c0ed811f03c21a3446a83f30135014606580cf0135004e01480230072295c103836300a213d428f819500c6058c0de81d1010608141058012810713d401c802314ae081c01481bd03a2014428f819501820e640f2833714ae147c0ca80c102c60d8c03180f301424d1c04181a721c207a624b811883a3295c28f8195073a0302009c0c1038600e4009809a838700e427a802303a106f601184f50072295c014851f032a03040e1802309ea00e44488a57040e01440be802902c606f4105820506c6147c0ca809b03a309640a981e106c1070e01184f50072224452b820700a205f40148163037a0e9c0e181d10736104418c41d1804600e452b84f50052147c0ca80c08387008c27a80391122295c103805102fa00a40b181bd0416081428f819500c6004e01180c11e7203b4160801303c202820dec1f106c60d2452b851f032a018c3088127094e120424b84b70182045c0d38013027602840de8f3725c6070c894801d01e208b439783f70f321e6c34b87e30fba3e6c21a83c71d8d04ee093813a837b004c3088127018207c405081c322520074318872f0d2e03f47cd84bb1c9503f66e08e9101fa333a0d3c01901da02147e6809a824f166c2f481a703d104962088415072900a6011803914ae00a409380230072295c103836309ea147c0ca809b004600e452b8029024a295c031801917c602241e5900a805302cc01184f50072295c28f8195040e0d8c1f8848107de116404d8f2f0072295c28f84f5142206f40bd81190c4a315c08d802902a506f610482831e5d069e2f485ef0bea39ca09dc61117ae129a093c3df208504960679042822b049c1a341119bf2332c0c58e42821f013c19a407580ea01c400c40b7816e084a083c01301bd03265438a9313d629f2061c1811ab1026e2e088b101f603f464a4065a67e019407d80ff1949021e6698dc501f23632032cd931ade03f464c40439b62373c2f98dd6803b0074190801d008604ec171809b007e0d7c03a81eb0b5243c40434043803a00dc01f82e3003a026c021803903d6125c0c6802d00ca12dc36e83210cc201047f0843317a9019625a83e90dc9010e00e803f013643c403280c301820c840208565021e0eac5f4804323ce2892061c02d0039019601f84970229010e02181bd1d0d010e02180651c85010e2fd85f11d15009683c850d0761007601f8497165e43c40c682e30d9a0a7c153857d0b520004221816116ca1b7400e808d0176010c0698fcd06ee00944d8847d167e0442012c2a70d9a00fc59785a9031a43c4171829f08862d940b086dd003a02ec02181e5020e0d7c01280c70302017c030809903421652021c3f526ce069c0e8402585c600fc597829f054e16a424b801d0176041c221835f0afa000487886cd1f9a00942ca8099074218c4021920e80cb17bc72540438be617ec74f402585c600fc597829f054e186400e81e50176041c0b086dd08862d941af8597035606dc1b282a10762077c46980650d1e049200ec107054e0b8c01f8b2f053e16a40b086dd08862d9424b835f0afa00042cb8349022e06dc878818d03861b3459480c1038a0e4406183cf08e60fd482183a501b6241c06480990c3200940ee900309720b9417f817d0c9e3274328826b1f4e0cc43e387970fb6010c13d8f97003a199a021c9b112ea0f1c23e8a3104623862012c0990a4203041a481c3004a0a847d98659008626c44ba847d17e61da43a189cb0d4a10b44dd404382fa010a13dccb3197a17cc65c40438ca2195c13d8cc10086008480b427b8cae18c42f98cd31f3e3aba012c0990692157c30184f7193a194432b86310cce0cc408e80250f8a1f1c39c87db01220f02083c2a705c600fc597829f02c21b74221835f036e0634039807900ee0d9c05e8373017e0f3c1d883f501b6031c064927103ce0abc0da827b171638a40838934854f0b8c01f8b2f053e1ba432982a700f202fc80181ea854f00fc24b82e3165e0a7c37482c30886194c04c82a701621fdc05d82bd03d6151c80142c38c7a13c419c811b057a0cec5a042a781320ec42e1850d05790a7e7c5850906510a6e45e826484ff03c42c48db284db217483442698bce07cc17b8f0884bb3fdc0f94251a4d2154a126ccc91b7603e46c14229969a08a468081cb1a3d08a60e481cd1c1907f65f980d91989043e9098621021e39ea036c06d008102661ba80990081071e1ca8f8a8333176c7a7410f86b60d3c73f40a985de043a020c0410152263a090c139206d02a608b84d2808306644cf8041024202a20ccc199038e2ce44a141c781520b8c1c38f07008221e41578b948153066405489a9038e3d7c41c874914f625620e3c99f03323c1c164824d05d2)) (q (ReplayFast.packedGroup 6 0x32dc0ee4217810a1ca430b85490615081607a837f271e07760e780f508ae121c26383350ac1073e07a831d0771041633792ac81ef14cc40387db078903d67838119010a041407b824101ea155c59182d9162e1ca4784885d0c2a236c15685bb11ce1af4131867701a647943b3883f0842133437a84fa82e3239c042410581ee090407a857d010a155c08c872905ae11fc08286bd0213189c36d8837061a49942634105810a073c042824108fe155c394908b1f7e04b41b040f781ea15f401f80f7020a0d7c04280f50aae23e4394845b0c2a16848ce41058576021207bc0f705b2046207bc08501ea15f401f845513361d440698c6681eb021490291f481cf086470b40858212108407b8119048212a4266865f010a131c07a80c5079605c4268842505661cf419b86191fb6121c07380e102f615846f482050f4e041207ac58901e203d20b8c4a901ee133412088230c4e0314268873d090e076c22b83b9235215840ab8de902e2389a0edcb210afa0cf20b8c43910420b42082c38f08ad03de01f8423023203dc16c8239000a04145c9883f02e212a4243856123861cf427d80c509a105c6084842081ef042401f8119000a09442bf8105098e05c4211803f06fa49a407b847882e3131c01f810902e2131c084803f02320014128857f084612a493680c509f504160828109a19e0462082c119073a00fc082845f084504161ce82df007e041488d80d303b6108c6f4875f0952115c2c382b30211076e1ce83bb000a09046f4883f084212a42b091c3036e173c27d4105873a00fc313821708461954320862705e608e416f8eef215620dc069830d031e076c58a808d1456439c0df82c103ba14fc1ae810504a5085e1208de9104212a410b8456873b00fc2d643998b424c7a1cac58908090e4677d80071ae901de0638076820b195408241cf8e52155c30a86170baa17340e74385a20a49dc30b40f58d1e372201acc4901be00d401780f486fb150c934853c86f7354c07f8d2e86ef06840d4803522d10b0e16182b886eb158c3a583da86df0d5c1ed855c86af139c2b3425986ae0dbc628825916590dbe155822d16690d5e1ab8b30862b139c18a4363843211da181c1b906063fea1b0c4cd1caa131a173c04f05cd0d7e24d8acd0949020e4148b8c80a3020c028420f841e3fc21aec611024e129a037c021031601ba0ddc1bb0a950a8e151925886b7102481043598462365c07c8dd286af31341188c6086ab047404880d50e6d080683d820085d30ba473b873d12750d4e675827b1d7d0d4638e909a82032504080899685073b2476782831d710d3e1b183eb046a0d1a1a6cd291dba0e2c763434b99c612c467543059fee04620a3c2df028d0b461598304842f085c15986a6810b197c31782d101090d2610e86488683133401f84230b1203842f383cb018a13442cc85830e7a20e43a88ae1090e1d2406980d9011a06dc61384c701d612ac9a38019015223a421d84a901c2108432f83410c32082a1a0c0e10bce00fc06286190b320acc227433d8d3a0ef219dd1a508150ce608592b8849317e4124416f8e2a0bdc784816e866b086485041af835e087440942a3854640ba199c5030be60af2198c5a126dd08f611e863b05a90cbe8eb876284a310bc1288246865b007429842bd857a0ae2087c50b021d0af67cc82bc863b001408c4319874a1872161cf9905850be62ed830681c71af4071900483ff07fc17c81fb03ee36a217ccd3303f234da0ffcda31b6a07fc69a40c981922a4200ac23905be28ac0da80e521120be400a81e6806f00dc04d4175999e332c11683eb199904866c3845682070b6c3948b1711f23c2415682af21c6045c0818875063205d413b8f79017e048218cd0ef0b262e542aa86c50d86041430a430ba01a060a090c4cd0ac2115c03691be8207109439482db1e12045c12082ad11f23154326843b0242098c2c480d323ca1da43b0810300da115a0a7c43d029d0c260b18204860b085c35243018b1236b217fc063238d0bf660c848685cf3e5415c415d82ba1dfc3e482b885cb139c82742c7858e100a082c61b02090b1e28a812880830b1c020893485c700b411a425b890214ea114c25b045e097c11442cf85be07b2163c217041624ca020c0411395075e15782a303ad0b161e5903f176d01be1a4806e85870d241e042bd86920f1a15cc349066101062968040856710cc020406b80d60102155c35900810a9e2158040853f0d54020428586a60102141c351008109ee1a7804084d30d34020425f8696010212cc35d008108c61ad8040845b0d5c02042178a5e0102105c52900810826167925e840f0bec314416fa19e05ba102c0790b4902be15b80ae832b0b740ca41e98c0a0cb20f2c5130565076e155825e83a706349b241d1806e0ca41ef8a78838711fc1f141bf85ba3bf20dec2dd0c3d06c627381b0835b003c22841a79fc216e209dc13b10920ac40e9843f0ce61b3c231865c8277085c08c411f9ff63d4414682a518ed02a601f84230152115c1de85a7011a225426840a9815214ac34b817d0bce449c2b082210196462426640cb827a391a054c4a90e2a09a2042c0a9089a1b5c0d6882c810718d41fd83f91b6d018e28789d680a336bc31a83fd1cad00a62de82b8802700e427a802300c6147c52b8207032a0d8c01480131e5e) (ReplayFast.packedGroup 6 0x139c2af402389ce1572005c11900a2008c05e8b4505b6010c00580bf0102129c05181eb03ce0abc18987150d721acc0ef80e30ac20d040ff40a380a2008c16d80430016019c04084a702a2028c15a82af1e121acc120826301a60d0486940a380460db402880bd168a0b6c05f81ed014a0c4c17b80a2814b014401180bf05b607b41b680bd168a002c38a80a383be0ec2021c00b004602fc028811905b6341417986ad1ff63d440a881e68017014401180bf1a3202f400580810c7d002e0058023033e139c02880670102129c02180bf04820d041de80a480870c0c08c82db2475002e011807909ce02042ae850d020a139c040802300f2157428684c906ae040c225800b008602e405b820680870204253858901e2010a028c0230102129c01f80ab0146039c27380790aba0d5c264850d0a22171c028810502061624078844b001637542f68dd6820b020401f872d023202f415184f90ac1014604084a7007e0144081872d1cea39e42f58e62820702043a092230b450146078844b00a1028e01180ab1772028c05c81190102129c01f8005182209442ee80d11bd902e604084e700f20dba051c0230156020401f80a30e5a168c17d80e709ce01e48278357244602e2073c0810156008c1b985648147028c08c40ab823202ac0118bb901ea039c313903681cf090407a90ab01a609ba028c86f00a215ea05cc28d016f08fc82c40ab8d5a02ac2a2802309ce02dc7fd811905e60a34082823f023601d405e80bf1a2502de01186b90d5a2ee435980e3016e133404084a7007e0d0405c8423090e16140e48ae0817341bc6cd40b78102129c01f886f0a46122c2c28601017102ae08c8027015602dc35c86b317ee2fd4011806702063fec1488aa901c2039a081c0230102129c07183411b59038e02980f11e6e0b1205bce51015702042538457044e121a01acdcb0d7236fa015c0f10601008e08c80350046020401f802b090e0b6c78d8b4502ca02ec1a2402b807e108c04084a70b0a2b840468b288047008c01580a30d5a090407188a5098e00d414680d90ea215f4055811f196d02ae0d0812d0466036423f82088147020412e402b804600d4015813b0e2a0e542c480f11e1236ac654818508ae1c541e98377084d00ae01180350102129c12080a30d721ab405580e3025a00aa055c241016e02ac09680e38342021422b40b78ac202041208de9107e447422b84a704424b8c06987510afa160c09184d10552027c83240ab88fe0d82051c081014500d617a82f3061e361c12080350ac2020425380ab05f900d66c38035015704b40d08456806b11fc6c38457223a0d82011c08100460bd41878241024206840968035223a07ca01ac081094e00ae17e856080470204273802b01564bfc0118d25114a0c1482b84d50df2403c7714023805602ac97f84e7016e0b6c01188670c461234140857d0002439a011c0b705b60c4c01580810206115c0d080ab25fe008c273828b05220dbc5fe82b5006a042205bc02b0206115c0d080ab25fe139c040916906ee02dc18980e305160a441b78bfd021304ac82b86f901360da477140e39af23f8205bc311046e3dec7f040ab810200fc396825c8057020401f802b0e5a028e18982d903e500ae04084a706820e7408184570342008c2738081007e04e416c813f062600ac0518581078603c46d6934701c6075405b40a3807e020405180f1093a0c541e185b51c921bac07140a3807e36b49a38dc301c6229c05b402b85b2040c22b81a1027204b42738081094e121c60c85850ac200043a880d30382028c05583e50055040e040803f02fa361c042830f0e5a13a48e882ff093a040c2c480f1057d040e040813d05223f8493b40f5810207ca071c081094e00fc2eb821d0aa502ae00285470986112c2c4800b01e23752051c081007e171c58d80aa810b05fc57640818232433c042872901ea020430a80e3010a1ca40409053021201b405180e78482029693784c68147021439480810c2a073c07a80a501c2028c86c81090c26414c266856102ae039c081938f185221cc1e8843b0c722efc8654103898e073c2b08109010a1ca404086150a9203d40a68335090d039e0e78561010a040c0738486821303d422b40e382060b6478482ad0c9a0b52052c0f508ae038c0528081010a1ca430a8549010a1ca407a84cd11f23fdc0a68487066a131a071c1cf0ac102960e78561010a1ca40408615039e03d413590d901e2163458e84568103021408480a50e5203d4040810305b23c2415680e30a92181411e818281c703d4042817101c502060428729039e03d4052911308ae077416d8313055e0204129861683bb03d40528457039e444c10c838c814b02140848729039e03d417988f908aa3fdc0ee81ef014a3f840d38385090e085c2aa86b10c1e081210bc0f5071a115a102d2e301ea081406c80d11ae508160e780f506c6091a0f7c2f308aa077433c87291fee23e479f8fe523920a240068007035a030404d81ef014107761528225075e0a32084c0850e52085c3028109118e08140b886bc8213085c2b880850e5200fc08481031e1216dc52584ef0c95042610b80f50212451c0ee42539c5249c48f34109810a085c43986050e524b2c12082d708fe085c2be8108842f021439480f50c2e085c10c82db18ee0abc189421981ea))) (q (q (ReplayFast.packedGroup 6 0x4ec09084ce83bf2ca40ef40e381c626f2105c105020603420c3cbc703ee061c3be87970a69082628680228287320c657814319d1081e7f08a5915b2086c00b42059fc2026a0ffc5a106510096012802283e7019c6ab82310c6d03260ab8bb10152021c1a38ff11df6048c28d80af024e084c37f84f90191045602e87f7208500164678004806f017408a400b806e002c271860b0172418c2d9801d0b5d00de5ee803703e6032c021808f04b240941ee859c806f13b4021818317ba3e2c7f0803683eb2f8c03241f38a22182c85284e31f16060c0038efa80172f740054133808607cc04c8f471aea06c40fa801b006608bc0f58945069601ac03681ff1a4637e46c98ec902660d543b841ff86a609ec1c58d1c83e7010c05f81f303fe3d1c0168f8b045e07ac4a2834d04d234741c58ebe83ff02f417283b083e702fc0218d23176e07ca0fac60b015e008a0f9ceb51cb63b1c7a3802d09fa37e41948f8b215e13c41418f450bee201434984da83df02f40b241ed8a1a05ba0f3c5fb0bf23b720eec0b7021a3c420d4cb3912a105c601a81710a360652009c1a9002606aa002c34f0009076e107800483ab0d4400241cf8c6600120e5c2c7000907261718004829f053c00241c184b600120ddc32f000906ce2e88004835f100c002419f8ec600120cec2730009066e3308004831f08d400241838cc600120bfcfa1000905e632e800480ff01fc0024011802200120bbc1b3000905ce555800482e315b4002416f922600120b2cd7700090586471800482bf0e4c0024157903a00120a6c1610009052e48a8004828f095c002413f8a6e001209ed039000904ee5b2800482573bac002412397ae0012090cb6b0009047e5e9800482331254002411788860012084c43d0009041624b80048207120400240f58e2e0012073c4990009038e393800481bb1c4c00240d1896e0012065c4b3000902e62578004816f120c00240af865a1492055c5df0492353c76940a9895a0012052c0050a32120c8ce839f0235028e0478148810f045c0024081800a125c02b8b19008d01d64c88583132d010e25a8004807f10dc0024035a0fe0012018c445000900ae22480048017001425a8098800b00fc211800b018a0012005c0350102129c263864309a1001600580350102129c01f8423084213ec2638f33099a3c1c2558005024608ec41f400b8056002c018815f023100c601a839c801700d41ce800b0102129c09d858901e204640188715014500d608c8043014a00d4015800b010200fc03a8ff704720bcc84f8c110e5a1abc3548bef236a20a404c4075814a00d41208075010e228c78b80ae810f00d4120802b00ea0cf40b980a880eb021c04084a70b061342021c0a5006a00ac03a82411bd220fc05780ab010e010c01582df010200fc11c8bc1028e493c2ec40af8102048c25340ab806a45240544075808600ac16f800b027230ec8d2807481530204253856108ae37bc26640a58102129c054802a8147376c2fd8dbc810f046401a802b0102129c01f8423015237a441f80c50245010e0db802a806b0a5c01540318e2a04ec1ca402b8102129c015803f090e1614211402b806200d401580b3010200fc08c82f50aea0c8c2d84035806200ac0058081094e049c01a803f017e07d201ac03f006900c6015803f006200d6594808d15c2108a018c081005600c401f8035094e16d424382d9017e0f54021814b044e3922021c00b05da01e403890ff1c3500d601f80dd01b21d4421140319e0e12aa015c5610056121c0058081094e00fc10e8031006a47ac2a54035806205f404084a7090e087408c802b001630640d7809309521344068852b0196031413f4031805612a404084a7090e0874018831b0102129c015800b04160acc73280c5089500c604084a7090e0874005803f0b0216d40a58e6d041601e40188ba50a8500c604084a7090e002c4008c18805704642b0816f090e0b4c04084a7007e108c210858508fe30641a48751025a133406980d9031e131a005c031001600ac0cd8081094e00fc21184c724ca03643b78751107215f42c285991f76121a018c119005600c412083bd03b602344604031806a00c40698081094e09043a88585090d00c6005802b033600c416c833b033a144c040826f04ca026c21c90a4806b002c015819b00620b6419d819d0b1200d45098dad001600ac0ce8081094e00fc2f985f90b8a229c0434035807e034c021800b0056066c01882d90676034c2c4819d04c240dc051855b0d722ec43288ca1050a00d2051c0310b12002c0578dc7014602946df869b1b910296040803f0a9606ec3a840a38102002c28987e68063002c015819b007e00c411c811905b2063c13080d30087189c8558422806304641ce803f084600ac26380d901ea1ab435986b90016066c04084a70ea20c442c285830aa2121c2688d49112500ae005851301020464021802b000a05dc84b8031035a07cc28990971fca0142018cff70d5a43a2015c0430232002c28991b321b23e74794817905ea001c02f8031210a02940518f090d721ab420f85890056195c6e181cb090d0296040803f09c615d42d840a38016144c0bc805f2366010c08c8081035a07cc028c6b9013500c6005851302f2001c7ce90d9023200fc16d80311f7a31bc93e809f03d1010e00585130102) (ReplayFast.packedGroup 6 0xbe7118e41030a332200bc9b70352273a007c0df0022007481a87cd001e038c28680110046005c084813b003a1b340d0802f01820e9402d87f702f100be08480bb005e026c0768163187103b69c68fe3202203b2071c01d206a491200bc01d206a491428680110046007408b801702a213a40f28cb702a60ddc10240df8a1a00441b98022802f14340088023022e005c1b9801d01363f8406f80c70181037e0c686cd074a02ec02c8be300060f3c032c10508e5005e008801d206a143401181170276069c0d6802f09ce0dcc7c480c10342083400b402f805e041c0504017831a1b3428681050bca480c40f8577044a490c1f08473056e0ac41474011802e004481a81d4802f004401880170aaa00a400890350062005c1b9806481bb0f2c79040658062005c2ad806481ab24dc496873d124101965e18fe700ca1d4449b407593362b84015c0751335004601880170a1a00440f480dd01c60c842a7855b00561ab435981af01be4c6406d811b0aee06e406a8181016302c40bf40df835e040c06f810b0486046c05c9180805700c400b81030055038e0188365002d037601880170a1a00440f4854f0ab60f3c1e6811b0372035405d89f7030103560f582cf2005031e050938d1e99031607a80e702c102be2338465050e0a0416040ad87120762051c9e718364a1c304819c813f3b1476d827b19e5027632980d30255024e1e6861b035d01ee057855e8083046408480d0801701ec005804104f633ba03dced31d760a7c673404184d2002a00dc041003501be4f289df13c627ac4ec404d864a042c090404b80ae01ea00dc043022e3d1c1f583e900621094994801b0aca078c4d8897508fa036474681fd0462362200dc11707d6010c01f81ff000e3f840168a1300360e440374041822e012c04980310152010c0f1804107d60f5c1f481171b12307c60e80a3073603644ba8141042a0b3a025c3230062045c2b1901303d9006e1f583e9006200fc08b8f4700860cc42d081ff00363f84016824d04d209ec6678ca1192a33546568c8106ea0134270824b00960eb2049c0430152024630b86150afa0004170407ba0f201be7f8861480db015c5ed8ff08043008426f877300dd01ae021861680cb334403280431d59019607f8e9280ab00cc4448d748097047406a809301221cfc3bb8136800b015c0168004806b0f5c03f400b9d8208c467040098016002405e8035024611ac0b240358096002c004802d065213041498105020603440a580350265012e0058009005a0ca42608293020a040c068804b02660acc15389bc8097002401680bd00160ca426082931efa07040698f47017e2f740f58229039e252c02581690ea22972025cf47001202fc5ee81eb002e0a9c0148e6703ce3b2200bc00b00122edc83c81ee8017002400580c5176d003e00e92451759002e004800b018a0722005c00b0232002401683cb1a0e01ec047800f1e8e068a007c1191a0e2c64016832303ba05c45e08f3680170f2c004802d00aa01ec0058163002e3cdc0b38b19117a055408c9379083a065432c84ed010e02fc1ea81eb011e00640ed80db0116003a00bc00900aa002c58c81c9016e02fc0478200801f049c308815880170024016805500f62c6445e8119079602fc6c08b8d02d6065404784ed03b607ac09386110116252a004c009018200cc007800b020a023c42a818f06860ca41938019018e35d431880fd046205d2007c09902ca35d2005c009018200cc005832909824ddc04d80090182002c019832909820d1c9c6800f1aea09645d88f47034a04140479025010e3f3406f83a118b2049c3088017054e0ea404e89f0802f069450c8ad919562a1a005cbb100120304081810501a2023c091809f0646002c28b816d002e28b43598eb10d5a06845d6809b0c624c640e8811b0ad2012c1558b24809700046008c6918d62e1c5f38baf09ba07dc0254017801203041cb8387020a023c81282591f9a019400b806b03ce0d641e28c89197633a43eb87bf178d01ae11682ab0cb50176043899b133249a44b54035854e0acc071400b82160f3c1cd400980120e8c05980ad020a02ec02e8003075600d4043810301a2023c2398fcd02f20f3c4fa83250032002c70282a7024e18441038a86801300d405d809909ce02c406e8003065200240cd8103028e35fc287812880a30bac20b40098132139c19481b100123f840fa82ab04be325c07d8ca2806b0144036809909ce01ac59880bb01ba0ca40c180090206051c01a8d7f240e1a24094405180da02642738125065206c47f08103027a0144099412580da02ec06ec09909ce05bc839811f05ca181406e406d80d6330c5998b3119c602ec1d5805d19da17cc0368bb113ea32ec05681f902863d1c7a58121879e01fa036c06b16662cc4107406b82420174035823100da04944fa80ef18c6040c1e78114824b02ec02e800307460494273890502f104961d180bb00ba000c631817880db01ac05d812100ba000c0368103079623d2036c05d13ea0d1c1ac84c1020a0742035c06d00d602ec090805d00060eac6278e5b1a463b2c10b8e35097e04948548064824b3b2462780bb00ba000c10c8157024a002a10cc10300ba183408a4217989e2ec4107c3a302f104860908e7c83bf1824105412184f63a1206ec50d0ae2077c08d80e701ba)) (q (ReplayFast.packedGroup 6 0x3f340448906801300146de80670006002401880991d0a03fc6c2831b0022009c0a385910761002672180671cf6000c08b831b063e0264684807b23d23a2c7448e250ad617b440a400581c2019c07686308007002400d800d1e8e0024001801f034a010c0058bcb0009007e0048043000d003600f808f001a000c0048043000e002a00fc0a90011003600483d7001a02dc0188043022a03240308004801b000c00480430121000e00684e70012006c2a082dd007e0f5c05480030c16064c00f8d7480070024021800d0012184c00184e70152001c00d854105ba0f5c02680c107363f5400484bd00090036004803f001a35d4021801f9fc20012006c0090062403c0344007800e002405e8367033d001e1b88005011e007c00380531632003200fc005000e014c0478b1900d62eda003c0530062103402580bd019100160ab8007011e001474180090062007c05e8025008900160048081000900360ab8009005a0f5c0548045038e185a003c009000e14840058023001a3d1c0ab801b17620692006cb470a42003400540238a42015a006c08f00620d6c0234007801200d402a8cef000e144c288850f197e338404f83ff04e2006c0be805c800f01545a38cef001200c404780230bce00dc0368ce106b6055c00d8efb13ea2ec40be800d000e00ec6478cbf00e20e846788505198e382c3ae8b4f190901c627381030766020c239406d82ae007a01bc05519de00245a3808f006e01ae273807e806f002402a8cef168e023c01b4055801201ac1f58d56806f02dc018851100aa0d6c01b902a80d701ac13d8009011e00d41f584e700e201b4625807f806205bc03f820901070f342e4406d84f60fac03880f900620d6c04d83eb011e2e8c036805580620d6c04d80b70c0a015483240719aea001c0ab80f91df63642035c00900af0fac0f940359ba201ac5d98bb500e2015c6e6825f0069015e02b807117662ed43ab8ca9055600d601a8dd880db0524309405780e202dc1c38bb3176a376c1188269045a32a46e68dd907d20dac02b806d1bbe37840be8ddd09b21a6428085ef01ed01c608b811e80d7082c0a6806b195208c413d8ddb1b9a055c1c8406b829a00146e68269176e376a009c031001201e42ad8013013101a6104816e808b023c1f583e907ae006c0548043001602f40168071017e2c640e380ab008a01a47698d991ace39c469680d7071601f40e68095078901a605f8043017a01a46ca8d631cc6349c06c818712ea0a6c71d4069817e010c00d817d04d2356c72c8d2109ae061c13a88bd1c65011676b8ec304d23b8200fc009003e0114054806b0106223404b8269165a01a46fc4097911a2cd40348cb08107011400f80091002006a035c045003e002400d80a904f60a7c6298c51035601a60048f47029201aa02ec10f200d0116004801b008a02a41eb84e70a820b740c98f8b0c163f841f5801f084d01160048045000601a2022c0090036139c2a082dd01520cac8398889072e02c406f401f817a0024054832b1faa010c1cc40158366021c00f899b012e2644703801f010e00544c98009018a267404182ef12fa0bc44ab81b5008a22ec0af815700ba039477c80f305310056043801f1336025c4c8847b001203144ce808305de25f41788957015a028c4b583090e7a250416f831f0029028e31787c121aa172a04bc31b0011020e004831b010e007c04b8993014620dc1868087003e26444cd800902be055c1e5805d264a479458a831f01a606bc32080830186182c303841b1c5a48f2061c3cb035e1904004831f0b9238b48234083811a28ac0438991023200242be838b23e6464c84482771252255c04181bf25e63f6c344897c8147021c00f8991012e264c004899b015a3c2c77788a30fda25ac313857d1282055c09580db014602fc05d80c30301028e06d82df038a2f3204bc087003e266c3638009018a26740568493221220fc3b38ee908fe228c58a810303860c6c1e485e11321007e0568097003e0bac00482c9049e0c1c4df87b5079620ec051889905d6363c37740978596007c17580ad0012040c04b824f060e1edc23f831b04aa01440bb81c3135a02342be83cf048a251c19082cf038a3ec2061c33f23ae026204bc0ad003e49a489289eb0f6e05dc4b8401f801203144ea8009018a02b40af83ed12f60c6c4db873d12a20b7c00f87b71036205c4128967027224e40bb821f138210b472d401f801203140af83ed12f60c6c4db873d12a20c7c16f82cb234e0c1c4c68e6b08be005600a81b5012e011445d801e815b057c05681b313a102b60af8009018a021c4cc875513a60c6c4d980ad092626f4051817708de454441f91b0815b040c165830707ce02b402840a3817a053c084815f04f227441e580a305920bac18387b70ece02f408c80590fee040c071831b136a100414a897901a60b7c09583210c4e03ec4c580e91782030c04486ba81f7042417583070f721d0c32f86a10a424a1a071c94f17be0c6c4da408582fa49dc04240698086184a017c02f00d2038a07ac17d23ce42f404240ed80863a3a034cbd9066601a40278cb481c7334c0c8818b030a3a7c70081e51c55015e02b8fec81bf042c265409b8a22008a001c50d03be139c16e80a9022e18240818bb71aea0cc41eb800700060c5c060405b83be045c2738fe10651) (q (ReplayFast.packedGroup 6 0xb24127800d135a216c19b86190cb2001437780bd1b1d0036003800b0002002489287b70ece0bac164824f003a2ce42008295128e027449e400b8006045c003813b003a000400a8023002d00260018117000e005400e8001004626cc4e58b391299001e0018117010e005400480070e5e0532003c00b0006045c00a80010046001c014800d114620e43a48a1d00260352006c023001d001e0058003022e005400480010206008c00889b513aa003423e82eb12f2202442880d3011a06dc0e280eb000d00460058003022e00240008103004600444db84190e5625bc009892d143a08ac3db83e7025e070c0468145036e07141bc401180062acc2cf883901b21d2450e8c2714f6004400c89690e0e249200cc0130882249a008c0131245002e0018117002a00240008023136227344e7873d0e56252c4ba800b002624cc02883e70afa0234008908912c1004610f81988017000c08b8015139e000408180870e5e272c02089eb1375002600082c90006045c00a8103004605cc00489b1139a272c39e9269129625d48938e5d05f1002600080230012002c007c9b51672253a005c003022e005401180090052000423f88a315c220e40468749143a29ec06a8079018202cc01182e91be224ea004c003022e040c0b980010592008c00489b3136a49a44b791271cee0be2004c003022e005400082c9004611f400480d302261d9c3b787b71072449c5ae82028013000c08b8015020605cc00082c9004600244e8800d12f2449c1088965060e214411187bb011a1e14133812d027224dc295800a801b11f420092bf031208441158779126d00260018117002a00042c18ab315c21d4441c808d01b21d2450e8c2714f6002449289690ef2254a004c02304ce449c09c89228003000c08b80150206008c0438991132e00044cd802b00ea2acc3a8873d011a20cc06980d912821e0c4b58267025a04e4494800902e6449c4cc89570a560884005c19700ce4b8a004c003022e00540008087004600ac4cd875101b225ac03a808d01a6264439e894101d6040c09e81b7038a1cbc003c019079e2dd2000c0870006045c00a899700462644081801d027625040809325174a00043b289571076073c0598999000e264c42d8d1b07960cdc8a88d7f24720e0c00780770395001e043802313222e944ab80b3133a44249c887e9053a16ec0ad8213044e058c494400580120304019800f0006051c063801d013206ec043800b0ab60014397819e800b0264005817d00120304019800f028e031c00e80f10376139c002901920d2170c43392ff2632017c455938125c6001c00685f9208d0036971800312ea0dec82380d9007a00846b9400b8012000c04c81bb09ce1654004809900220ec2004c00f0132016400d802501de040c06783f500121acc09e4009801a003c00d92e30176021c02c802501de03340018fe10132040c00f802d018a14fc005805b027a0024146860b200602140eb8026805b0264273800323d201ec684828d203200bc13b8bc3004f022c037400d801e016401280ef019e042c04c84e70206007c001854705ba00341d28064801b000c04c85470ab2156c007800c804b051c007c00f0196082a007c025001e104c08c80590132139c0018c2305ba1fdc239808908ea139c0018c23012635fc08d400f80b20264273800318460b740778fc50206033c04983f5023642040738381001d009601180031846026427380c1037600cc081802701e2031c1448281050e0094230846908da06740de90e700c607840d040258512139c08180250d561ab4181852701a20b7c0574025803a139c08180031846157c012911d1f9204fa013c0c10006308c16e811902ae104c3568063004a0284086904c804b021c060801d0e5e1bec37b8f3502f644744508ab680470c6c001401f81e2481c0678f20801f03bc08183388013041404c84e71dc60b32003c099000e002400f808700160ec408285e31faa067c00780110e5d007e04c8009000e002c0bd8c870762026427380050006332466b80490a0e0b0c15e83870bf2003c8348cd080130264003800b00be144c00180090ab602cc901817b001a082c04c800b020a05ec05d805f0fee021c901827d0006156c27380cb003e0a8405285772302003c067872f0f3a2f8a00fc105063202d200dc0dd0b21003604390190132139c0828ee325e20344098872e8013144c004400b8a26000c2ac81bb001302cc84b4007999202640028003000e32d4285804f06660af41618cd30bce0e1c00880f4800f32d404c80050006142c02782e7001207e415e82c304d607c40fb85e70bf20e1c003800b179204d2005c26b0132000c008800f1a1209b46684007991a322c00781e8800b00140038cca8013142c027815c800f001c1b98002800f3a1c7218e7b0012001c0018099017a01cc03c84fd00063544024807d05721f1c3e5875b0f02029c5e381f103f6389479f8e8a8013001c04c80bf1a29001e0028043000e339a002c00500ce00245ec8dbd182a390c0888191007222a47434009800a019c0018dbd182a305c0048103022e0c8418d831f01323a142ac80ff1b0a16e41f983df001602e47e6800d1eea3a245908028801b007457981d2801705340014009800600240028dbd182e305403381170642026474280ff1b0a3a3c30480b90762) (ReplayFast.packedGroup 1 0x6045c00381cf0006045c003801d00020054011800b224a1edc3b38005170226c2002c0230006045c0058001001244943da883b05d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30505 : (runProg 6 (evenMask 217) (s30505,get4 s30505 0) p30505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1170,Z5359,Z1170,Z1170⟩,⟨Z2210,(R Z6466 u88 88),Z2210,Z2210⟩,⟨(R Z2864 u64 64),(R (R Z7518 u28 28) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4251 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1402,Z5548,Z1402,Z1402⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6720 u28 28) u92 92),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3041,(R (R Z7701 u28 28) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4607,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z6950,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3259⟩,⟨⟨Z992,(R (R Z5249 u15 15) u79 79),Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6136,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2737,(R Z7235 u88 88),Z2737,Z2737⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1208,Z5408,Z1208,Z1208⟩,⟨Z2240,(R (R Z6514 u28 28) u92 92),Z2240,Z2240⟩,⟨(R u113 Z2934 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4326,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5602,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2435,(R (R Z6768 u28 28) u92 92),Z2435,Z2435⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7720 u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5193 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5982 u88 88),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2628,(R Z7008 u64 64),Z2628,Z2628⟩,Z3304⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5271 u15 15) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2015 103),Z6218,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2774,Z7314,Z2774,Z2774⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),Z5449,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2276,Z6584,Z2276,Z2276⟩,⟨(R u106 Z2982 106),(R (R (R Z7634 u28 28) u88 88) u92 92),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4414,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z5648,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6818 u28 28) u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3102 u92 92),(R Z7786 u64 64),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z924,(R (R Z5211 u15 15) u79 79),Z924,Z924⟩,⟨(R u103 Z1808 103),Z6018,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,Z7090,Z2661,Z2661⟩,Z3331⟩,⟨⟨Z1091,(R (R Z5302 u15 15) u79 79),Z1091,Z1091⟩,⟨(R (R Z2052 u8 8) u39 39),Z6366,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2802,(R (R Z7347 u28 28) u92 92),Z2802,Z2802⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4214 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u92 92),Z5500,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2318 109),Z6630,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R (R Z7663 u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨(R u93 Z1533 93),Z5774,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),(R Z6855 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3205,(R Z7836 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z962,(R (R Z5231 u15 15) u79 79),Z962,Z962⟩,⟨Z1843,Z6074,Z1843,Z1843⟩,⟨Z2677,(R Z7148 u104 104),Z2677,Z2677⟩,Z3434⟩,⟨⟨Z1138,Z5322,Z1138,Z1138⟩,⟨(R u106 Z2172 106),Z6416,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2832 103),(R Z7397 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,Z5363,Z1191,Z1191⟩,⟨Z2220,(R Z6474 u88 88),Z2220,Z2220⟩,⟨Z2871,Z7532,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z4266,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,Z5575,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6741,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3045,(R (R (R Z7707 u28 28) u92 92) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4679,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5863,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z6960 u28 28) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3291⟩,⟨⟨Z999,(R (R Z5255 u15 15) u79 79),Z999,Z999⟩,⟨Z1934,Z6146,Z1934,Z1934⟩,⟨Z2752,(R (R Z7242 u28 28) u92 92),Z2752,Z2752⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1216,Z5416,Z1216,Z1216⟩,⟨(R u12 Z2249 12),(R (R Z6522 u28 28) u92 92),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2947,(R (R Z7582 u28 28) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z4354,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1487 93),Z5614,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6778 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3079,(R (R Z7724 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5197 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5994,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2645,Z7016,Z2645,Z2645⟩,Z3308⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5275 u15 15) u79 79),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2021 103),(R (R Z6252 u28 28) u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,Z7328,Z2778,Z2778⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3963,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,Z5460,Z1316,Z1316⟩,⟨Z2285,Z6594,Z2285,Z2285⟩,⟨(R u106 Z2986 106),(R (R (R Z7638 u28 28) u88 88) u92 92),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4434,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5654,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2511 113),(R (R Z6830 u28 28) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7798 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z929,(R (R Z5217 u15 15) u79 79),Z929,Z929⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨Z2665,(R Z7106 u64 64),Z2665,Z2665⟩,Z3339⟩,⟨⟨Z1107,(R (R Z5306 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨Z2817,(R (R Z7351 u28 28) u92 92),Z2817,Z2817⟩,Z3649⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4219 u15 15) u79 79),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1359 u92 92),Z5507,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2322 109),Z6642,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R Z7669 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z554,Z4515,Z554,Z554⟩,⟨(R u29 Z1555 29),Z5784,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3209⟩,⟨⟨Z970,(R (R Z5235 u15 15) u79 79),Z970,Z970⟩,⟨Z1852,Z6084,Z1852,Z1852⟩,⟨Z2681,(R Z7169 u64 64),Z2681,Z2681⟩,Z3454⟩,⟨⟨(R Z1143 u88 88),Z5328,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6426,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2841,Z7494,Z2841,Z2841⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u88 88),Z5379,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2230,(R Z6488 u88 88),Z2230,Z2230⟩,⟨(R (R Z2889 u88 88) u104 104),Z7547,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z256 14),Z4298,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1410 u92 92),Z5581,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),Z6751,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3049,(R (R Z7712 u28 28) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4690,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u80 Z1648 80),Z5868,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2604 113),(R Z6975 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3295⟩,⟨⟨Z1008,(R (R Z5259 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1948,(R Z6166 u64 64),Z1948,Z1948⟩,⟨Z2763,(R Z7264 u64 64),Z2763,Z2763⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1227 u8 8),Z5433,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u12 Z2261 12),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2961,(R (R (R Z7587 u28 28) u64 64) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4370,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1491 93),Z5620,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),Z6800,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3086,(R (R Z7730 u28 28) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z904,(R (R Z5203 u15 15) u79 79),Z904,Z904⟩,⟨(R Z1788 u39 39),Z6002,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,Z7054,Z2649,Z2649⟩,Z3313⟩,⟨⟨(R u29 Z1057 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6278,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2782,(R Z7336 u88 88),Z2782,Z2782⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4198 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),Z5472,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2300 45),(R Z6606 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z455,Z4463,Z455,Z455⟩,⟨(R u29 Z1507 29),Z5693,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R (R Z6834 u28 28) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7804 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z933,(R (R Z5221 u15 15) u79 79),Z933,Z933⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,⟨Z2669,(R (R (R Z7120 u28 28) u92 92) u104 104),Z2669,Z2669⟩,Z3357⟩,⟨⟨Z1117,(R (R Z5310 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),(R (R Z7376 u64 64) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3675⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4235 u15 15) u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1380,Z5517,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3030,(R (R Z7677 u64 64) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4550,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5804,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6880 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z980,(R (R Z5241 u15 15) u79 79),Z980,Z980⟩,⟨(R u98 Z1859 98),Z6094,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2708 113),(R Z7203 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3488⟩,⟨⟨Z1148,Z5336,Z1148,Z1148⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6436,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2847,(R Z7505 u88 88),Z2847,Z2847⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3830,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1202,Z5404,Z1202,Z1202⟩,⟨Z2236,(R (R Z6506 u28 28) u92 92),Z2236,Z2236⟩,⟨(R u49 Z2895 49),(R (R Z7570 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z277 72),Z4314,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R Z6756 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,(R (R Z7716 u28 28) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4718,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6987 u28 28) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3299⟩,⟨⟨Z1018,(R (R Z5265 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u98 Z1967 98),(R (R Z6190 u28 28) u92 92),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2770,(R Z7282 u64 64),Z2770,Z2770⟩,Z3548⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3879,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1281 93),Z5439,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2270 106),Z6574,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2975 106),(R Z7608 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4386,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1495 93),Z5642,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z6810 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3095,(R Z7771 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z920,(R (R Z5207 u15 15) u79 79),Z920,Z920⟩,⟨(R u103 Z1797 103),Z6010,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2653,Z7082,Z2653,Z2653⟩,Z3319⟩,⟨⟨(R u93 Z1077 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,(R Z6354 u88 88),Z2041,Z2041⟩,⟨Z2786,(R (R Z7342 u64 64) u88 88),Z2786,Z2786⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4206 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,Z5495,Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R Z6618 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R (R Z7659 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4479,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1527 93),Z5739,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3182 u64 64),(R (R Z7814 u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z953,(R (R Z5225 u15 15) u79 79),Z953,Z953⟩,⟨Z1836,(R (R Z6058 u28 28) u92 92),Z1836,Z1836⟩,⟨Z2673,(R (R (R Z7127 u28 28) u64 64) u92 92),Z2673,Z2673⟩,Z3384⟩,⟨⟨Z1121,Z5316,Z1121,Z1121⟩,⟨(R u106 Z2165 106),(R Z6404 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2828,(R Z7382 u64 64),Z2828,Z2828⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4243 u15 15) u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1385 u28 28),Z5529,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6674,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3034,(R (R Z7684 u64 64) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z567 12),Z4583,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1590 93),Z5810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),(R (R Z6921 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3243⟩,⟨⟨Z986,(R (R Z5245 u15 15) u79 79),Z986,Z986⟩,⟨(R u45 Z1879 45),Z6120,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R (R Z7216 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3498⟩,⟨⟨Z1155,Z5340,Z1155,Z1155⟩,⟨Z2197,(R Z6458 u88 88),Z2197,Z2197⟩,⟨Z2856,(R (R (R Z7514 u28 28) u92 92) u104 104),Z2856,Z2856⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1172,Z5360,Z1172,Z1172⟩,⟨Z2212,(R Z6468 u88 88),Z2212,Z2212⟩,⟨(R Z2865 u64 64),(R (R Z7519 u28 28) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4254,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1403,Z5549,Z1403,Z1403⟩,⟨(R u109 Z2357 109),Z6724,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3042,(R (R (R Z7704 u28 28) u64 64) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4614,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5859,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2587 49),Z6952,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3260⟩,⟨⟨Z993,(R (R Z5252 u15 15) u79 79),Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6138 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,(R (R Z7239 u28 28) u92 92),Z2748,Z2748⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,Z5410,Z1210,Z1210⟩,⟨Z2241,(R (R Z6516 u28 28) u92 92),Z2241,Z2241⟩,⟨(R u113 Z2939 113),(R (R Z7579 u28 28) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4330,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),Z6770,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7721 u28 28) u92 92),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5194 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5984 u88 88),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2640,(R Z7009 u104 104),Z2640,Z2640⟩,Z3305⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5272 u15 15) u79 79),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2016 103),(R Z6230 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2775,(R Z7320 u88 88),Z2775,Z2775⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1299 93),Z5450,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2279 106),Z6586,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2983,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨Z1500,Z5649,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z6822 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3103 u92 92),(R Z7790 u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z925,(R (R Z5212 u15 15) u79 79),Z925,Z925⟩,⟨(R u103 Z1809 103),Z6020,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2662,(R (R Z7096 u28 28) u92 92),Z2662,Z2662⟩,Z3333⟩,⟨⟨Z1095,(R (R Z5303 u15 15) u79 79),Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u39 39),Z6368,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),(R (R Z7348 u28 28) u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4215 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u92 92),Z5501,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2319 109),Z6632,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z516 12),Z4506,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1535 93),Z5776,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),(R Z6856 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3206⟩,⟨⟨Z967,(R (R Z5232 u15 15) u79 79),Z967,Z967⟩,⟨(R u98 Z1846 98),Z6078,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2678,(R (R Z7151 u64 64) u104 104),Z2678,Z2678⟩,Z3437⟩,⟨⟨Z1139,Z5324,Z1139,Z1139⟩,⟨(R u106 (R u98 Z2173 98) 106),(R Z6418 u104 104),(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨(R u103 Z2833 103),(R Z7489 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,Z5376,Z1192,Z1192⟩,⟨Z2223,(R Z6476 u88 88),Z2223,Z2223⟩,⟨Z2877,Z7533,Z2877,Z2877⟩⟩,⟨⟨Z244,Z4270,Z244,Z244⟩,⟨(R Z1407 u92 92),Z5576,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),Z6743,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3046,(R (R (R Z7708 u28 28) u92 92) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4682,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5864,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R Z6971 u28 28) u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3292⟩,⟨⟨Z1001,(R (R Z5256 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1940,Z6154,Z1940,Z1940⟩,⟨Z2754,(R (R Z7243 u28 28) u92 92),Z2754,Z2754⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,Z5417,Z1219,Z1219⟩,⟨(R u12 Z2251 12),(R (R Z6524 u28 28) u92 92),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2950,(R (R Z7584 u28 28) u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u72 Z329 72),Z4358,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1488 93),Z5615,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6794 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3080,(R (R Z7725 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5198 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨Z2646,Z7017,Z2646,Z2646⟩,Z3309⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5276 u15 15) u79 79),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2022 103),Z6258,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,(R Z7331 u64 64),Z2779,Z2779⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4190 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z5464,Z1327,Z1327⟩,⟨(R Z2293 u76 76),(R Z6598 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2987,(R (R (R Z7639 u28 28) u88 88) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z441 65),Z4435,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z5657,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6831 u28 28) u92 92) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7799 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z930,(R (R Z5218 u15 15) u79 79),Z930,Z930⟩,⟨Z1823,Z6034,Z1823,Z1823⟩,⟨Z2666,(R (R Z7110 u88 88) u104 104),Z2666,Z2666⟩,Z3351⟩,⟨⟨Z1108,(R (R Z5307 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6382,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2818,(R (R (R Z7352 u28 28) u64 64) u92 92),Z2818,Z2818⟩,Z3651⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4231 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1360,Z5508,Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6646,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,(R Z7671 u88 88),Z3026,Z3026⟩⟩,⟨⟨Z558,Z4538,Z558,Z558⟩,⟨(R u29 Z1557 29),Z5785,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),Z6864,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3211⟩,⟨⟨Z971,(R (R Z5236 u15 15) u79 79),Z971,Z971⟩,⟨Z1853,Z6086,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z7176 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3455⟩,⟨⟨(R Z1144 u88 88),Z5329,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6428,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2843,Z7495,Z2843,Z2843⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),Z5380,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2231,(R (R Z6500 u28 28) u92 92),Z2231,Z2231⟩,⟨(R (R Z2890 u88 88) u104 104),Z7553,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z267 14),Z4302,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1411 u92 92),Z5583,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),(R Z6752 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3050,(R (R Z7713 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4702,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5872,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3296⟩,⟨⟨(R Z1010 u28 28),(R (R Z5262 u15 15) u79 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1949 u34 34),Z6178,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2764,(R Z7265 u104 104),Z2764,Z2764⟩,Z3540⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3876,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1254,Z5434,Z1254,Z1254⟩,⟨(R u12 Z2262 12),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2967 u42 42),(R Z7604 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4374,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1492 93),Z5621,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2477 80),(R Z6806 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3089,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z906,(R (R Z5204 u15 15) u79 79),Z906,Z906⟩,⟨Z1789,Z6004,Z1789,Z1789⟩,⟨Z2650,Z7055,Z2650,Z2650⟩,Z3315⟩,⟨⟨Z1065,(R (R Z5282 u15 15) u79 79),Z1065,Z1065⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6290 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2783,(R Z7337 u88 88),Z2783,Z2783⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4199 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨(R u45 Z2303 45),(R Z6608 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2991 106),(R Z7653 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5697,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2519 113),(R (R Z6835 u28 28) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,(R (R Z5222 u15 15) u79 79),Z934,Z934⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨Z2670,(R (R Z7121 u28 28) u92 92),Z2670,Z2670⟩,Z3359⟩,⟨⟨Z1118,(R (R Z5311 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u109 Z2122 109),Z6394,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,Z7377,Z2822,Z2822⟩,Z3677⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4238 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1382 u28 28),Z5519,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3031,(R Z7678 u88 88),Z3031,Z3031⟩⟩,⟨⟨(R Z562 u76 76),Z4555,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),Z5807,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),(R Z6883 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z983,(R (R Z5242 u15 15) u79 79),Z983,Z983⟩,⟨(R u98 Z1860 98),Z6106,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2713 113),(R (R Z7204 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3489⟩,⟨⟨Z1149,Z5337,Z1149,Z1149⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6446 u64 64),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2850,(R Z7506 u88 88),Z2850,Z2850⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨Z1203,Z5405,Z1203,Z1203⟩,⟨Z2237,(R (R Z6508 u28 28) u92 92),Z2237,Z2237⟩,⟨(R u113 Z2921 113),(R Z7571 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4318,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1473 29),Z5597,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6758,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3055,(R (R (R Z7717 u28 28) u64 64) u92 92),Z3055,Z3055⟩⟩,⟨⟨Z830,Z4722,Z830,Z830⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5976,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2615 113),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3301⟩,⟨⟨Z1019,(R (R Z5266 u15 15) u79 79),Z1019,Z1019⟩,⟨(R u98 Z1968 98),(R (R Z6191 u28 28) u92 92),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2771,Z7307,Z2771,Z2771⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u93 Z1286 93),Z5441,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2271 106),Z6578,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2976,(R (R Z7611 u64 64) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4402,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),Z5643,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z6811,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3099,(R (R Z7775 u64 64) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z921,(R (R Z5208 u15 15) u79 79),Z921,Z921⟩,⟨(R u103 Z1798 103),Z6012,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2654,(R Z7083 u88 88),Z2654,Z2654⟩,Z3320⟩,⟨⟨(R u93 Z1082 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2042,(R Z6356 u88 88),Z2042,Z2042⟩,⟨Z2787,(R (R Z7344 u28 28) u92 92),Z2787,Z2787⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4207 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,Z5496,Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R Z6620 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3004,(R (R Z7660 u88 88) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z495 106),Z4490,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1528 93),Z5740,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R Z6848 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3183,(R (R Z7817 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z954,(R (R Z5226 u15 15) u79 79),Z954,Z954⟩,⟨Z1837,(R (R Z6060 u28 28) u92 92),Z1837,Z1837⟩,⟨Z2674,(R Z7144 u64 64),Z2674,Z2674⟩,Z3385⟩,⟨⟨Z1127,Z5317,Z1127,Z1127⟩,⟨(R u106 Z2166 106),(R (R Z6406 u28 28) u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2829 103),(R Z7387 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3691⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4246 u15 15) u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3035,(R (R (R Z7697 u28 28) u92 92) u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z569 12),Z4598,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1592 93),Z5815,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6946,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3244⟩,⟨⟨Z988,(R (R Z5246 u15 15) u79 79),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,(R (R (R Z7227 u28 28) u88 88) u92 92),Z2731,Z2731⟩,Z3500⟩,⟨⟨Z1158,Z5347,Z1158,Z1158⟩,⟨Z2198,(R Z6460 u88 88),Z2198,Z2198⟩,⟨Z2859,(R (R Z7515 u28 28) u92 92),Z2859,Z2859⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1187,Z5361,Z1187,Z1187⟩,⟨Z2214,(R Z6470 u88 88),Z2214,Z2214⟩,⟨Z2867,(R (R Z7520 u28 28) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z227 65),Z4258,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,Z5550,Z1404,Z1404⟩,⟨(R u109 Z2358 109),(R Z6730 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3043,(R (R (R Z7705 u28 28) u92 92) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4618,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5860,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2588 49),Z6953,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3261⟩,⟨⟨Z995,(R (R Z5253 u15 15) u79 79),Z995,Z995⟩,⟨(R u109 Z1917 109),(R Z6140 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,(R (R (R Z7240 u28 28) u92 92) u104 104),Z2749,Z2749⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,Z5412,Z1212,Z1212⟩,⟨Z2242,(R (R Z6518 u28 28) u92 92),Z2242,Z2242⟩,⟨Z2942,(R (R (R Z7580 u28 28) u92 92) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z4334,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6771 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7722 u28 28) u64 64) u92 92),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5195 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z5986 u28 28) u92 92),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2642,(R Z7011 u104 104),Z2642,Z2642⟩,Z3306⟩,⟨⟨(R Z1038 u88 88),(R (R Z5273 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2019 103),Z6242,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2776,(R (R Z7321 u28 28) u92 92),Z2776,Z2776⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z5458,Z1304,Z1304⟩,⟨(R u106 Z2280 106),Z6588,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2984 106),(R (R (R Z7636 u28 28) u88 88) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1501 29),Z5651,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z6823 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3104 u92 92),(R Z7796 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z926,(R (R Z5213 u15 15) u79 79),Z926,Z926⟩,⟨(R u103 Z1810 103),Z6024,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2663,(R Z7099 u104 104),Z2663,Z2663⟩,Z3335⟩,⟨⟨Z1096,(R (R Z5304 u15 15) u79 79),Z1096,Z1096⟩,⟨(R (R Z2054 u8 8) u39 39),Z6374,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2815,(R (R Z7349 u28 28) u92 92),Z2815,Z2815⟩,Z3644⟩⟩,⟨⟨⟨Z139,(R (R Z4217 u15 15) u79 79),Z139,Z139⟩,⟨(R Z1357 u92 92),Z5503,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R Z7667 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z522 12),Z4507,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z6857 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3207⟩,⟨⟨Z968,(R (R Z5233 u15 15) u79 79),Z968,Z968⟩,⟨(R u98 Z1847 98),Z6080,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2679,Z7154,Z2679,Z2679⟩,Z3451⟩,⟨⟨Z1140,Z5326,Z1140,Z1140⟩,⟨(R u106 Z2174 106),(R Z6420 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2835,(R (R Z7490 u28 28) u92 92),Z2835,Z2835⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,Z5377,Z1193,Z1193⟩,⟨Z2224,(R Z6480 u88 88),Z2224,Z2224⟩,⟨(R Z2887 u104 104),Z7534,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨(R Z1408 u92 92),Z5578,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,Z6744,Z2382,Z2382⟩,⟨Z3047,(R (R (R Z7709 u28 28) u92 92) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4686,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5866,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6973 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3293⟩,⟨⟨Z1002,(R (R Z5257 u15 15) u79 79),Z1002,Z1002⟩,⟨(R Z1945 u34 34),Z6156,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2757,(R (R Z7244 u28 28) u92 92),Z2757,Z2757⟩,Z3528⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3873,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1224 u8 8),Z5421,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u12 Z2252 12),(R (R Z6526 u28 28) u92 92),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2957,(R (R Z7585 u28 28) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4362,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2468 80),(R (R Z6795 u28 28) u92 92),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3083,Z3083⟩⟩,⟨⟨Z883,(R (R Z5199 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1786 u39 39),(R Z5998 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2647,(R Z7026 u64 64),Z2647,Z2647⟩,Z3311⟩,⟨⟨Z1042,(R (R Z5279 u15 15) u79 79),Z1042,Z1042⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6262 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2780,(R (R (R Z7332 u28 28) u88 88) u92 92),Z2780,Z2780⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4194 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),Z5469,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2297 45),(R Z6602 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2988 106),(R (R (R Z7640 u28 28) u88 88) u92 92),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4446,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z5669,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z6832 u28 28) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7802 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z931,(R (R Z5219 u15 15) u79 79),Z931,Z931⟩,⟨Z1824,Z6038,Z1824,Z1824⟩,⟨Z2667,(R Z7111 u88 88),Z2667,Z2667⟩,Z3352⟩,⟨⟨Z1111,(R (R Z5308 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6384,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2819 103),(R Z7369 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3656⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4233 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1375,Z5511,Z1375,Z1375⟩,⟨(R u109 Z2324 109),Z6648,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3028,(R Z7673 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4542,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5787,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6865,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z972,(R (R Z5237 u15 15) u79 79),Z972,Z972⟩,⟨Z1854,Z6088,Z1854,Z1854⟩,⟨(R u49 Z2694 49),(R (R Z7177 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3456⟩,⟨⟨(R Z1145 u88 88),Z5330,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2178 106),Z6430,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2844,(R (R (R Z7501 u28 28) u88 88) u92 92),Z2844,Z2844⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1198 u88 88),Z5381,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2233,(R (R (R Z6502 u28 28) u92 92) u104 104),Z2233,Z2233⟩,⟨(R (R Z2891 u88 88) u104 104),Z7555,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u8 8),Z4306,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z5586,Z1412,Z1412⟩,⟨(R u109 Z2409 109),(R (R Z6753 u28 28) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R (R Z7714 u28 28) u92 92),Z3051,Z3051⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4706,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R (R (R Z6984 u28 28) u92 92) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3297⟩,⟨⟨(R Z1013 u28 28),(R (R Z5263 u15 15) u79 79),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u98 Z1956 98),Z6182,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2768,(R (R Z7271 u64 64) u104 104),Z2768,Z2768⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z5437,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2263 u42 42),(R Z6570 u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2970 u42 42),(R Z7605 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u103 Z342 103),Z4378,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1493 93),Z5622,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2480 80),(R (R Z6807 u28 28) u92 92),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3090,(R Z7769 u104 104),Z3090,Z3090⟩⟩,⟨⟨Z907,(R (R Z5205 u15 15) u79 79),Z907,Z907⟩,⟨(R Z1791 u39 39),Z6006,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2651,(R Z7056 u88 88),Z2651,Z2651⟩,Z3316⟩,⟨⟨(R u93 Z1070 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6292 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2784,(R Z7339 u88 88),Z2784,Z2784⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4202 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5476,Z1342,Z1342⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6614 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2992 106),(R Z7655 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4474,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1509 29),Z5700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6836 u28 28) u92 92),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3158,(R Z7808 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z936,(R (R Z5223 u15 15) u79 79),Z936,Z936⟩,⟨Z1828,(R Z6054 u88 88),Z1828,Z1828⟩,⟨Z2671,(R (R Z7124 u28 28) u92 92),Z2671,Z2671⟩,Z3373⟩,⟨⟨Z1119,(R (R Z5312 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u109 Z2128 109),(R Z6398 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2823 103),Z7378,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3679⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4239 u15 15) u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1383 u28 28),Z5522,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R (R Z7681 u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4575,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5808,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6887,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3237⟩,⟨⟨Z984,(R (R Z5243 u15 15) u79 79),Z984,Z984⟩,⟨(R Z1869 u104 104),Z6114,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2714 113),Z7206,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3491⟩,⟨⟨Z1151,Z5338,Z1151,Z1151⟩,⟨(R u106 Z2185 106),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2852,(R (R Z7511 u64 64) u88 88),Z2852,Z2852⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1205,Z5406,Z1205,Z1205⟩,⟨Z2238,(R (R Z6510 u28 28) u92 92),Z2238,Z2238⟩,⟨(R u113 Z2927 113),(R Z7572 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4322,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1474 29),Z5598,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),Z6766,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3060,(R (R Z7718 u28 28) u92 92),Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4727,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1751 98),Z5978,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2616 113),Z7002,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3302⟩,⟨⟨Z1025,(R (R Z5267 u15 15) u79 79),Z1025,Z1025⟩,⟨(R u98 Z1969 98),(R (R Z6192 u28 28) u92 92),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2772,(R (R Z7309 u28 28) u92 92),Z2772,Z2772⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2273,Z6580,Z2273,Z2273⟩,⟨(R u106 Z2978 106),Z7614,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4406,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),Z5644,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z6814,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3100 u92 92),Z7776,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z922,(R (R Z5209 u15 15) u79 79),Z922,Z922⟩,⟨Z1799,Z6014,Z1799,Z1799⟩,⟨Z2659,(R (R Z7084 u28 28) u92 92),Z2659,Z2659⟩,Z3321⟩,⟨⟨(R u93 Z1083 93),(R (R Z5300 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2044,(R (R Z6358 u28 28) u92 92),Z2044,Z2044⟩,⟨Z2791,(R (R (R Z7345 u28 28) u92 92) u104 104),Z2791,Z2791⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4210 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z5497,Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z6624 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,(R (R Z7661 u88 88) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u106 Z505 106),Z4494,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1530 93),Z5741,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2527 49),Z6849,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3195,Z7818,Z3195,Z3195⟩⟩,⟨⟨Z959,(R (R Z5229 u15 15) u79 79),Z959,Z959⟩,⟨Z1838,Z6066,Z1838,Z1838⟩,⟨Z2675,(R Z7145 u104 104),Z2675,Z2675⟩,Z3388⟩,⟨⟨Z1128,Z5318,Z1128,Z1128⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z6408 u28 28) u92 92),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u103 Z2830 103),(R Z7394 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4247 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,Z5538,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6694,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3037,(R (R Z7698 u28 28) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z574 12),Z4602,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1594 93),Z5854,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R Z6947 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3246⟩,⟨⟨Z989,(R (R Z5247 u15 15) u79 79),Z989,Z989⟩,⟨(R u109 Z1905 109),(R (R Z6128 u28 28) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z7231 u88 88),Z2734,Z2734⟩,Z3501⟩,⟨⟨Z1161,Z5353,Z1161,Z1161⟩,⟨Z2199,(R (R Z6462 u88 88) u104 104),Z2199,Z2199⟩,⟨(R Z2861 u64 64),(R (R Z7516 u28 28) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,Z5362,Z1190,Z1190⟩,⟨Z2217,(R Z6472 u88 88),Z2217,Z2217⟩,⟨Z2868,(R (R (R Z7521 u28 28) u64 64) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z232 65),Z4262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1405,Z5573,Z1405,Z1405⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6737 u28 28) u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3044,(R (R (R Z7706 u28 28) u92 92) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4678,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5862,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R Z6958 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3263⟩,⟨⟨Z996,(R (R Z5254 u15 15) u79 79),Z996,Z996⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨Z2750,(R (R Z7241 u28 28) u92 92),Z2750,Z2750⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1214,Z5415,Z1214,Z1214⟩,⟨Z2248,(R (R Z6520 u28 28) u92 92),Z2248,Z2248⟩,⟨Z2946,(R (R Z7581 u28 28) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4346,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6773,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7723 u28 28) u92 92),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5196 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5988 u28 28) u92 92),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2644,(R (R Z7015 u64 64) u104 104),Z2644,Z2644⟩,Z3307⟩,⟨⟨(R Z1039 u92 92),(R (R Z5274 u15 15) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2020 103),(R (R Z6250 u28 28) u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2777,Z7323,Z2777,Z2777⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R u106 Z2282 106),Z6590,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2985,(R (R (R Z7637 u28 28) u88 88) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),Z5652,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7797 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z927,(R (R Z5216 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1815 u97 97),(R Z6026 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2664,Z7100,Z2664,Z2664⟩,Z3337⟩,⟨⟨Z1101,(R (R Z5305 u15 15) u79 79),Z1101,Z1101⟩,⟨(R (R Z2055 u8 8) u39 39),Z6378,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),(R (R Z7350 u28 28) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4218 u15 15) u79 79),Z141,Z141⟩,⟨Z1358,Z5505,Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z6640,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3016,(R Z7668 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z528,Z4510,Z528,Z528⟩,⟨(R u29 Z1554 29),Z5783,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6862 u64 64) u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3208⟩,⟨⟨Z969,(R (R Z5234 u15 15) u79 79),Z969,Z969⟩,⟨(R u98 Z1848 98),Z6082,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2680,(R Z7162 u64 64),Z2680,Z2680⟩,Z3452⟩,⟨⟨(R Z1142 u88 88),Z5327,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2175 106),Z6422,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2840,Z7492,Z2840,Z2840⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u88 88),Z5378,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,(R Z6484 u88 88),Z2225,Z2225⟩,⟨(R Z2888 u88 88),Z7546,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u14 Z255 14),Z4294,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1409 u92 92),Z5579,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2383 45),(R Z6747 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),Z3048,Z3048⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4687,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),Z5867,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2603 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3294⟩,⟨⟨Z1005,(R (R Z5258 u15 15) u79 79),Z1005,Z1005⟩,⟨(R Z1946 u34 34),Z6162,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2762,(R (R (R Z7247 u28 28) u64 64) u92 92),Z2762,Z2762⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1226 u8 8),Z5425,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u12 Z2260 12),(R (R Z6528 u28 28) u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2959,(R (R Z7586 u28 28) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z332 72),Z4366,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1490 93),Z5619,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),Z6799,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3084,(R (R Z7727 u28 28) u92 92),Z3084,Z3084⟩⟩,⟨⟨Z894,(R (R Z5202 u15 15) u79 79),Z894,Z894⟩,⟨(R Z1787 u39 39),(R Z6000 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2648,(R (R Z7042 u28 28) u92 92),Z2648,Z2648⟩,Z3312⟩,⟨⟨(R u29 Z1044 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6266,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2781,(R Z7334 u88 88),Z2781,Z2781⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4195 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1330 u28 28),Z5471,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2298 45),(R Z6604 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2989 106),(R (R (R Z7641 u28 28) u88 88) u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4454,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5675,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z6833 u28 28) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7803 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z932,(R (R Z5220 u15 15) u79 79),Z932,Z932⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨Z2668,(R (R Z7117 u64 64) u88 88),Z2668,Z2668⟩,Z3353⟩,⟨⟨Z1114,(R (R Z5309 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6386,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2820,(R Z7370 u104 104),Z2820,Z2820⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4234 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1378,Z5516,Z1378,Z1378⟩,⟨(R u109 Z2325 109),(R Z6651 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,(R Z7674 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4546,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5788,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3233 u64 64)⟩,⟨⟨Z979,(R (R Z5238 u15 15) u79 79),Z979,Z979⟩,⟨(R u98 Z1858 98),Z6090,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2705,(R Z7180 u104 104),Z2705,Z2705⟩,Z3458⟩,⟨⟨(R Z1147 u88 88),Z5335,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6434,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z2846,(R Z7503 u88 88),Z2846,Z2846⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5385,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,(R (R (R Z6504 u28 28) u92 92) u104 104),Z2235,Z2235⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7567 u28 28) u88 88) u92 92),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z276 72),Z4310,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1468 29),Z5592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6755,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3052,(R (R Z7715 u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4714,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6985 u28 28) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3298⟩,⟨⟨(R Z1015 u28 28),(R (R Z5264 u15 15) u79 79),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u98 Z1957 98),(R Z6188 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2769,Z7272,Z2769,Z2769⟩,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3878,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1278,Z5438,Z1278,Z1278⟩,⟨(R u106 Z2269 106),(R Z6572 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2973,(R Z7606 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z345 103),Z4382,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1494 93),Z5623,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),Z6809,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3092,(R Z7770 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z908,(R (R Z5206 u15 15) u79 79),Z908,Z908⟩,⟨(R u103 Z1796 103),Z6008,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2652,Z7064,Z2652,Z2652⟩,Z3317⟩,⟨⟨(R u93 Z1076 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2029 103),Z6350,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2785,(R Z7341 u88 88),Z2785,Z2785⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4203 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,Z5477,Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R Z6616 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R Z7658 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4478,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5701,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2523 49),(R (R Z6837 u28 28) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3181 u64 64),(R (R Z7811 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z941,(R (R Z5224 u15 15) u79 79),Z941,Z941⟩,⟨Z1835,(R Z6056 u88 88),Z1835,Z1835⟩,⟨Z2672,(R (R Z7126 u28 28) u92 92),Z2672,Z2672⟩,Z3375⟩,⟨⟨Z1120,Z5313,Z1120,Z1120⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6402 u88 88),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u103 Z2827 103),Z7379,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3689⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4242 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1384 u28 28),Z5526,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2332 45),(R Z6670 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z7683 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z564 u79 79),Z4582,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1583 93),Z5809,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,(R Z6905 u88 88),Z2575,Z2575⟩,Z3242⟩,⟨⟨Z985,(R (R Z5244 u15 15) u79 79),Z985,Z985⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7209,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3495⟩,⟨⟨Z1154,Z5339,Z1154,Z1154⟩,⟨Z2189,(R (R (R Z6452 u28 28) u88 88) u92 92),Z2189,Z2189⟩,⟨Z2853,(R (R Z7513 u28 28) u92 92),Z2853,Z2853⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1206,Z5407,Z1206,Z1206⟩,⟨Z2239,(R (R Z6512 u28 28) u92 92),Z2239,Z2239⟩,⟨(R u113 Z2933 113),(R Z7576 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4323,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1477 29),Z5599,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6767 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3066,(R (R Z7719 u28 28) u92 92),Z3066,Z3066⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5980,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2617 113),Z7004,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3303⟩,⟨⟨Z1031,(R (R Z5268 u15 15) u79 79),Z1031,Z1031⟩,⟨(R Z1974 u104 104),(R Z6202 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,Z7311,Z2773,Z2773⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2274,Z6582,Z2274,Z2274⟩,⟨Z2979,(R Z7629 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4410,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),Z5645,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z6817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3101 u92 92),Z7777,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z923,(R (R Z5210 u15 15) u79 79),Z923,Z923⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨Z2660,Z7086,Z2660,Z2660⟩,Z3325⟩,⟨⟨(R u93 Z1088 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2047,(R (R Z6360 u28 28) u92 92),Z2047,Z2047⟩,⟨Z2796,(R (R Z7346 u28 28) u92 92),Z2796,Z2796⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4211 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1354 u92 92),Z5499,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3006,(R (R Z7662 u88 88) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4498,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z5745,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z6850,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3198,Z7833,Z3198,Z3198⟩⟩,⟨⟨Z960,(R (R Z5230 u15 15) u79 79),Z960,Z960⟩,⟨(R Z1839 u34 34),(R Z6070 u104 104),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2676,(R Z7146 u104 104),Z2676,Z2676⟩,Z3433⟩,⟨⟨Z1131,Z5321,Z1131,Z1131⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6414,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2831,(R Z7396 u64 64),Z2831,Z2831⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4250 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,Z5547,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6696,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3038,(R (R Z7699 u28 28) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z580 12),Z4606,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1604 u79 79),Z5856,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2579 49),(R (R Z6948 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3258⟩,⟨⟨Z990,(R (R Z5248 u15 15) u79 79),Z990,Z990⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,(R Z7233 u88 88),Z2736,Z2736⟩,Z3505⟩,⟨⟨Z1167,Z5358,Z1167,Z1167⟩,⟨Z2209,(R (R Z6464 u88 88) u104 104),Z2209,Z2209⟩,⟨(R Z2862 u64 64),(R (R Z7517 u28 28) u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30505 ok30505)
