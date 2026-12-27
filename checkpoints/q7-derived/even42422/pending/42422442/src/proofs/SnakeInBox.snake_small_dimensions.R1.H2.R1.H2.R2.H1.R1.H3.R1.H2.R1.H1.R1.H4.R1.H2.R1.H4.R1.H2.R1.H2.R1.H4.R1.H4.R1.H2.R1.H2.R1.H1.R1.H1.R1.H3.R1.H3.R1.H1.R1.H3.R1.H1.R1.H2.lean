import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560312827956) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 6124958618387998687240) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 9076689904751377694788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805122822326)) (node (node (lf 11476770955) (lf 891797947497889800) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 101164465455116) (lf 134702591025301) (lf 134702591025301)) (lf 12691792317210304249880) (lf 3408193)) (node (node (lf 117108257235091) (lf 16845553686) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 134150485868566) (lf 1548459) (lf 1548459)) (lf 123709958095056) (lf 85772107743256)) (node (node (lf 101715094462613) (lf 140754334040102) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342661) (lf 2097360) (lf 112713432342661) (lf 112713432342661)) (lf 8389501005) (lf 94568603549726))) (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 13959757832) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 1108016358136594520) (lf 14295916691) (lf 14295916691)) (lf 9335178535360133824700)) (node (node (lf 95118293049477) (lf 698139315498287116) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 108861181181966) (lf 105015777091751) (lf 105015777091751)) (lf 1728715) (lf 3490125)) (node (node (lf 7822230218758660702340) (lf 11007123492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389140541) (lf 8560181045397803286550) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 105563317338136)) (node (node (lf 10478164998020038606868) (lf 107762542116932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1035945575462789254) (lf 6789149506826970382372) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9298226494919463764140) (lf 112160789856286))) (node (node (node (lf 1543626759) (lf 1638472) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 747672310840082440) (lf 16040452239) (lf 16040452239)) (lf 1098999269653364932) (lf 3482023)) (node (node (lf 96217938911371) (lf 738675560569667598) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 891790797451083790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3408225)) (node (node (lf 118208171548823) (lf 16846258284) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091037) (lf 127554489745446) (lf 16980091037) (lf 16980091037)) (lf 7047274567) (lf 86871887822876)) (node (node (lf 1351717) (lf 1130534361642156102) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 8707908128071660404772) (lf 128107132035271) (lf 128107132035271)) (lf 16443662547) (lf 7084369473998944649260))) (node (node (node (lf 1122313) (lf 698134917183275016) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8560181037701221892104) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 3490077)) (node (node (lf 10134659219) (lf 1130493676355878932) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703129) (lf 135249863294996) (lf 106115288703129) (lf 106115288703129)) (lf 6376054815) (lf 3178869)) (node (node (lf 7896026205551422750854) (lf 1071946881670430756) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 135253084520516) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908841) (lf 109961632350236)) (node (node (lf 126456052375686) (lf 138004682096728) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772246155) (lf 1153049059096592422) (lf 15772246155) (lf 15772246155)) (lf 139104664461493) (lf 138550008840236)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 82472499068936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854107422429315212) (lf 1107993268392230980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056435)) (node (node (lf 13624500363) (lf 85221278679048) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 127552744914956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778323) (lf 3547567)) (node (node (lf 86321931657349) (lf 1130511268676403222) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 6789140491931134230550) (lf 1564827) (lf 1564827)) (lf 1594336947366314084) (lf 86871619387416)) (node (node (lf 84122707067016) (lf 138001058037816) (lf 84122707067016) (lf 84122707067016)) (node (lf 954875284611965060) (lf 16375513176) (lf 954875284611965060) (lf 954875284611965060)) (lf 110016824868412175078228012) (lf 95668115193886))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 130851011411976) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 141304157438144)) (node (node (lf 774704907278172292) (lf 828747552983023628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669463) (lf 130851414065166) (lf 135802102669463) (lf 135802102669463)) (lf 1663131) (lf 3490127)) (node (node (lf 47830433718291) (lf 12349300792) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009373) (lf 91270471270436) (lf 4094009373) (lf 4094009373)) (lf 16443580645) (lf 7896161310237346398232)) (node (node (lf 990878240020267148) (lf 1130533261996294212) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 8707610890496253411364) (lf 57729259987013) (lf 57729259987013)) (lf 7449927727) (lf 116558836432926))) (node (node (node (lf 4765048839) (lf 138552156323916) (lf 4765048839) (lf 4765048839)) (node (lf 1425580) (lf 1153012773199069192) (lf 1425580) (lf 1425580)) (lf 9003002017000365523092) (lf 3408145)) (node (node (lf 95667109314694) (lf 1130512367651176462) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 140751448162318) (lf 3825655861) (lf 3825655861)) (lf 15101304989) (lf 3514795)) (node (node (lf 100615985488019) (lf 16846340214) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 108863999754296) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 7527046286976412385308)) (node (node (lf 98967590576260) (lf 140754334302278) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912455598217) (lf 7305739406784581795878) (lf 114912455598217) (lf 114912455598217)) (lf 16309182643) (lf 105564659515436))) (node (node (node (lf 598025) (lf 1130484879457419272) (lf 598025) (lf 598025)) (node (lf 64324987297813) (lf 1044909887320686600) (lf 64324987297813) (lf 64324987297813)) (lf 1108003719927611542) (lf 3473695)) (node (node (lf 14161207443) (lf 1130511268542185492) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897432) (lf 7305739396888977145876) (lf 105565532897432) (lf 105565532897432)) (lf 14967038111) (lf 3252619)) (node (node (lf 31337759301641) (lf 882796796832153638) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575609) (lf 127556637229126) (lf 12953575609) (lf 12953575609)) (lf 128108541542600) (lf 116558702215196)) (node (node (lf 7046750245) (lf 1130538761970434152) (lf 7046750245) (lf 7046750245)) (node (lf 12249124504285601153036) (lf 9002902921859335503928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1135041812513980596) (lf 116559910174766)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 936831194992132104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1504262754990112782) (lf 1044943972181147718) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 14020088513050138345532)) (node (node (lf 3020136461) (lf 1130533257969762312) (lf 3020136461) (lf 3020136461)) (node (lf 9002857884217955877012) (lf 17181016076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810643) (lf 3260741)) (node (node (lf 117108257235077) (lf 1130533258909286422) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056371) (lf 7305739397988488773654) (lf 2056371) (lf 2056371)) (lf 1925351) (lf 7895990173451506008088)) (node (node (lf 101165338624136) (lf 1071957876786708536) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630279) (lf 135255500439656) (lf 1630279) (lf 1630279)) (lf 139104127590605) (lf 98966650126366))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 6789140484234552836104) (lf 11745452199) (lf 11745452199)) (lf 64327135043605) (lf 3162371)) (node (node (lf 918828892453707908) (lf 1044920335097200652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 8560027918612425900046) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 3178841)) (node (node (lf 30238650327059) (lf 16845946950) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 11006574628) (lf 12953559213) (lf 12953559213)) (lf 15906676933) (lf 117657945423896)) (node (node (lf 10551960965571011592206) (lf 1107993270875504708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 8560118002699601379364) (lf 57729259986953) (lf 57729259986953)) (lf 16040935598) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 1153022668803866632) (lf 1466419) (lf 1466419)) (lf 48934106488855) (lf 3178773)) (node (node (lf 1006739465) (lf 1071934784895041550) (lf 1006739465) (lf 1006739465)) (node (lf 3825655833) (lf 8781695092272004923406) (lf 3825655833) (lf 3825655833)) (lf 16980353229) (lf 3309923)) (node (node (lf 118208171532423) (lf 1130494776941264932) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 130854232637496) (lf 12953575599) (lf 12953575599)) (lf 15638257831) (lf 95667980976156)) (node (node (lf 1026919682631049348) (lf 138004548681836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 936859236700815496) (lf 8707691956389057855526) (lf 936859236700815496) (lf 936859236700815496)) (lf 64329148440629) (lf 112161729380396))) (node (node (node (lf 83572078723204) (lf 738675560167014408) (lf 83572078723204) (lf 83572078723204)) (node (lf 101716973740181) (lf 8781695088973470040072) (lf 101716973740181) (lf 101716973740181)) (lf 53332287348809) (lf 3457325)) (node (node (lf 29139004497941) (lf 1130531059751780372) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 9076870022348193775636) (lf 516147) (lf 516147)) (lf 1585320401457348696) (lf 3219847)) (node (node (lf 48929945329673) (lf 138002669289510) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559289) (lf 135253218738246) (lf 17248559289) (lf 17248559289)) (lf 7449976939) (lf 138548935098396)) (node (node (lf 3825508361) (lf 1099009161364930670) (lf 3825508361) (lf 3825508361)) (node (lf 112713566560397) (lf 1044936275599753272) (lf 112713566560397) (lf 112713566560397)) (lf 1135041811574325428) (lf 1425454)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 91268592222216) (lf 11611234445) (lf 11611234445)) (node (lf 15034097864) (lf 127557308317784) (lf 15034097864) (lf 15034097864)) (lf 141304224653501)) (node (node (lf 42334217805837) (lf 1107970729612066824) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 1107962482066653196) (lf 65424633159703) (lf 65424633159703)) (lf 1827027) (lf 3211591)) (node (node (lf 117110136283269) (lf 1130537656955863062) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 9076626829067826954262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315726437) (lf 98966247473176)) (node (node (lf 1302683) (lf 140754334187576) (lf 1302683) (lf 1302683)) (node (lf 118210990497927) (lf 17181818990) (lf 118210990497927) (lf 118210990497927)) (lf 1135037413930598604) (lf 105563719991326))) (node (node (node (lf 13221798021) (lf 7822338331533634011208) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 9076536749378697986056) (lf 11745419407) (lf 11745419407)) (lf 117112149942421) (lf 3293443)) (node (node (lf 253967) (lf 1107970729880502284) (lf 253967) (lf 253967)) (node (lf 7010591510958326464662) (lf 8781478919489890746382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 3359067)) (node (node (lf 100615582834835) (lf 2056280) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 101166210285606) (lf 12685058205) (lf 12685058205)) (lf 15369543845) (lf 6346391615862070296604)) (node (node (lf 999886538786652302) (lf 138001997561926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745161) (lf 891802892078989348) (lf 57730333745161) (lf 57730333745161)) (lf 24696963180) (lf 7527082324569524437036))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 8560172030501967134728) (lf 16308936883) (lf 16308936883)) (lf 135804116164807) (lf 3424537)) (node (node (lf 18253725704) (lf 698140415546802196) (lf 18253725704) (lf 18253725704)) (node (lf 4362543129) (lf 13959856148) (lf 4362543129) (lf 4362543129)) (lf 6510338135) (lf 3408241)) (node (node (lf 7895918115861830975622) (lf 891802896575283236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 13960249412) (lf 12819226783) (lf 12819226783)) (lf 16577781959) (lf 7822284264148849655836)) (node (node (lf 127005338427527) (lf 127553751547992) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 1044949473900167206) (lf 1663051) (lf 1663051)) (lf 139104664576213) (lf 117659287601196))) (node (node (node (lf 109961364447366) (lf 828747552714588168) (lf 109961364447366) (lf 109961364447366)) (node (lf 103916265447589) (lf 7305586270103599759372) (lf 103916265447589) (lf 103916265447589)) (lf 48933972287513) (lf 3391797)) (node (node (lf 83418980840614172431630340) (lf 1130537656821645332) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1007659) (lf 10067050518) (lf 1007659) (lf 1007659)) (lf 193520556802136) (lf 3473789)) (node (node (lf 10330573028832560988180) (lf 1130531060959739942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940565910847266820) (lf 15839395948) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15772246187) (lf 7084324430306089467934)) (node (node (lf 3154485291) (lf 1130538762775740532) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 9076870042139403075640) (lf 130306155323533) (lf 130306155323533)) (lf 135805928259798) (lf 105565196386356))))) (node (node (node (node (node (lf 155653) (lf 117659824472116) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 8559928836122088685576) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 114362363347012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1112522164304265398)) (node (node (lf 13624254603) (lf 1130512367248523272) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 107761535320076) (lf 103915996881045) (lf 103915996881045)) (lf 778333) (lf 3473729)) (node (node (lf 99516339626131) (lf 1130494776001740822) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 135249997512726) (lf 2056381) (lf 2056381)) (lf 140752589668572) (lf 85772107743256)) (node (node (lf 101715094462601) (lf 1130511270958104632) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 15570108504) (lf 125908377247941) (lf 125908377247941)) (lf 8389500973) (lf 7379481342685233922078))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 9127526408) (lf 12684992653) (lf 12684992653)) (node (lf 16309215443) (lf 9076870068527682142312) (lf 16309215443) (lf 16309215443)) (lf 141304224555201)) (node (node (lf 112710479093893) (lf 10403020812) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 13959806990) (lf 135802505339063) (lf 135802505339063)) (lf 2056403) (lf 3539277)) (node (node (lf 7822230220957683957892) (lf 16845668388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 114359276339222) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 7822320290746845429784)) (node (node (lf 10478164998020038606860) (lf 138001863344196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 126458200121478) (lf 7305658340891777351716) (lf 126458200121478) (lf 126458200121478)) (lf 1135037413527748780) (lf 9298077834343338311710))) (node (node (node (lf 4764852231) (lf 116561923440716) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 8560036922513145774088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 990909030104334484) (lf 3514795)) (node (node (lf 96217938911367) (lf 828747553117241358) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8560181040999756775438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3440993)) (node (node (lf 100615582834823) (lf 15973179502) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564735) (lf 130853024677926) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 9297870667660967264284)) (node (node (lf 3557138469) (lf 1130537660177088582) (lf 3557138469) (lf 3557138469)) (node (lf 114912455614601) (lf 9076843009546522525732) (lf 114912455614601) (lf 114912455614601)) (lf 16443662515) (lf 100067101294636))) (node (node (node (lf 1677795335) (lf 1130480481410842632) (lf 1677795335) (lf 1677795335)) (node (lf 31339638464533) (lf 1153030365385375752) (lf 31339638464533) (lf 31339638464533)) (lf 1108007568553951430) (lf 3522845)) (node (node (lf 12013707411) (lf 747682760227078164) (lf 12013707411) (lf 12013707411)) (node (lf 864792845495992472) (lf 17181081620) (lf 864792845495992472) (lf 864792845495992472)) (lf 778271) (lf 3195253)) (node (node (lf 1253401) (lf 1130537657895387172) (lf 1253401) (lf 1253401)) (node (lf 175926223028284) (lf 17181474884) (lf 175926223028284) (lf 175926223028284)) (lf 860233) (lf 7822338307344378200092)) (node (node (lf 1035927981531652230) (lf 17181925464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656552321162) (lf 7305793459875714990136) (lf 128656552321162) (lf 128656552321162)) (lf 139104664330421) (lf 7896026214343152943150)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 6051207670890045292552) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9076870048736472842308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056427)) (node (node (lf 7453250302387237781643) (lf 137997836812296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 129751768203276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778315) (lf 3178821)) (node (node (lf 99516339658901) (lf 891797948437413910) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056383) (lf 8560027923010472411158) (lf 2056383) (lf 2056383)) (lf 1892581) (lf 7822194189957278826520)) (node (node (lf 101165338640532) (lf 1044936279022436408) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026932878649892996) (lf 16509747288) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139104127639757) (lf 7527082316872943042590))) (node (node (node (lf 11074084997) (lf 9298113881832055013440) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 135249057988616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 64327403610181) (lf 141304157438144)) (node (node (lf 918820095354028164) (lf 1130504670935449612) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617327796375) (lf 135249460641806) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 3539279)) (node (node (lf 30238650343447) (lf 16845832248) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 101166076067876) (lf 8389107757) (lf 8389107757)) (lf 15638241477) (lf 116558433779736)) (node (node (lf 990895282651873428) (lf 1071964473856475204) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 1153012775078117412) (lf 40136939708425) (lf 40136939708425)) (lf 909359) (lf 9298113863140357341214))) (node (node (node (lf 9597689991) (lf 1671244) (lf 9597689991) (lf 9597689991)) (node (lf 12886327468) (lf 936849886690082824) (lf 12886327468) (lf 12886327468)) (lf 1098999269653250196) (lf 3457297)) (node (node (lf 95668115988618) (lf 85221681332238) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772813337) (lf 1044913185855569934) (lf 31339772813337) (lf 31339772813337)) (lf 14832804045) (lf 3539297)) (node (node (lf 118208171532435) (lf 2097307) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 13960151096) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 94568469331996)) (node (node (lf 125356406571173) (lf 13959913560) (lf 125356406571173) (lf 125356406571173)) (node (lf 128106595131529) (lf 936849888703348774) (lf 128106595131529) (lf 128106595131529)) (lf 9224480056519836713138) (lf 105564659515436))) (node (node (node (lf 4899151881) (lf 698140414741495816) (lf 4899151881) (lf 4899151881)) (node (lf 93089501971846011145191444) (lf 1098953083654438920) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1108007568553853078) (lf 3522847)) (node (node (lf 14161436819) (lf 1130512368053829652) (lf 14161436819) (lf 14161436819)) (node (lf 105565532881048) (lf 8707754996888236507156) (lf 105565532881048) (lf 105565532881048)) (lf 123160269340830) (lf 3277175)) (node (node (lf 48929945346057) (lf 1130511269750145062) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559295) (lf 129755660517446) (lf 17248559295) (lf 17248559295)) (lf 15638249672) (lf 9298113862040845713436)) (node (node (lf 3825524745) (lf 140754334580840) (lf 3825524745) (lf 3825524745)) (node (lf 114912724082885) (lf 9076689898154307928120) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513849524) (lf 116559910174766)))) (node (node (node (node (lf 1204363) (lf 112162400469046) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 675614716802023432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123709085556937) (lf 8781695123058330501190) (lf 123709085556937) (lf 123709085556937)) (lf 114852565098911132447113276)) (node (node (lf 5167620109) (lf 1130534357481406472) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424645268) (lf 891789697939456012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810635) (lf 3293509)) (node (node (lf 117110136316053) (lf 1071941933532561430) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 936849887629606934) (lf 1400987) (lf 1400987)) (lf 1990887) (lf 95667712540696)) (node (node (lf 237595) (lf 1130534360702631992) (lf 237595) (lf 237595)) (node (lf 5839069255) (lf 17181769832) (lf 5839069255) (lf 5839069255)) (lf 139104127590573) (lf 100066161770526))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (node (lf 11745452175) (lf 738665111585325064) (lf 11745452175) (lf 11745452175)) (lf 102762089264516544363790356) (lf 3187075)) (node (node (lf 1171471) (lf 1130531059214909452) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 8781388847497343172622) (lf 135802505322663) (lf 135802505322663)) (lf 8389402717) (lf 3211609)) (node (node (lf 47832447049751) (lf 1704091) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 127554355527716) (lf 12953559197) (lf 12953559197)) (lf 15906676901) (lf 138548666662936)) (node (node (lf 10551960982613777399830) (lf 1130538759554515012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745221) (lf 8707691955289546227748) (lf 57730333745221) (lf 57730333745221)) (lf 16040902830) (lf 138549069316126))) (node (node (node (lf 10134610055) (lf 138552693194836) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 7305793433487435923464) (lf 3691421747) (lf 3691421747)) (lf 65426915254295) (lf 3195157)) (node (node (lf 149534520999944) (lf 1130534357884059662) (lf 149534520999944) (lf 149534520999944)) (node (lf 4362543157) (lf 82473304375316) (lf 4362543157) (lf 4362543157)) (lf 14832738461) (lf 3244397)) (node (node (lf 118209782210711) (lf 828752501791981604) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 135252279214136) (lf 12953575583) (lf 12953575583)) (lf 16577847527) (lf 7084369465202851627036)) (node (node (lf 3691372583) (lf 138004682899566) (lf 3691372583) (lf 3691372583)) (node (lf 1044945627757707400) (lf 1153022670817132582) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727329169461) (lf 112161729380396))) (node (node (node (lf 900803497552822404) (lf 1130493675550572552) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 99517816152213) (lf 9076842994153359736840) (lf 99517816152213) (lf 99517816152213)) (lf 53332287348761) (lf 3522861)) (node (node (lf 46732801155093) (lf 1071941933398343700) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 101165136543766) (lf 516139) (lf 516139)) (lf 1585320401457348696) (lf 3391869)) (node (node (lf 48932092846101) (lf 91269867700262) (lf 48932092846101) (lf 48932092846101)) (node (lf 1153027620231151800) (lf 17181491270) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 1277980)) (node (node (lf 7046897701) (lf 1130537662861443182) (lf 7046897701) (lf 7046897701)) (node (lf 121510062301381) (lf 1107986671322464312) (lf 121510062301381) (lf 121510062301381)) (lf 13798700558169410289718) (lf 138550143057966)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 101164197019656) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 17181573208) (lf 5839167571) (lf 5839167571)) (lf 139104664527037)) (node (node (lf 95118293049483) (lf 1130538755527983112) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 7305586271203111387150) (lf 101717107957927) (lf 101717107957927)) (lf 1827019) (lf 3260743)) (node (node (lf 6641530511650192507012) (lf 1107970730551590934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 7305793441184017317910) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 100065759117336)) (node (node (lf 1269907) (lf 891820488761327684) (lf 1269907) (lf 1269907)) (node (lf 126458200129735) (lf 135256305746036) (lf 126458200129735) (lf 126458200129735)) (lf 1135037413930598572) (lf 105563719991326))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 1153011673687425032) (lf 16040452263) (lf 16040452263)) (lf 134705007206597) (lf 3318163)) (node (node (lf 385039) (lf 698139315632504846) (lf 385039) (lf 385039)) (node (lf 9076653869361651925158) (lf 7305793436785970806798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3473755)) (node (node (lf 118207768879251) (lf 15570526312) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 108862791794726) (lf 16980091061) (lf 16980091061)) (lf 9003074085041038983332) (lf 7084261378811794538524)) (node (node (lf 999903581552459926) (lf 1044943975603830854) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 8560181053094384680996) (lf 114912455614661) (lf 114912455614661)) (lf 1990771) (lf 98967589650476))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 9076680864566774104072) (lf 12282388627) (lf 12282388627)) (lf 118211661586583) (lf 3473689)) (node (node (lf 18253709320) (lf 10403086356) (lf 18253709320) (lf 18253709320)) (node (lf 106115288719541) (lf 9932832788) (lf 106115288719541) (lf 106115288719541)) (lf 794719) (lf 3457393)) (node (node (lf 7896026205551489900690) (lf 90170356072484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581121) (lf 13154058308) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 105563585773596)) (node (node (lf 100067236438150) (lf 138004279394392) (lf 100067236438150) (lf 100067236438150)) (node (lf 630859) (lf 1044926379995103270) (lf 630859) (lf 630859)) (lf 139104664576181) (lf 117659287601196))) (node (node (node (lf 109961364447364) (lf 1130504670667014152) (lf 109961364447364) (lf 109961364447364)) (node (lf 103916265447573) (lf 675616915825278988) (lf 103916265447573) (lf 103916265447573)) (lf 53332287234073) (lf 3359035)) (node (node (lf 83418980840616371656237060) (lf 1107970730417373204) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558540946620442) (lf 127553416003606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 141302345490641) (lf 3506557)) (node (node (lf 10330573028832560988168) (lf 1071947981182058534) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11953940565911115702276) (lf 15973613678) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9224444023324234301610) (lf 7527046288075924013086)) (node (node (lf 3020251147) (lf 140754334679156) (lf 3020251147) (lf 3020251147)) (node (lf 130306960629957) (lf 891820484265033796) (lf 130306960629957) (lf 130306960629957)) (lf 135805928259766) (lf 105565196386356))))) (node (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (node (lf 15772016811) (lf 8781289765007005958152) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 1044949475913433156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1024123)) (node (node (lf 11476787339) (lf 114359612276744) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 13959790604) (lf 134702859460757) (lf 134702859460757)) (lf 761931) (lf 3506497)) (node (node (lf 117108525670547) (lf 1130504671606538262) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 17181098006) (lf 1564851) (lf 1564851)) (lf 140752589668560) (lf 7895918115857467949080)) (node (node (lf 101715094446217) (lf 1130512370469748792) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 15838576728) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005) (lf 8264925058224903012382))) (node (node (node (lf 4630814725) (lf 112163071557696) (lf 4630814725) (lf 4630814725)) (node (lf 15906349229) (lf 127552476479496) (lf 15906349229) (lf 15906349229)) (lf 14430134419) (lf 17249042656)) (node (node (lf 112711552835717) (lf 16845471756) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 9530179598) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 3359055)) (node (node (lf 7822230220957885309060) (lf 11141341222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 1044917583902081046) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 109961363914776)) (node (node (lf 103914386137229) (lf 1044942876092203076) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 747687704002871332) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 112160789856286))) (node (node (node (lf 2617434119) (lf 116561923440716) (lf 2617434119) (lf 2617434119)) (node (lf 12953444525) (lf 8707610875103090622472) (lf 12953444525) (lf 12953444525)) (lf 1098999269653364884) (lf 3547567)) (node (node (lf 783713206178758790) (lf 882790748645785614) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 9076689875064563744782) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3473761)) (node (node (lf 118207768879239) (lf 16846274670) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592311) (lf 135251071254566) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 86871887822876)) (node (node (lf 10773348927599370608644) (lf 1107994370387132486) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128106595147913) (lf 1153049058962374692) (lf 128106595147913) (lf 128106595147913)) (lf 16577880275) (lf 9297978762848117375020))) (node (node (node (lf 204809) (lf 698136016694919176) (lf 204809) (lf 204809)) (node (lf 64325255864357) (lf 114358336815112) (lf 64325255864357) (lf 64325255864357)) (lf 999917328870719638) (lf 3359007)) (node (node (lf 14161191059) (lf 1130504671472320532) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 7305649324896429572116) (lf 105565532897460) (lf 105565532897460)) (lf 15101321431) (lf 3277173)) (node (node (lf 13745439023113) (lf 828753601303609382) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028280) (lf 13960265798) (lf 175926223028280) (lf 175926223028280)) (lf 128108541542600) (lf 112160655638556)) (node (node (lf 3825524773) (lf 1130537662458789992) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 891813887195267128) (lf 1679437) (lf 1679437)) (lf 134705544077493) (lf 100067235512366)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 6124994647185017716744) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449665551) (lf 114362497564742) (lf 7449665551) (lf 7449665551)) (lf 2072701)) (node (node (lf 1155085) (lf 1044920334828765192) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 130851279847436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 104576584825608356753915930) (lf 3195205)) (node (node (lf 117108525703317) (lf 85222218203158) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466539) (lf 6789149499130388987926) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 94568200896536)) (node (node (lf 828746454143238280) (lf 1130531062167699512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276696404100) (lf 2097240) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104127639725) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 17180983304) (lf 61026049777679) (lf 61026049777679)) (lf 48933972254741) (lf 17248813248)) (node (node (lf 918828891447050372) (lf 882790748511567884) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 17181032462) (lf 135801968418983) (lf 135801968418983)) (lf 1810525) (lf 3391829)) (node (node (lf 47830836387863) (lf 13154607172) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 108862657576996) (lf 8389107741) (lf 8389107741)) (lf 15638241445) (lf 116558433779736)) (node (node (lf 990895282651873420) (lf 1130534361507938372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 7305739405685070168100) (lf 57730333745223) (lf 57730333745223)) (lf 16040935654) (lf 116558836432926))) (node (node (node (lf 10134560903) (lf 138552156323916) (lf 10134560903) (lf 10134560903)) (node (lf 1573038) (lf 8560117987306438590472) (lf 1573038) (lf 1573038)) (lf 1761367) (lf 3490065)) (node (node (lf 95668115988614) (lf 1044920335231418382) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543159) (lf 1071934784022446094) (lf 4362543159) (lf 4362543159)) (lf 16980353237) (lf 3162467)) (node (node (lf 118209782145171) (lf 2097403) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 12348751928) (lf 4228243487) (lf 4228243487)) (lf 16577798375) (lf 9297933718055750565916)) (node (node (lf 125355869642884) (lf 127557308735592) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035209) (lf 828753596807315494) (lf 128107132035209) (lf 128107132035209)) (lf 2007157) (lf 7822320301741961707564))) (node (node (node (lf 110511187370119) (lf 10402988040) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568025198314593337364) (lf 140746615881736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287348821) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 138002669142036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 8781541973183208931348) (lf 516157) (lf 516157)) (lf 1843297) (lf 3449251)) (node (node (lf 48932092846103) (lf 891803996086911014) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559225) (lf 130855172161606) (lf 12953559225) (lf 12953559225)) (lf 15638233288) (lf 116558702215196)) (node (node (lf 7046897703) (lf 1130534364192292972) (lf 7046897703) (lf 7046897703)) (node (lf 114912724082829) (lf 114361558040632) (lf 114912724082829) (lf 114912724082829)) (lf 1103514964915290292) (lf 123156980039726)))) (node (node (node (node (lf 80273610948740) (lf 112162400469046) (lf 80273610948740) (lf 80273610948740)) (node (lf 11068532865973856010252) (lf 8559964864919107715080) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027423944) (lf 9003056051943247773766) (lf 14027423944) (lf 14027423944)) (lf 141304224719085)) (node (node (lf 5167751181) (lf 1098963530357309448) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 8707754992490189996044) (lf 31339772698647) (lf 31339772698647)) (lf 2056413) (lf 3342661)) (node (node (lf 99516339626117) (lf 1130534358420930582) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 828744800714293270) (lf 2056363) (lf 2056363)) (lf 1990891) (lf 95667712540696)) (node (node (lf 253979) (lf 1130537659237564472) (lf 253979) (lf 253979)) (node (lf 12027736550504451858438) (lf 135255768875116) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 130307497500845) (lf 100066161770526))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 8560027915313891016712) (lf 16040452267) (lf 16040452267)) (lf 102762974726248130400632852) (lf 3195139)) (node (node (lf 3154239495) (lf 1130533258238197772) (lf 3154239495) (lf 3154239495)) (node (lf 135802505322647) (lf 8560036925811680657422) (lf 135802505322647) (lf 135802505322647)) (lf 6510321693) (lf 3277145)) (node (node (lf 84023517546404981246148614) (lf 2056400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980123837) (lf 135250937036836) (lf 16980123837) (lf 16980123837)) (lf 16443547845) (lf 1245208)) (node (node (lf 10551960982613777399822) (lf 138002669551686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166948361) (lf 1153022670682914852) (lf 48933166948361) (lf 48933166948361)) (lf 131407344877742) (lf 1294366))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 936856483759947784) (lf 12282405043) (lf 12282405043)) (lf 47834326425623) (lf 3277077)) (node (node (lf 149534520999944) (lf 1098963530759962638) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953542169) (lf 101165002326036) (lf 35737953542169) (lf 35737953542169)) (lf 16980353181) (lf 3285391)) (node (node (lf 118209782145159) (lf 1130504672546062372) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 17181376568) (lf 12819292335) (lf 12819292335)) (lf 16040911047) (lf 7822239228152575868956)) (node (node (lf 100617059360903) (lf 138005085552756) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747592) (lf 7305793449980110340134) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13724936101522781798484) (lf 116559775957036))) (node (node (node (lf 109960357789828) (lf 747682759421771784) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573477) (lf 1153049057083326472) (lf 134702322573477) (lf 134702322573477)) (lf 48934106505241) (lf 3359023)) (node (node (lf 46732801187861) (lf 1130534358286712852) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007679) (lf 108861718052886) (lf 1007679) (lf 1007679)) (lf 193520556818524) (lf 3416479)) (node (node (lf 48932092846089) (lf 137999850078246) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 1704024) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 138548935098396)) (node (node (lf 7046733833) (lf 1108016360619688046) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323589) (lf 8707908139066776682552) (lf 130306155323589) (lf 130306155323589)) (lf 135805995245751) (lf 100067638165556)))) (node (node (node (node (lf 1409392645) (lf 138550679928886) (lf 1409392645) (lf 1409392645)) (node (lf 12684992677) (lf 107761266884616) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 1071984262045827160) (lf 14430150867) (lf 14430150867)) (lf 9445872513900345000124)) (node (node (lf 112710479093899) (lf 140747891343368) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 675618015336906766) (lf 101717107957911) (lf 101717107957911)) (lf 2056415) (lf 3391821)) (node (node (lf 7822122132367603810436) (lf 1130538756467507222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 882787996242837526) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 100065759117336)) (node (node (lf 1269899) (lf 1130512371275055172) (lf 1269899) (lf 1269899)) (node (lf 117661167575174) (lf 17181868148) (lf 117661167575174) (lf 117661167575174)) (lf 1067481769849749676) (lf 109961766567966))) (node (node (node (lf 1006706695) (lf 9298113886230101524552) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 6789149491433807593480) (lf 12819226767) (lf 12819226767)) (lf 121510330671253) (lf 3326211)) (node (node (lf 25840603750411) (lf 698140415144149006) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 882783598196326414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3318163)) (node (node (lf 87421443301511) (lf 16846225512) (lf 87421443301511) (lf 87421443301511)) (node (lf 12684992669) (lf 13960003622) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 7526983236581629083676)) (node (node (lf 999903581552459918) (lf 1130531063107223622) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147973) (lf 9002902910864219226148) (lf 128106595147973) (lf 128106595147973)) (lf 7986913395) (lf 9297969755648862617644))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 936857583271591944) (lf 16308953267) (lf 16308953267)) (lf 135804116164759) (lf 3391773)) (node (node (lf 1204243) (lf 16845537300) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 127553281785876) (lf 101717107974297) (lf 101717107974297)) (lf 6510338079) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 1044925283906158628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441187619047702584) (lf 127556503011396) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959) (lf 9298023790048298139676)) (node (node (lf 126456052433063) (lf 138004547862616) (lf 126456052433063) (lf 126456052433063)) (node (lf 15772262603) (lf 8707908129171172032550) (lf 15772262603) (lf 15772262603)) (lf 134706483601589) (lf 138550008840236))) (node (node (node (lf 1006739467) (lf 882790748243132424) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 8707538819708075819020) (lf 101716973625493) (lf 101716973625493)) (lf 12691760790363645214744) (lf 3350935)) (node (node (lf 86321931657363) (lf 140754333892628) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 129752439291926) (lf 1564861) (lf 1564861)) (lf 141302345474257) (lf 3539325)) (node (node (lf 10330573028832560971784) (lf 1130537658029604902) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 117111747322053) (lf 16376266868) (lf 117111747322053) (lf 117111747322053)) (lf 1941613) (lf 94568603549726)) (node (node (lf 11745468587) (lf 76974940848136) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 8560181070686570725444) (lf 121509793800333) (lf 121509793800333)) (lf 135805928128694) (lf 9298077846437966217268))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1474612) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15771984011) (lf 81372987424776) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 1044942872669519940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072827)) (node (node (lf 13624270987) (lf 138002669043720) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 9395961868) (lf 134702322458773) (lf 134702322458773)) (lf 1007709) (lf 3522881)) (node (node (lf 117110136283283) (lf 882790749182656534) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 6125057705276382412822) (lf 1564843) (lf 1564843)) (lf 140752589652176) (lf 86871619387416)) (node (node (lf 828746454143238280) (lf 138002669436984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276964864197) (lf 15972810840) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 68726792233005) (lf 95668115193886))) (node (node (node (lf 9463472261) (lf 112163071557696) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 129751499767816) (lf 15906218125) (lf 15906218125)) (lf 1089988771796639890) (lf 17249042624)) (node (node (lf 112711552966797) (lf 1130493675819008012) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 127552879132686) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 3457359)) (node (node (lf 1237015) (lf 16845684774) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9076843001849941131286) (lf 8389107765) (lf 8389107765)) (lf 15906709733) (lf 112160387203096)) (node (node (lf 846763051944411276) (lf 1130531062973005892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964805) (lf 8560036937906308562980) (lf 48933166964805) (lf 48933166964805)) (lf 7449960495) (lf 7896161313535881281566))) (node (node (node (lf 4764917767) (lf 117661435084876) (lf 4764917767) (lf 4764917767)) (node (lf 12886327468) (lf 9076545756577952743432) (lf 12886327468) (lf 12886327468)) (lf 1098995421161226388) (lf 3375377)) (node (node (lf 86871016292486) (lf 891797947900542990) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 1071971070053826574) (lf 35737953558581) (lf 35737953558581)) (lf 16980386013) (lf 3490145)) (node (node (lf 118209782161559) (lf 16510050422) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592303) (lf 17181229094) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 6715389547731715719196)) (node (node (lf 99517413499013) (lf 1130538759688732742) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 9003074047650059616292) (lf 128107132035269) (lf 128107132035269)) (lf 16577880243) (lf 100067101294636))) (node (node (node (lf 4899151881) (lf 698139315229851656) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864341) (lf 1044949471886901256) (lf 64325255864341) (lf 64325255864341)) (lf 1108007568553951382) (lf 3408159)) (node (node (lf 12013723795) (lf 882790749048438804) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857240) (lf 7305658332095684329492) (lf 101717040857240) (lf 101717040857240)) (lf 15101321375) (lf 3309941)) (node (node (lf 48929945346069) (lf 1130504672680280102) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223011896) (lf 13288276038) (lf 175926223011896) (lf 175926223011896)) (lf 15638249700) (lf 9298077833243826683932)) (node (node (lf 2617548809) (lf 1108013062084804712) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 8560181064089500958776) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980628) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 7896107283534492270646) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 7231799291609604079624) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1504253957554880526) (lf 1044949476047650886) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 14020088513050675216444)) (node (node (lf 3020005387) (lf 1130531058946473992) (lf 3020005387) (lf 3020005387)) (node (lf 9002839869819446395028) (lf 135249326424076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827037) (lf 3227973)) (node (node (lf 99516071190661) (lf 1044920335768289302) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466523) (lf 8560036930209727168534) (lf 1466523) (lf 1466523)) (lf 1990885) (lf 94568200896536)) (node (node (lf 101165338640520) (lf 1130533261190987832) (lf 101165338640520) (lf 101165338640520)) (node (lf 1026937276964839556) (lf 134155988795496) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130307900154029) (lf 9297969747952281223198))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 6125057697579801018376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 64327403610133) (lf 141304157438144)) (node (node (lf 918828892453707914) (lf 85221547114508) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418967) (lf 6125057700878335901710) (lf 135801968418967) (lf 135801968418967)) (lf 6510321749) (lf 3424597)) (node (node (lf 47832447000599) (lf 13288824902) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 13959987236) (lf 12953559221) (lf 12953559221)) (lf 16443613413) (lf 117657945423896)) (node (node (lf 8117414155484147122316) (lf 1130537660042870852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 828752497295687716) (lf 48933166964745) (lf 48933166964745)) (lf 131407344877742) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 117661971955796) (lf 11208302727) (lf 11208302727)) (node (lf 1573036) (lf 8707691939896383438856) (lf 1573036) (lf 1573036)) (lf 65426915254343) (lf 3522833)) (node (node (lf 783713206178758790) (lf 1071941932995690510) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 1107963581578280974) (lf 35737953558553) (lf 35737953558553)) (lf 14832803997) (lf 3195235)) (node (node (lf 100615985488007) (lf 747687708499165220) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 127555697705016) (lf 12953575607) (lf 12953575607)) (lf 15638257863) (lf 94568469331996)) (node (node (lf 125356406513796) (lf 138004280246376) (lf 125356406513796) (lf 125356406513796)) (node (lf 1044949476249747652) (lf 8560118003799113007142) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68727329415221) (lf 109962706092076))) (node (node (node (lf 110511187370117) (lf 16845438984) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716973740197) (lf 8707908112678497615880) (lf 101716973740197) (lf 101716973740197)) (lf 48934106603545) (lf 3391789)) (node (node (lf 1220629) (lf 1044920335634071572) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9003056024455457079316) (lf 499755) (lf 499755)) (lf 1585320401457348696) (lf 3187075)) (node (node (lf 31337759285257) (lf 1130512369261789222) (lf 31337759285257) (lf 31337759285257)) (node (lf 17248559293) (lf 134153707094086) (lf 17248559293) (lf 17248559293)) (lf 1925227) (lf 117658213859356)) (node (node (lf 7046750217) (lf 1130537662727225452) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871749) (lf 1044949475108126776) (lf 130305886871749) (lf 130305886871749)) (lf 9298262528114529304756) (lf 138550143057966)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 90169080578056) (lf 11611234469) (lf 11611234469)) (node (lf 15034097868) (lf 9076843028238220197958) (lf 15034097868) (lf 15034097868)) (lf 141304224719037)) (node (node (lf 24740957888517) (lf 1130537656016338952) (lf 24740957888517) (lf 24740957888517)) (node (lf 65424767508519) (lf 9076689873965052117004) (lf 65424767508519) (lf 65424767508519)) (lf 1810587) (lf 3162439)) (node (node (lf 117110136348821) (lf 1098963531296833558) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 8560117995003019984918) (lf 2056347) (lf 2056347)) (lf 133056612319460) (lf 98966247473176)) (node (node (lf 1286299) (lf 1130538758749208632) (lf 1286299) (lf 1286299)) (node (lf 127008023060679) (lf 135255903092846) (lf 127008023060679) (lf 127008023060679)) (lf 139104127393965) (lf 7527136360068471586846))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 8707601867903835865096) (lf 12819226791) (lf 12819226791)) (lf 134704470319301) (lf 3219847)) (node (node (lf 3154370575) (lf 1098963530625744908) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 8781397854696597929998) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3342681)) (node (node (lf 87421443301523) (lf 1269848) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 17181212708) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 138548666662936)) (node (node (lf 855771350710796430) (lf 108862053744710) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259970569) (lf 7305793448880598712356) (lf 57729259970569) (lf 57729259970569)) (lf 7449976937) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 882780299661443080) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 3326231)) (node (node (lf 18253725708) (lf 1107970730014720014) (lf 18253725708) (lf 18253725708)) (node (lf 3825639449) (lf 107762072190996) (lf 3825639449) (lf 3825639449)) (lf 1826911) (lf 3375473)) (node (node (lf 6715326495144419672198) (lf 882795697320525860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 108864805060676) (lf 12819292319) (lf 12819292319)) (lf 16040911015) (lf 100066027552796)) (node (node (lf 127005875364007) (lf 138005219770486) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 8560181054193896308774) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13724904574675183108148) (lf 116559775957036))) (node (node (node (lf 900803497552822404) (lf 1130494775062216712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573461) (lf 81373255860236) (lf 134702322573461) (lf 134702322573461)) (lf 53332287332377) (lf 3522863)) (node (node (lf 83418980840616371656237074) (lf 1098963531162615828) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 352283) (lf 13959872534) (lf 352283) (lf 352283)) (lf 193520556818520) (lf 3441021)) (node (node (lf 10330573011789929414664) (lf 1044926383417786406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940561512800755716) (lf 15570960488) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906726059) (lf 6641602572536254922782)) (node (node (lf 7046897673) (lf 1130538762373087342) (lf 7046897673) (lf 7046897673)) (node (lf 114912724033677) (lf 1153049060304551992) (lf 114912724033677) (lf 114912724033677)) (lf 135805189939383) (lf 100067638165556)))) (node (node (node (node (lf 4630618117) (lf 1490998) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 108860778528776) (lf 11611185293) (lf 11611185293)) (node (lf 16309199059) (lf 1108013059601662040) (lf 16309199059) (lf 16309199059)) (lf 9445872513899808129212)) (node (node (lf 112711552835723) (lf 140754333794312) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669491) (lf 9076473702282449567758) (lf 135802102669491) (lf 135802102669491)) (lf 1826971) (lf 3457357)) (node (node (lf 7822230220957885309074) (lf 140754333909014) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575901) (lf 9076680872263355498518) (lf 4362575901) (lf 4362575901)) (lf 7852630117) (lf 105563317338136)) (node (node (lf 1286173) (lf 138002669535300) (lf 1286173) (lf 1286173)) (node (lf 126457260597382) (lf 17181884534) (lf 126457260597382) (lf 126457260597382)) (lf 1135037413930401964) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 117661166649416) (lf 4764803079) (lf 4764803079)) (node (lf 16040583343) (lf 936839991085285384) (lf 16040583343) (lf 16040583343)) (lf 134704470204565) (lf 3416479)) (node (node (lf 3154370575) (lf 10403037198) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 8560172033800502018062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3375457)) (node (node (lf 100615985504407) (lf 15838961772) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091053) (lf 11140792358) (lf 16980091053) (lf 16980091053)) (lf 7986815079) (lf 7822131141761518780444)) (node (node (lf 8191210140077751713934) (lf 1071965573368102982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 1044925280483475492) (lf 110514274869385) (lf 110514274869385)) (lf 16577896691) (lf 98967589650476))) (node (node (node (lf 7305658333200028598407) (lf 2064508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177462849682) (lf 891787498916200456) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 135804653068487) (lf 3473693)) (node (node (lf 1543675923) (lf 738675560972320788) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 134150351650836) (lf 106115288719513) (lf 106115288719513)) (lf 778327) (lf 3506545)) (node (node (lf 7896026205551489900678) (lf 1130531060825522212) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1441187619047702584) (lf 134153572876356) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9076870068535266164902) (lf 105563585773596)) (node (node (lf 126455515504774) (lf 130852286480472) (lf 126455515504774) (lf 126455515504774)) (node (lf 13758980235) (lf 9076843010646034153510) (lf 13758980235) (lf 13758980235)) (lf 139104664461525) (lf 1409068))) (node (node (node (lf 9597722763) (lf 1130511267736879112) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 9076473701182937939980) (lf 134702591025317) (lf 134702591025317)) (lf 12691792317210438467608) (lf 3375425)) (node (node (lf 99516071190675) (lf 10403102742) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 130851950936086) (lf 1548467) (lf 1548467)) (lf 1153045214564942032) (lf 3383707)) (node (node (lf 84122774184073) (lf 1130538757541249062) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 16510484598) (lf 125907840344261) (lf 125907840344261)) (lf 68726792478797) (lf 9297933719155262193694)) (node (node (lf 11611234443) (lf 6051171642093026263048) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9002902928456405270596) (lf 130305886822541) (lf 130305886822541)) (lf 1112522164304265398) (lf 112162266251316))))))
set_option maxRecDepth 524288 in
private def p21425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x356622f8d589ac7132c2224d6180a20e7a33dc5230862175a17dc6ff0cf60bea6afc0df02ce10b401180f89abb16fc2fc46b1805201ca34bc6970dde1ac423e444b8a9e0f141cf407782fe01da223c4470922112a35bc63b0bad195e32b867d0d6d16be28685ae8de314a4349468d894209ee24d846284e309ec138831889031a3421686f10d661202619c5711865356e11c8cae87fb0ff41f884aa9ab311642554d57828e063a6aac03f1a751b3e15682b30631186e37886cf0a11086e2cc859d0c36086a6a9c5270d2715342b3463b8c761a4a68ec54f077a34726a8c5730b39353e62283189a9b0a9c0f04d4b8aa2352629385669a8f34d42cc4d458b7e18542f34d438c9a199a6a0c01b08d534fe2a885669a7b15446594d3b8a8e113c1ca4d398446086418c4d37893610022dac5150b6934d628a85e688d7148c215837888d311a424c846a993b017464e4d33883a119a698c5bf0a6a145a697c42d06f10b062ac805107410afe15f8305058134b60138cf29a57179c12c85ea9a53003400481569a4f00240ac429380ae0e7a147c29305fe0a3a692c4c31a4713942804c7d80ba31f2690c4130be1347e1e38d1d8a56159256ac02700e2003c056415f82be2b540b88b4c82bf05bc0ba8ada82b7057c008815a9a37346c68e8b3303e22d3a68ec1f503ee2caa68dca25143607cc50b4d198062072268bc34909ba330238bc71705b21fe268ac0e10235344e2e987688be3130c28045eb8be2143c2f545a380260274625459f8b4614342cf4d11882613142054d0f8c0a12f404a8cc70b0e084c686c6f90ce31b743384d0b8c4e1412339c6890ce5342629c81d09a0f10e42554d058b7e17a2681c5bf0a6a17a2680c2a3053e0c620f1c35706b2078a67fc355057133f60708158958f02ec2d58ac699f703840904cf980fe0322679c07f0159180630386288bfb17f42898600820b04146794cf78ab6078a67ac0c903fe01fc1154507898613141c745058a0e123c2824cf3899e0d9a678c2a908c906b60cb81ac99df139c2804ced80fe02aa371c6990de21b8a675c07f018d33a6138811a99cf07fc00a46e58daa1b92672c2550631338e2ab851699c3004400980c68ddb265413188f88d5f1bb435746d98c0a1b6266fc5c90631337628b86090b8a12aa66dc54b0acd336633681c48de70d1c1af463f8de618fc66bc6c109e5335618f836099a71bbc34b4cd18a961592667c609199d086e10d8318999f17042554ccd8bc61872058c0e1023902be057800b016116ce1ab85b2998333042794ccb832a0d2c09581b2999306541a680bf0369331e19585870c21331619084b309b2330e27a8cc186c632fe36386c90d0906ee0cc81ba8c3f12f42c086d8824b134430f411f823e00340924cbd805601ee29b827f039d01e603d800900f132ee02680788c6f00dc1c44635800e18dc31a4cb981060fb4056446180b6118265bc6c30cb31bb432c446188c215641d14cb58aba077a659c2a503c110ee1e0856a886f10dc21d84aa996315440f04caf8aa2077a656c5290acd32ae265840691a7095415d46e7984e1d9404a874a8ca7107425540058a620fec1c74001800a0004329463b8c761b9a467c8d3119e12aa654c53900720e2a329c0f90ca611f2653c44d08f932962a7839e8e4710b43914ca381c60c62045c19d0115324e11b823106311ad636a86b48cd7021c063427584ea14dc2e185ee8c8b19ac27a86450d95199664986649943103c64fc6410cd132762ae839e9937156c0f04c9981c2055a64bc4130a0130be2648c2e992b0cf40864c938dfe1afa648c10102220052086c4cf0219323e2658442991b31ec27a4c8b8aba0e8a63cc19718f132262ae81e2990f13142098402990b10742244c77832e31da352c6ff0d491ba634886558daa1952369c6e90da5320e2df85e698e31314201465398e2194a640c6070c3d31fe378868c98fb15740f046a78c9a1b02320c6410d4d19be37a866e98f730f43604c6d832e31b263cc4d318ef0ccc0d6466d8d261af43364c7589a21022639c47d0d1a31c637886b29863134c6184c338a1230cc3454c6d89aa31b2637c199033a031a636c341035931ae2a985ac98d315342b2456d8a1617ea2b5c56b0a1615b2633c5130a2a16b2632c50b0a1a16b2330c6610df51b6e32086da98af0ca462b4c63861a090a630c0a30359317e1ef84aa98bb181c19f85970c4131263028c4898b7012c03a800b018d1976340864d8dea1972321c6430c9919e637a867898b302940e3822a98af13042c1861098ab0954629c1fd066e0c62628c19309820682627cc3d0d01313619c810b06cd312e0d681a906720482624c4c10c1d1b3608981908b67066409f81ba8b6314d41c640cd8b6214442d940cb8196003c06646878c8a1a1a33bc6450ced18ce31986cd0a11311e0a1818e988b0d4431346d7845e1b5c33ac6ff0ce9310e0708014837b06640de4c41883a111261fc41310811b662dc86110db230f637a86f2987706541a48363036a30e633f8c378dfe199261ac485082130ce37786cc9863065c0538c2f867a06b2330c6430cc130b60c98091034630ae06b8c298cba1bd43244c278122024c3e841ab89b613d2086c197021a06aa1b3c19703550d961b382ed06c930960c984b5063e068227cc3dd080113de27c848309ed) (ReplayFast.packedGroup 6 0x17b2759c3d707a2153c1d14eb1896a3a5a757c357027e06da756c4e9028206e2755c4e9028206ea754c357029e06da753c4b51d2e1a9c2794ea589b63a8e25a8e971d431a9c27a4e9f817206d433284f69d3b13dc06b864f8c9e1b2a74dc0a3035d3a660da82158cca13ca108c21505de084274bc3290122068a74ac3410c3939ae26a8e6a9d0f13547434e939a560a22748c10b051d28de51b8bc103de2ea2744c4d51d1139ee19c8e7a8d8f12c431f86c69d1f106c318483b885620ea746c145031d3a2e2648c4c9d13042c743c34106cd3a161a08c6d07f2049273cc4c71cf13a0e0fc86dc9d030d441244e7f866a188c7154e7d865e0b841b946f780aa076a357c6af0ded39ee08581a68cef14cc0e6422f845e19dc2084e1b8a5e386c2ce4e798c46320273bc4bd0c2139d62e284269ce7171c70e4e7189861a7a737c33306e519d633a822e9cdb14dc29986209cd70d046404e69897a1b1a733c341021939961ed83e89aa314bc6a846af8d5e10d231cc1d519fd142631c85089cc70c9c2e9860e86bf0b4c1af4e618a620e3272fc4c9185e0d9c017809b01fa005272ec55703b9396e26483669cb3186c34c4e57884203b272ac533039d394e63684d5044e3202728c41d08c9393e1ed84109c9b36542034e4b82260a32724c4150a09327e64f84109c8f139c2d94e458ab20e6a721c0f10325045e08b83669c8313246cf4e3f8932110234fc4e50a0519de33b86aa8cbf1a7c32f4e3d8ab2358233ec67d0df538ee29b81ca8df31be434f83e89c7311142208e37806e318271ac035039138ce29681ca9c63132463b4e2f899206b2716c05b073938ae1a782df06e538a604a80b7036a389e06b8e258c9619a2711c3551aee090a710c52d1c3f00ac0e646f5878a1bd2621c0531885359e2f685e704aa359a70ec0e304bd368e2188da2891b19042464e1b8a2a17b200cc019076a34ba70cc36b063132961e08ca49c0714e47014e178a5a336a6ffc0351bfd385627481bc8b87170c12f4ddd8a7200e46ee4e1383be31540f04e11806a14dc14381ce9c1f00cc1c44e0d8a7200e41c74e0b8a2a14342f64e0986da0c62703c23904913816070827d0241380e01c838c99d300dc6744d8f8066363a700c3e90d3e12326ffc52d1bfb09f40e74ca580b632926fdc52506ed37e61ee857a8ad3153c2b44df784aa0af26fac3a50ad537ce6f88d710a16073c0e6826f042e324c18c82a103b537c610e8279039137be10b8318847b08f41b4824c9bdb14dc0e74deb891e119a6f4c50b0399379e0898c409bcb14b40e64de38986110c6f0c4990a01377e2a8852d1bbb07840ef81cf18aa07326edc539039d376601683c900e9375e29c81cc9bab087c0e64dd382ce18d61ca84510d2d007606f807d003a18d26e8c04d030601c231ac6350729373e01581c89b9b013c0384dcb80a2112a6e4c02d079601d2205c10b0672134c1b34405880a124c2054395808e0e526e3c5bd08d617cc35c8690961311445844dc584aa0a226e1c55b03bd370610285169b7f0cbc1454dbd8c2e17aa6ddc43f071d36e628885989b6f12642214db598ca336a6d9c54b1a9136c62698d9e9b5f11445834dad86e2093a6d5c2810881120624086889b5315541d14da78986110a6d2c4c50801368e29183789b430bf41614d9f86660d9a6cec353036d366e12b80ec9b33013c03a4d9784b603b26cac49b0a0135b602786fe9a1f139c0dc4ce9887e16c2666c05107391bd602886f4998f0f7c0454c618a620e2a62bcc671ae9312e1ab8c2d89ce06f237fc23b0aae077a1d0c55d07411bd62a783a0843714bc10d461f8c0a187a377c19718951bae1948c2c8b6b154c2da46dd8656343a36ac02700e11b4602580708d93038c67446c78c0a331a0d0c6071999064e0c981a0836b06540da46bd89a63182309c6050c25068e0c981a2836706540d941b1832a06c235dc60518ad183e302860e8c2318143084689876635b2331c6890cc5193e344864e8d531b2436346a18d921aa233ec6c90d4118f633e863c8c731af431c469f8dba1a7a325c6dd0c951a7637a869c8c631bfc31846b98daa1baa003c6ef000d14263688508891b1aec24646318d721232003c631000d18e631c80068c7b18f40034d938aaa0e6a6aac3af1aa9049630381249b23138c6644cb380b232ca617c197185d03b60cd80ec8b9718242e541a7832e069a0d4c197035106be0cb81ae8af7182c2bd461d8c0e18720dcc199037106fe0cc81be836f06640db46218c0e1882624c32d18910ade02c82b69a7b016469e4d5b80aa356a644c05d191131762688c5c9b1f0fdc1c54d8d861a0c1c15d4d8b883a118a6c4c1370029361e02883a29adb008c6b64d858aaa0e7a6c1c5730b3136061268c53049d35fe026807098ab0d5462a4d7d809e35326bdc37105d535e624884629aef0a6c18c4d758aa617e264dc04d02ba0034038465780e2002c06442b7856e326a31ac6350d3104d632b8134854f0a9c6b9c55b03b935c60f081df0536324a2d1c4d30b4535be36086ad8dea1ab26b6c51d1a5d35ae32e835c999f333c25580e9084d35a6113824e991701746454d0781ca12aa2dac5b50bf110f621e8d069acf0cec18c4cf780b20adc67b4d458a5e35121cac451072935961528c7c9a9b156c6a645758aea12aa358c1850d61)) (q (ReplayFast.packedGroup 6 0x394a44ec3251c85008e0118d2e90c30ca4430463d865a18f244cc0251bf5225629b8ec0911b12e47314889876a3502440c0231b45045e267811690fb0d4c61646bd832e1af213bc3330219038e13b80e28ad314d42b448798072375a43ac3351cf121c626a8e94874301741d0486b80723422433c3531d55219625884f490c312fc75f481b89ce140a3f1c4bf06c2197475f47a7835a3ae4056472389763a5a1fdc4bf07f51ba619e8e5e8dcb136425a84f28d6f06d471280d88d2b0ce4086467b88e613da328c13f06ae0ae231ec4c1034518ee2278a9c8bab00dc21e8e60824b165c09243fb8126068a1f7c3ef07f612aa2e1c4e3194206c20f1c55d074613a40f181ba8adf10bc13480f881c7038c2e14569806e36ea2a4c12d025e1e4a29fc5550b59119e2978d468553228c06888be845305c43914157991a1842098c3f5195100f60188228802f24fc00b803c80fb0dc4313401780fa352c00b80cf9242079c49240179aa6005c2d28d4b044219dc0048313061231bc76f40179b66352c03e852712f6242c4ef89f503ce07ac33b8221018a26444798017039626ac7608261076a27c431d8ecc80fb149c69f804700fa21ac43a88890a4e127c184830f094a1a4c23382c311320a64229881a80fb011c03e80cf125200d433b40cf8a4e066c24f84a503321a4c0c080cf1b5600240ac8ed908c501f603e80cf808e15ac1e38884818b00e433b407d808e125c252844310fa01f402385270ace144c2f38615113901f603e80471112219c216802310ea149c44a852308d61a2c34886e50d2622642a485bd0cf6175431982690c1a15bc47f887080fb011c44483a5074e15a4440403d927e011c0cd819910f203140e085330cee088401a8ec10012005c0e58261007a01f4762888d1112219c44a851d076634bc21686910caa1ad43728d5f0cf621ac2de88990552055c0b08163194d01f649d81ef124900f649f80c50a6608840e5826110f23b0433b8039006a005c00480310382011c24f84a51186033c6a684670ca204c401e88cd119622ec46a88c5134201f46a04131921e241c46c890d1236245c28e8019085a16f435b403d807a0344457403d807a114c4f389b111f6147400c807d8dd2357a01ec03d01a222e201ec03d088e06643f188ef11ee239c45089a10a7e35042158dc700fa1a543d381310c791f8e06888b1116e22b44d08d410c7716f431d4651802e3b14444886710c221ac4328d5f01be01f40208007800e1942062c0c5008e21b2062c04711c622a4062800900aa230406887e31161031602388e31152065c06288c101a222c44e6822707f202ba461c19b093e12940cc8059056e0a946b2846302c122a60fa892090f3011c454887911ae244a43cc87911b62232454c04711be19dc11080311c0e21b446188a901a222c2454c1f701a222a246fc8df111a21d40f68878918723340fb88c2925324a4438887503ca21e23f1c197033a1f8a485c97b03ce2582471c90b11c6223231dc63b0cf5230646681f5118123fe110859a91bf237c47f4929925207c40f5894e925325940f389529227262c0fa895291af07dc46b490b921625dc0f3895c921707bc0fa894e91ff262c0f7896491c721d40f4887091bf07dc0f5897691b707cc0fb887091af22340f8895c918f051c0c540c5833a066411c80c4917b05fc03847e3844e02a2114c53304520732023c7e3008e352c4924047808e24a40f288bc8fc7011c494893b03e622f2023c49f094a237c0b1818503061f8c4638d4d1da2119c6a588d70742266c47f892f126e236c4968947008e3b2a463c7e311be231c2b588d780de3b1a3f1c8df030601b4025804f00a21f8c463c8e3117b255c49047e3893e1294232831306120c3c2938db318d2090c16188bd124a235c46389c5137e26dc116829908a61f8a46bc943081a232c46b84510532206a45ec8bd1216103448948df92ae237c0cd819911fe01340ac815705520a94490893311c5255e0158676926715ac24f84a5078a118a2b4c5270ad1237e46f8079005200b44ab83c31265255e24f84a5024e119424b8443125e24dc4968ee111b5237e46f893291c724940f4893a91bf3b2403c8071079a0f0c0278dab11c619dc25284970886127c093846511be255c4ac8ee112b607a44ec4959937607a44ac495792ae07a44d248df91de07a446f4677844219da471c4a5092e110c24f812708ca25cc4b6896911c63b86228842d02ce1ca276fc24304913b7601380aa9db709040654ed98a9e159a067c239019d3b3e0cd819d1d9d3b5e13e8444819f06740cc8055019d3b56260832d0c213b4e61c836093430edc1dc89a0996b017465a46718ce21a0a4cdc99b1da60ea41d989b69337266c4d283ad13413b4e76989ba9d9314c401683c91d913b4e1d389d89da3066c0ce802d00293b3e01580149d9b26ac47989911b463b044f848f392c226446ff88f29d9710b434b4dab8336065c24b84a5023a36ac08d4ec987ea0e2a763c19b033a0052762cec5007200b44384ec590fa00ac4ab4e9989ba3a62761c12d03610686266833b03411a5e22786971a7537762ae805d1bb93b0613f81ca9d7f02640d14ebd8a6214bc2204ebb896a390a75ccc6d005e3a1a0a8c14b02a2005275bc4b11cc93ad62ed85e10a2d054e1ab84e902a606ea2f6c5130a16) (q (ReplayFast.packedGroup 6 0xd247aec4f50cca06d23c9c2cd0f253d6e1a68e989eb311b441447258e5e11c43924ee7851a16fc4b9cee712e53d5e2398477109d26c64d88364921f003c4874d5180220024091487190e2354473541d58286075415f4f559a3238d40d34f53855a324a2f4c5370bd1133e26781ac9e97028408481a69ddf0abc7a540c780963bbc0634ef180163bc27a8c00b0012031a7a7c02b00e1242e48584aa9e9b07945974f4b81ce171c12f4f459d0e03f47a28eae830f076c47d8059030d3d2629785ee9e8f134c0848f468de70c84163888d189e1bca4a7c33d129d262e0f48a6685930b244c5426d9d020dca109c08d18d907ee18d826c811f07ec04782129e8f028c0d44f459d7225727a1c3210c21199e33380ef1e8533762ac8cdc9237126c48d4f438cf209b27a0ce871d7204826c1cc651b05049619f81249e7f0cfc18c4f378996102479b84069e7b14cc2cc4f3b813e08aa79cc0130022032279bc37d08313a561968e949e6b00bc08d4f338b92109412f426b81de09aa798ceab0bf93cbe009800d0155197618f865c9ad712ec330888c913b0b546b5889c914702e44514f2d8a9e145a628c5ab082128f61968c508ca33abc09f8a3d0ca13cae29681ce9b1b08c46c64f298a52159c28985e898a3193461e8c5104ce312225dc325097603d40c94f278052046a74ace950cc22302461c34b11853c9628585e89e4704dc12f4f2181ce097a6edc0391bb53c7e29485e89e3b003400880709e370f0c2324ec19d822d3a78cc41715093c5e0b081889e2b0c741074f138aae16b2788c00902393c3e19d8ee50c4102c60588ef89e1b003c00480ac9e170cec2f184cd0c41323e1c28119191d3c26265840909421122783cef900560a2244cc3a5113129260f68a489e0b0e5c1ea4f0384060274663435d868a0d72780c52d0a520a3a77fce21051d3b0e27180b91d85184e2c186129dfb107477dc37d191d17fe2ad85fe9df30a2477381cc99d7012c675459b8a66166a77bc41d1deb132c1be8440829f14442cd4149829e052400a4ef3869623da490c609124128662ab81e08ca7132c3294a17944a28640f48a169de300240644eef801601c2776c6d5004e003c054411589a60ce408a4eeb8c9a3a5a774c5bf0ada179a4a1c425095522b618e83628b47045c19c819709a6102c35e85a3128622b2773c2890a6e0a32309c32b0426343430948cb84aa232a772c28b0a66256a771c08d18f13b8624d846481a738940694edf805204726fdc3530379290e2658400947b37ec15e4a2f947a28bc0f98a429db3128c24a84429b8f371c50d8b3903de2d3a766c0bb01ad3b2e31681a096fb2dd45be842b16b130a661480da9acb1b540138d649d8b135463682270c413b0e1a586b69d8307a459c4ebf828618e274fc35306e50aa6154886c9b8315346e085fa9d37126c04d808a9d2b0cb41fd4e79865a314273bc64b01720362731c2550571397e0dd80530379394e03886d50052069a721ccf9036d354e6a98a489c5326644f58e2783ee227a6fdc55b00aa077a6bfcd291afd375e21384aa9bab37540f881eb1651375650c81e5142d371e6e381ed03d628926e3cb4103ee28624c0c89f03d626025c2cb85170e16dc5c14dc18a1e159a6ddc2730631195e02586569b572f4c52481f11755368e0f98b289b1301340ae4d87809e370a6b9c04f03c1359600780aa9abf10bc307429184a20a42644cd731912076c02c84689aa728ec0f48a749a9b02e427186b69a8f0c8430746018c0225326a0c67f06c934be0a0818a9a13044c1474ca785ba231a650c57d0425323647b80b91c4d197632e83fa91e7178c4794c2b812630aa61cc0b718752a76183822a93eb0c7c1fd49f1892211924f3c04b00a606224efcc37069223da4ecc32111a92716101831881f705141cc846881ef03ec00180f6937f124425084089377198431e49b7895a31324d8c64301b126ae09e8d88934b012c03a494f814e253a4d0c1910316266e026807492f71304196897b03252576061895c932339a433e88da822b045474d48d7816e0d3446b498b83a62ce24bdc661189125de02c81de92e7179c146496d8206045400a465d8cba0d8a4b4c28f10f2111a4b2cc390369236e25e858711b5246e1ef891a8b5f142c2d74961861a0c04145495d818200524adc28b051a256601a81cc92a7095c00a48bf8656130445f86610c21253e26981ae9287040c00a46438c861a1249fc203048524a61b38929035924ce6e08318925f00c46f24929805e02b2492c65d06c9248612c8318917322e414842018632080428b491b837606f402980c8922f0cdc1378dee922700cc1c7490f80260572486c4d317020fe40d6490b8b8a145a483c417170123fe1eb8d87079d23ee02781da91ef02e427181b491e70df422348ef84de0c62473c4e10db9236e04a8e649163161c45848d9840237e246bc4e10369235627186dd817230ea179c3211cd21b7437e82f3119b1a1c1b148cb86ae0c62462c0311ba9045e19c8116918704cc27081b29183160473b48bf89823a5a35dc6bb0982198474b48bb85b20d9245cc30d045522de11581fd049922c604a8212915f042c19c81ae915b0ce41b3456f869a38a2010c0210add08a61da82289153136c74f4481876612022d1c00b0b45078e02e81e29147138476148a1867e) (ReplayFast.packedGroup 6 0x26cc4b585bd0532151a428c451093a0e442518463109d200e3038859109e174c215842f100609f4474446b89461254220885108d5260e24e83910946118c4cb8fd3130511ae49c849d0722128c23184950882166c6b6846b0b6e27dc7e989ac90a3128c1c8849d12720adc2328d7d13723b5c7898fc908562142789c5410b6e3c4c2158d6d13593c4e72c892a9daf0adc48885b71ada2452428c45110a124462cd89109cb305b431a4dfd805609f40c28f1d024137d629b8df493f725ac0f6898293f3087c20449ed8c163c4a4eec0351bf9268e61f862491eb263c0fb88908e5307bc4be401b8a5a166c2b3854d1bea006c235c4a3092a110424e839108c627bc4d489dd1fa62e5200dc4a3092a14b46fa84411f82166c66d85670a9a006c29e8ed70ae211ac4d789a31366147c6aa85bd1cb111ae2968d3f0c0e11ac4f189750c4e0dc40f5898888d714b42b3854d1a7e1ca44be846b1bfe07ac4ca47298c0e10ac422858110ad11ae24e83910946118c030860713f227ec47c844f0c4e10b40b8872906e2064200dc9b9135a27844f689f7003614846aa869918fe11ac01189f31c2223d27e0cfc11fab0f342b54fc18a5a0e4424e8495094621fc7e088970ace1534220888b08c6226c7e9c42b1f9f113c4274fc18a5a37d630486071c223b642f349b99bea26e276bc4a7092a166c49784089ac7181c3124401894e1254201803d080126e649e8d63137224c41d8886e9373358c0158ed71e56376c7e089b913793f066b18ed71bb600ac7958fc1075224f27e0c9b9134d3b5e6b18fc11dae37d44de4ed79f9e358c027896f03da3b5a7e0cfcf009e3f4c1d68ed703da25d276bcd63074a125425189b91f82380c65e8ed69fa737d449e4fcf80560e9403a4d63874a358c5268fd29ac73f547968fcf134e14e47c88979074a380c6548ddb1fae358c4f24fd784fe3f5a6b1c4a30b9a358c13e8fd783d626327eacfcf0772268c7de855513c216dc06289dc9fa73f3c43f8fbd0aaa224c7968fc3111d3f3e7e783b7074a0ecc526888a9fa3166c4484fcf9e5a3f3c44783a514993cb62968f2c9f9f0ed44ed4f918c1618247c84fcd912e110441d4fcb8c12156c2fc4e05806a38122f4c6090c0e09fc2f44f2d8c1618247964fc98b3626a27e3c17512710dde1f383769f8b25042cdc60b0c0e166a29fc60b0a7d3f0e30586070b6e22442cdc2210b353f064c483ad130926e64dc83a9075a268a4dcc9b907662672024c9850092259a7dfc50b0bf13ef630586090a72145a7ddc51d0a3626ba7d4ce0308263832620c335188129062618fa88be7013c52041a78666069a2a3c44f0a8e17ca7dcc2731c393ede29682210395091e1b882469653285c0fa81ef16513ed61a484dd19853ece195858302ad3d7e05c8f5e9b57139c1a981ba86f714941bd4077809a00a403b4a3b9b5607ac0f28a3a9f630f742034faf809601ca59cc21f10f124be10f892e96572cac59c81e71435071601281c49f5b079451f4cd989ca39421bdccd906f53c460088f109f570cbc7c383729f53110424c85029d7b04ac1a582149883188c30e4599898631022bacebd0b32182c2ba4e4b84aa0b747254fa78b721b6c362439b8a9e0e6a6fcc58b1bf1327e05f8c9e8d5f22342e986ae9f4b0c940c94fa380aa32ba7d0c68706c93b1619f8ec491e7044c4794f9f8986206a75dc5291a7d010e1928eba803b010c00e41578966055a3f2c347068a1f927cec28b19d20a227cdc32b0c1d3e6619481a29f2f14d41c74f5b816e3d6a7cac05919f933561a48cd49f27003c00480a8946b28d427a4f918aba145a3e7c70f08f61f3a7c7c735122711ec42043ff87fe244a7c6c2b708c53e2e0fa81e717b1081e103857a917322e41c44a578756295a7c0c31f1985295e52b8f8114d13e2619d86209f0f0c1417e828a9f0b13dc65f83649f07004c00680ac9eff13543104c07810a0c6212bc00d04ae041c77c4c03876e300a465c199119525b64b6836687573dfc60383ab18213e061d48a5e9eff0ec41db8bfa9efb3a9c39d4f7b828e398a69acca9070e18dc29a828e8f4f1354636807f0f4d16862978d350b413de6294852d051520ae25984af10553dde3af8093104d1d8e25a84b1095e1d8a45cc03911713dd63d4846d0f5d1f8e19487e29ee7216c23688549ee30cec75a86209baf095c18882591bad3dbe22184450bca0e2a7b6c34519813dae04987389ed3137432281b09ecf14cc70f4f65896612d425887668e4b1c94239847b107d3b067608b2a84030cdc1004f578bba11123b5c4b3096a12bc3b54e93904a1f24430875a981b303460c83b114c92f3e2b4828a976314c41c349138a62244a5d3c3371d251e4e3c987988e9b0c7c18e83210e992e865518a8501a22882526c051148300ac03a4a358cca06ca10ac4dd042a06ca39ec09501221cf24b2c34912c928c601589a491df09e44774a2f946a290451881e903ea28ba520ca3503ee07b45174a31946207bc5d04a35946a29040f281f1145d29065e781e7149928d65d88ba703d628d2519cf57146607a40fa8a40946728cc0f78ba49eaf2efc53481e717b522e619b8033006e22e2395cf570e5e11b43954f599eb220ba7b1c25701fe03b24a9c9530631313e62783649d23144c28585e69a5734ac7484f618e0e11dc3d44f5f89ba)))) (q (q (ReplayFast.packedGroup 6 0x4cc3ce403f8002063400d80391372127401f83c9045a01d4701804d1ca2358c41f89c908a2247a01fc0230002006c7de8d6313d615444c04023831a006c6ed813104fe38447de89b911ca00fc43d802302e22634796854d0aa20f1c2f789970092380c2148696807f063400d8ddb026209fc7de853d007226e41e48079149a01d47018163130a013421486351209008e00d8ddb026209fc29c887b004626147c8851e804704c4708801b1bb609fc472887b031a05c429c89b90c16182401f8023132e1a5c2148e0d03de0fd44b388f519c60a5a011c1310036376c13f85431f7900060c6801b1bb604c413f8e111f7a26e47d48429187e32a41e483c70776008c00088e5131e263443d898502e200fc34b8519132d00062148261051a07dc43488831122000414c889a851b23c444789bd02e600fc34b89e90ab60a320c6c9b9031a30fc098801b1bb609fc4c48ca907920f1c2a5418d803606344dc846b082d152e44581f713b511ae1be8840831b006c6ed813104fe384430483030c0e0c444b94131803614e424a8607094604c44ee84451f52063431289e2831b006c098853913ba125425184451f52380c1e483c71c1a0fd449e818d0c0e189444f418d8c1618240c689ef03de25f4671846a831b06341b8894c831b181c31588fd085e2152098c01b0262380c7d483c7031a181c31289ea831b006c0988e03079214e43058609031a21ec0f6887719c61ae214cc5530b6e224a0c6c01b02623ea40fb86070c4a2662098c01b1f7a376c13089b9085204c41e483c70776063443d898d131226544c2851b007e0a644cb85438ab6147e0f789668a33154c14bc5b71325063600d8131078e0f247de818d0ab60a5c0fb81ed10ed0a5e00d8fbd0ab6223c146c1eb12f1063600d813107760f1c1e48ddb06060c441468113031a1274251846313b6223c4de89e902ea113c397418d803604c41be83bb079210a40fb849d0946118c00d8fbd0a7a376c13086071fa2225c44d888b110614642de844f0bae211c42c818d0dc104c600d8ddb06060c4414681131372181c65480790262268c71441318036376c1818311051a044c098807908523ef429e89b91e5a152c2a6829710f626144c789891326265c2b88d550d32265428f85bd0c350a5e188830b0a9a154415d8543093a128c23188771136220c4458297089e203a2a1c5510a9a17bc0f5803f12ea25fc0ba8696880327044fb844f13c10a662de8d3b0dc6175a116c01b077e293200dc01b053210042a1822d137a0ddc447422d8a5a3cb444183cd19a208b44e0454388023f1400d89b90a8626744de85210a5a166c6ff85e911d6270c440868b0ace14f42a5854d1382271c2b885bd0c65166e00d89850b3614b4301c60b0c12145a2f7c9850b3715440f5896e8a8710042a145478c0e01f22a1cf2d1279100620082990a86151a2bfc04d1179151e00d893106ee14fc44945438802006c2a189c1003627b40f7896e8a87100429f8944880316dc7e2422d805616944dc8315093a0c2c2f989a500ea25bc4648243009a08b40df80b90f050dde1e18a4c8533100414c802313a10a6600d89b51e5a273c2a38377130e006c4da8f2d0532273a1bbc01b136a3cb44e7837712e201742db86ff13a50dde00d89b506ee27542a1899e8a8f16dc4e945438a863cb44e785b718ca274a2a1cf2d139e150c28e89b90c16129c3048317093a125466e89dd0a2e275c47685550b7a220461989d286ef006c4da8f2d139e14dc7c885e912e207b44c3429983ee07b44438d6d12e108a62c085830fa106362bf86328037006c49a40238c16181c79e401f803e0dda00dc93900360e444dc86090c0e008c1e98299134e223c01f85470a6e384476c88f10bde08a40b8842d04fe063434b898d13d207ac15b89788a8f006c14c89a7004624e41c883d31372125425184411076279214cc023053221fc0f7896b13da166c4d685b713510a6614c80230c12181c2a386030a6e384413f8ed90bdd180e2cd893909461254220801b0722008c1e989b90c0620ec4f746039272128c24a84410036008c1c883d30c061f3439488968f9b26e425384950c0e10ac41e85830b021f344fc88388c0724e400d839107a627b430146b99f86224a301c4a3092a110423589b91075151e43d859b03de23d44b385b713da264a14cc01b12720e4401183d31372129c24a81f710fe3f442cd82990a6e38444628ed910d21024431842d07ce20e214cc87f07220f4c24a84a31f99008e6fa8022800305cc22780010d2d008e00d893d1272128c24a8441005626e42a08fbb053226bc01183951232374414c8546804726e434c8c7f004623e46fe8547932a07b44be859b1ada27bc235c5b713e50a6649c84a3092a11041c8849d08d60a642a3812708a211944018939137215042518391093a049c232860906160c4415c86030aa61ae40f689930b6e166c4c746b992ce25ac2158e588a8f0a642358547124e07b4495469b920607b448245478c16151c48885b718d624522a3c02b1ba10a6623589390946125422082990a8e10ac217890911d227ec0c18e048a8f11ac14c849d072224e42518463092a110401585471f9e374448e4547893a0e442518463092a11044c1884f03da113c4bf42999272128c2a08495088226e41ca869b0d720a6421588508533) (q (ReplayFast.packedGroup 6 0x1544f0490d83d62d12377c3f31722079c4f18b4487e71bbc00e83f311e22e2c0f78b4513de2dc42a083a50a7224344ee8e0d00b22d4c2148e5916050fce5bf83f30ddf07d459a43f387e60fdc478837f06fa07bc5a28061003a00dc48689dd002201640c786ef0239243600e8037128e07dc0fa8b53121a2cd24f7c9ef11e127ce1fb841491e300744788b5313da2cd40fa81e914560a645a249ed8a722772478c1f703da28ac5a2802d1b3100764eb8b91128e007451589ed16e227cc59a88f103de2d124f9c9d7172200740fa8a2a93df0eec5bf49ed803a28ac4eb8b9113da07dc5a949ed93ae2e442a08ae11716007451583b9128e07d459a803900f62e6c2178dd303de2c0c5a280591219007600e8b3513ae2e440f48b451ada2e5c2db8b7f1d922e521bbcc9d168900765c589d7172200741d68376803b2e2c00e837796e20ddc5bf401d96fe275c5c885410a722314547802d15c20f244d280751556013400e8b0293d70f245bf429387760a4a4f2c40d172d278e2a88d1f16fd2786555892f01a22a3a4ebcb7f078e15aa11ec94703d62d4c11e89168d330efc03a46358b6e2e5a152cb8b074a2d844eb8b71003e2d146b68b97054a2d4c0f98b3512ae16dc5ca42a59ada2e5c2a0863500522b84344868b19a60e542068b03155608e415246359b9a37440b18185160618d42168ae0803f15040f481ed166a2d4c0158957197a37445ca8b9b160610ac1ca86350d32059c63f8ae1003e09f4547821f1b9d275e1e18b7e93ab104c52149d386823dfa4e8c2df0bf9273e006800902b927261958c4f0c21249602186a7124923c60008ddc91370004478461b875e186a2b7c4dd0add15fe014857e8a4b0d3c44d429786760a5a0e2c525038923662c788d890e70004439495f8002257a453c001114d22e65d888b892db0ce44b6494f861e375a458c32b1161245e0008916921b00046f948ef800223ba466c34118ba165c053894f1c2222da355c341121a39aa241c421088508be1a38483090a104411786ab05de233241fc83f09e5271e12d813919fd270e3038f3e8a3f024c28f49c19862092a4ddc3451373136c661464589ba19144ce46eb81761baa4dac4b51f0126ce19283fa935f30ac4fa49ad88da08524d4c371168d127e24b849e90ef07a443b49a78be2130c71f49a389ba332a4cfc4b31a8d23e623b88f8835f13540d7499d89ba33224ccc3c9088d26562628e4c93272ca450b8b4103ce2cca4c7c0b901ad261e0ca84e3130d263620984fe930f0f6c700489d864a22724c1c4130a0926063168c8092ff0344516496592ca0d924bec16d144520f641e8b3c92f7178c6f3474f812a024c3a74975882e10641e3840892e3186c52940ab801e0024055496f9da606ca4b5c359185908161028df892cf04b4239821492c70d6448e49558a52320a4a8c64f01b124d623984f292470ccc2648e2f12460d9a498c4d911f1249623986e4924736ac488887c8c7f12bc31f888c923f11b420d84f11ade10d2321c64301b524762738c2d188606ea48ccc9f1b210a9615288fa922b01bc0368014922301fc0178c4292130a3c43c8f08920b249474b4903898e139c1a083671c5e3ae461681bb00fe310a47ec057073915ce2b985550a2d23e625784f28b8702e41ed85c291eb13946c545578aae08ec28c81dc806700cc1ff838f0a6a1882478c0351bbd1abe25c86ae91cb00b41c442bd9b860af40ed46ed8dda151c13481f312552386163835c8ffb38f423247bd8bd6340c22147b98f7a160c2c087b88f7b1ff42c287bc8ddb15ac49e42698002248a133c00104d225544b1826711c109a6376826504d22392476c00103de07d44a845478a8e2532475c0291b3108460e1821091d30034693450988ae2d9a012c525004a14221afc31b06bd0d5e1ab813f05ba37da454c3491151220e5bd888316c90d8618d82d506c123261908d16917b18b45c6489f80ca036244bc34f112d226e16d88d2912f0b6c6fb46b780ca1ada449cd5303ce07d45f0480390062cda448cb8716ce1034552488b9dd61b02443c63f0519220e2068aa2901f203c021487f869222b243dc34706c521a67d384f690b304b45824851896a0c7c7da48478966211a427c2551df1211e1908fb4907f32fc1b046eb896a1baa41ec1e7165d20ee01f8ada835f0d040d7483984aa0b6c1a782b8901f1a9c27b4803945a079c5a347d197122d341328b308f9b375459547838d8230f4446449f893e140a154cc6f05511cbe27284628e53012457c46e389ca1192370c3531c291ae627386b18992140a34dc3591d551a5e24783668cc3115c53d43ab87560ebc1dc83b517f9186e1d383ad14b10dee012837a8bdf0ecc53045e989ba0d2c51a45438a8639e22ebc2dd1ef516f61ac81ba8b37193400d454b89b613ca2a1c6611da914f62e680ef12f5147e4dd8ed48a330a846bb446b8a1614442ce4299809e1ac214bc5e31c950a36195858309661842116ce471e61063629786151a0904c601685b0803f148400f404980922bd42298b70809311442278b02807f00fc56b842b15bd00fe217842d16bd008e2638c408003000449a401b8d8206aa000c01b007e008c0008d631c4d006e01f801b1bb604c413f8039137212741858311079228c42f98a4d00ea380c0268e5105721a6c0df883f1022) (ReplayFast.packedGroup 6 0x1e32518c13b002928ae00a89151d19285e3458e1a80430c640718e1d13a6143c01049fb80220024090417d996e05f24fcc72b16e927de209837d07a1259605c89648427084c646490386b2240a355c62d0d5527be20b89eb8c5a2e024f2c4db0176278e2d58e4e8bff1b3c2e385fe93c331ec0d549d786b207f419e896300aa1a444ae89ab1d3606f202ac13701fa01524e4c32503451a9e35389f49367131427d84130b392636026816092ff00b40c849778d22126407e8d9692c70cf47a540a3814631e24a4c6c50c96263a4a3c4d318f23d1c6cf809d01fa26ac348492f83561994779490d896613d463d8e6891ff376c20446d783ee292210ec217043a0c6230fc10b0315028608480a1034d162e264858a80cf019c06c42ef817616ac17743e98b020fa2177c5810c3e16e417782ed0dad23c61e3844091d705ac582489b879e156447f46ef89660b64377432b92ba3c0a117c5ab045d091e36086cb147a3e820a4c32b048d041663c86bd020a02740a48690912f0f6420848958d8a019473b4893816e0d3435b465184aa1942444c6f703b601646ce4881912e3e54292480186b225ac0dd813712b91e9e74380fd18da3ae4348809d135507760e48e3b03b91c461c08eb28e1710bc6244705863e04cc270896e8d6b0d4c27486b50dc11bfe2298c00837f13a40a881be8147027405180148df714a429389d28ddf160c4e446d384c62d32363c4e90dc20d4c6368e870d6b24440dd469789b61b1a081c4250296040c6cd440f89b6103a348c35912ba06da347c5cd18b91a2e74285048ceb188c092465587ba145a31ac4c70c46140a319c4e51a65173e6488015070a110a2ddc5e318b9167637684aa8b170cf4617809b06ce02844b14589898e189a2b8c623098e206a2abc4c5131915162628c968a83173477b417d80ca0b5c0be4533865e3392117c0bb068e136c1178cc303560bbc33a86be8a432fdc53a81eb17c1145635389b2899f162c28b448988ee223435786fb09121aa447c447d9faa288a233c3f51761112e26e87ac888f0d1c66143f38c5e2e021f3c3410f4d0e86229844f16210e56101808a8237005408d81210136133a1bbc0351e550ac60fe8242854b0c1463142a196da113c5c3429b96222c642278b1485331324691427f946e09fc5ee81e714dd09fe0fa81e9148909e651d8bd3176a079c528426f9126354c5d581ef1789091e25985830db108f625981aa84131a1435481aa83bf2ab44bf8a9083bb21e401a8446839731f47c6416f89a2188207bc2b105560c6200fc0150406339c6f481de803b016c1d1401980322e4400e8b61003e0ecc5c540558d2e06ea00fc055172a03dc00f8a2a81ef05bc5a280191722251c4a481f703ea2d4c07b8b34803f007c00c8b91003a0a920b7c019172207bc0f48a2b12ae2cd202ac01f003a00645c88055168a07bc0b74055803e007400c8b9100aa2cd40fa816f854a28aa02ac0191722015437f863480ab00645c889471292003c0048055009e01745558a2b16e207dc5a98df102de085c2ab89e482df37c40e481cd04de142c2868c9303ba082428c401f803e28ac4a4894700322e440fb8b5303de2d140fa8b3501ee2e542db8b9f172e1bfc11d8e5d0012091c14d82a11be237ba07bc533044219dc0e5800b001209e41378d7119261444104851903b502fe30a8466803f2e2c00f8b4500322e4407b8b3503e62d4c14c8ae1017e2dc42a0801d16c21a243458cd3072a2c0c0c18cba81ef007c2f98b44817f0ddc00fc0bf166a00645c8801d16c229345b8801f171502fe00c81e91721008628a859c803300645158fd516fd006600e8b61017e00845a2801903ce385c59a401980422d140b78b53003237fc0f38b34803305bc5a98b9707422e542b8801d16c214840108b450a8a2e2c570801903ce1a2c3478b350c661b4c49785bb151e0f9c07b8b9b04fe225478f820b0c1a162207bc021168a2e2c00e8b6107422e542908ae100321a2c0f38b35125e2a3c1f386910caa1a3c3698b970ae21514319842d0b9a111c07b8e33041616242e7880081ef24bc5478021168a00745b08b8b02e20344555842d02de2d4c130823d01ed0e865c5816f16a600845a2801d16c2079c59a8dff007a3edc1108ae1151e098413f842d02e22e6c22388810d22195407bc0f701221c2c170824e82df008448640bf876a2e2a010c3a11456112c59a802103e22d4a010c44b166a05bc1d08a2b017e2b8469e83f31d762c0c3488b8b1736037c32a802088970e845158d5b13c105be1d08a2b017e2b840b7816516a634f458143a19ab62aac02783a108962dc21d0c40d1ada2e5a05fcb7f017e154423e8a2b07420f0435a8b8a87432e2c23e8a2b017e11341d085510d6b012469e897711362d4a23ec0bf089a0f3437a8b8b00ee012205fc0bf16fe11f451583cd053111f600e8b611a7a2c0c1f986910d6a3aec5c58b9b076a05ac215847c87e700745b08ebb171622245cd40bf8ad602fc5b883c116fd02fe1f98a2b16a615441c886ef1f4632bc4bb81dd15562c0c7548169031e11a438880bf0e091bbe6ad86ef1555226e4a3894903e22cd401a8de51e5608dc1398c528ddf103411d8b9687e723ac1e68b7e803b00744eb8b90803b007451589eb11e1007600e83f317221bbc59a8dff16a6251c0f58b451136))) (q (ReplayFast.packedGroup 6 0x122a4eac0bb1d3925d638684770fa925ce04a8f6a8af315e41f1496f8b0216143bf47c58b0216143e24931820e046400a491f9b221d1248bc5ab16f515e62bc83188e0b0d2c38243e9897a0fa2389c4d90e251c6614187188c3f0b8430f48ad88da24c2299c34f0a6520fe1be89d48f0f0d243c3483d809e216a025c04b0da91c4e257891e8df30d244b746f7868e0d243c446f1896a0c7c41f46c98b023d0a245c90d1cd2161c24586f8889311dc3b441b9868e22b20a8c15103710b9e2c087e0840f0f8410341d1809e092a018c1d1006a00c40d7427b8bc611220edc37113dd068e016838e809f068c12281db0196013c5818aac83b7076c0d188670cae1b820edc1a3009e09ec19881db10ce032c17381df031e087c11380a515550b9e16f81df1912087c40141db83b6068c027827b05ce032c3648a2d03be2d540f8821f166d1b2609283691862252c0ef894d014a34e43648efd0ed61c4c5c642e78346013c19883530dc20dcc1a9819902a61bdc173891710051a3605b8aa283b713b420c81da88132d14234427b89da105c0edc04f1701055641e8a2080e3060c0c0803b1461013e0d182450346013c0388b2309da189443380cb082e102462e837102aa063c0c583c300da38442348dc30ba9055620b8147028a04ec6448a4500de1a32027cb2300e2068c276837106d6013c065865709d2397c0a981db0d1a1892027c41706d60dc43708975019a189446c8973196a055413d804f1b8611a213dcc5d08d2156c3788a5882ab32d42cb815519ee02941c089bf04f631d24b9c41718ba1a341e689730baa00240268e631bd925d61b886251912105c2cb868d07920f0c1e68d7f0baa087c4df8ee118e91a3620b84d118ba165c3e68dc7043e10ec4ba86f10d1925ce1e68f4f0ba911f65a68b3f12e607ac23e440989a231742cb83c1078e1bc407d868d08d2102409d8af496c317b42b347139ec219143894b2383462d8406588670cae054c37b8371107505a60b48b2296c32d840d14b71891e34da5b0caa30dc22c0a5afc491091e11925a9c3d507a214ac66d45f3967a3d345a5456d8a1e15b2038c1a309da0dc41b5856b08322d2c5bb85f301963bc427488671cbe01c45a3c1f7144117ce27681a3083215ac5bb8371168e2ddc5a589ef03e617cc5974b479742089c5bc85b7019a2dea5a2c4230bf52cd620e8b2b165201ca599c1ff01152cae016802908852ca602680511ca12c6625984b50ee12c5664e8e3d057d2c163de8444960702e405d878894ab06442b483d294a32cbc5288a4b03ce2f2a528c1f11f59175676085d503da368a2eacb3303ca2d02290c5210baa29440f78bd2946f2cbc51b81f303ca2f6251bcbef03d22f2a4f7cb77169607b459e415f82be281c50d81731445267e5a68a2303d62cfa4bdc50b1b710a1e252828690772d2c51081eb167910c641d8b8908622d6a4b9cb8303da2cfa385c19b194513c60268e52850f128c7998318842f000419882171c3105f6079847702fa13c2104c3b9076629520fdc5cd03f5068e2dd81a30412068414389ee841316ec1048a3713de04945c6876b03561b043268c3d10521d6c419870b1cf1241e2768906917313344bd487b882e2dd23fcc3cf005a0f523cac33718b116ee276862c82ab05540a68a4487e7044c77e4387870e14d445c437b883a118c02d8d32841308240d187950b760a1e1f2841d0852068c130820b09da18bc1f98ef706fa2d8c1bd8efb050e2cda3cac209034613b431681a1151d08262768a370ff218041048b1510a20c7c0d1862d129631543c3865d0f4a049458183630d0a1aa44cf4787868a1e52104c7f9162a214418f8787162a12d4104478790f61e1a3fccb15096a06ac36586870d82193461287f903460cdc0cc835903fa2484077831f09da18b45c08417024a0d8c1b28345058a25cc12a881e8ff32c5418f84b503561b2c34381530ff1267e340864d184a30f427b842f133e217a4f5c3470fe11fe63f28362897713447b841a393d62c143fc84bb146e2c6425a832503561b043268fa5034603bc77e8f76960b1fe425d8b19096a06ac360864d16092c6651b84bb0eb51fe63fc84bb93d62c5425a81ab0d8219344fa8c2501de12ec77e884a89772c5425a81ab0d82201c32684bb10a92c5651b87728a7b3bdc29e8efc913b0d1444e4b11895e1da2582c4bb105128d651a87b28ebb12cc25a875c8eb312d4257875896071db442887ac95eb02945224ae1900e2b8442a49eb89da10644f543f389da10641f94765896a12c43b24ae189761dca56bc02d18c12aae09d81451462339c79d49438336250a522ca45013e0052068c0d1150d111e18d8446952313747ae458d8b1a382c4e947e9810e0f8a389c71308ee1fa2547c62f120d29ee12f851303c129be2488dea94c3142c2a6838f07a5165612a82c28b1f16542c7851694b334c41e94a45948a005247fce5511fd1b5e7958ddb07a5175636b85208807106420185d5080d254605d87e68e3b254427b4719800236ea167c2cf0e3a0b1c38c42cf859e0b543fb448981e61222529cddb1bda1102524c4f70c9e036a522cce7198d238618d88e0946305145184a438e6a11dc42a4a3d8962212a51dc14508ca01440c441bd84b6270a0a5c4e906b206f40dd814b12b928de61889ef89da27ba51ac7a90ba6) (q (ReplayFast.packedGroup 6 0x31f40f085ef8ab611a22d2c99f005617cc7ea85d48977248410284ba818313b406043ab94ae25c41d5861b0bdd168e47788028a4313b420c8b8089d30164658447d9ef2256a081cecb0c5102a60548103171a11262398734865314846f2827884f70ca425a819282bb09541978c931071046623987068183106460d40a9818209843468239015213b420b862d06e209140ed85f31c4220ea061c4d5199e274a060c0a902061134130868d09da18b4312832f06e209146ce841713f2045c5558257015e09546c48ba0815313b431684ed1ac6040c22682610d1a0d640cc832f02ba02a406080c304660dc44a981bb0932123c312844902320e1413d444984c21a34395844916e905762768d6302061134130868d06b2066405480c1018608cc19789530a66273a068cc0908ae2c72054c3711b3a09843468245015213b4068825515561892068c103089a09843468245065e02a412b815d00b2045c7c9835909da37ec24c849b0c4a3cdc55585e30afa0c3439282430b4a21a2054c0a9020611344fc40a986e23674081844d0e5613b4130868d1ac610641228199015214cc11a8d8d08c22242054caa5193602a42d18c7900b60fdc1e98db5112102a664d8a23121e273c05480d08207259c42d84ed08fa040c3128b80820711f4081832f121220f4130868d09da18bc05980c10186106427484090d8e1c1a274cefd0e661c0223ec19909d209843468103107a11f437080c101861c34197890908122dd2386c60712622e5a380c107002912ee25d85910a2d11f623e862f8dc2040a23ec4ed08321c6c081832f121220f42048b8d065e2424130868d08120dc4224c23908f910264ba8ea508921c020dfc40908c9052e1018cc68207052c130868d10b612c4081804f0e0e13b43168ecb14862e320a5c2610d1a216c27684b10206052c02781bf0c5e2e343868733883a323a386c477089225d435d8852837f098434684ed0962040c0278ecb10ca1124752897482070d64081811512ba3c0c0df468d8d1a1cd2383c70d0e651a361f987f10ca21ed434681170e0e1d8e25a87728d1b1c1c257885487e7216c3468bb50fe224641f986451eca22e43b143f38ca21fc45da868d123213b45e28bcb07e618940658419016e2b225e5c76b0c892f165da868d0fe2246445c8b110c89246662684ad0c891a365da87f10ca21a3427680cb0c4a02dc556468d896213b406589190e361064346491989ba2f1424285ab12312f165218f5a9783136c7534bb58ca21ed25d9c4b3095e214a3a1c4b3096a1d0a39fc4b5095e1cfa3d5c4b3095e1eaa0e8c1d110b52eae16e81470bee0afc2ae84688ccb11cc33288a2975304cc2f446658cca152a15ec2bd1071232625988c88ca319443f84b918a263c9212fc5c904bd20be2be882e8ca3194440349fb99f627ec72148619de23eba386c70d0d761c02392cef50e49104605d8410905f0f6479b48239bca1f3235ac82f08e2208a328c6b5172220d41a982e10ca22224066881f0b562182375c6eb0fbd1a8635486a1186a13ba5cfc5e31e1608846844b9b88da1da235acb9b0d6a1cd2484c1ad09611ad6484817a835b134c6cf86b5035924263b98c310491184661e864d065a18f473c8611011a03bc2be890897371cd43758b9b08e620f43ef4b9b819a16ac5c34b9789a2178c785841d07de32125c8c22f0fe11a8e26885970d452c4625a8b108e4721543b987230fbd1dd611e877493730d1c4dc4b8b8d5222b223dc47b09ed173e26585ce955f07bc5574655880a32ac1c1865496ff08245324b7985fe3682076c2ff01d92b4e006800902c1299e5338ad303e607945ee4ad3978207b45d44a6797ea2ecc0f48bd0841308245a24a0795b62b4c0b58a0694bb299c60683ad14b92d0e02d815893030af415c48db831e0a040c448c180b2063a080c25b0202395a0a8c4e902a111ae2358d4891630b6c12a8f790ace34fc2a6852490c3074c5a1471b8bc63bda351c33b130119f610281d71d6919c60fc81b90ce23c52018c34109aa39b401846738c2a3b922c3c0ff021e00520e3c1c7002912f61ed84bd0c0a161c04a88db1c021a8c17b86731161197e26f8e8e87d30c841f4867d1181188626184448b270b3438d44bf8602080c4944099897e161404c88610cbe3992294c33f0b2614a43104b45980a30641da8a66967f0bac52c82e8837b07f41aa81bc8e2b16ac38a497194ae0eac4b84b3787ae153c1e846c9897a1b22591c583051a2bd66868210955713342f18f0e8cf71a14354867a9547350c749493589b224d21b0c34706c126ee16d8dc492cf12c442d42ed85da0fea483c245019522f61018a58912b0b547c2488b863a0c6c3df487b863e1dca432c4ed117905ee258885b08e613b443d412f825e05ea3a7ceb919f63a1a383c34d12cd1b1e032871c82f70194168817a896312c4425469d911613da258c69d0962219444a831d1376207a34ec7070962241c3a786c7012a16140d586c10d3a3ada363c6c7009e1f2a44ac04f0fbd21960a9870790ca1c1c26e88650962013c27a86c10e1e1a74551486590ca1b0434e84b11546013c44a877c954702542c28e64920f13b431289068e9f013c27680af0e9e3c6252cc35519c9219626d88648e2f0b5c38b49ef83861df20a4c5ab0291250e4a180148c2707e4309448b8962) (ReplayFast.packedGroup 6 0x98405880df0d2a047414b800d0fe20d3421483f309b2058c74c84f3042a02f435f86c10d9604cc61b864d0d0e067c0dc8753022a3e6404b8006833f02c406f8695052e067c3a3411d81620b8406f85e3022625a206fc2610162003432883f309b2037c0d9811d0e82102c3be87b3121a1e8208ec261016206cc0d380df001a0fcc3f8811d0369069e4db876a823b11340d3811d08da102c2b78842836b00347ad87f08367003406f80b11d122c4413083f30fe211340d384d90ca213cc35f8c37123d067e00681b50fe1037e130800d07e6136422686510366098400687f107e612d406f84b5033e168c7ad41b5896a3d6a0d9cf751d4e098407cc00d0ca21df206fc44d023a3d6a020c4d91d45001e0da81b30082037c00380f8834320341a58133135a20b208cc2e70fa5042e196864d187a357c0c9401b9d4a1d02006c0b1001a006c085811303423c2c2f18f671b5a0a3a085c0b100363a24058800d0036181c19d810b02322c442d28520834f2e6c3b7411d89d61f6208cc00d00c204743be8741012230a475840db8c96036a085c25505ba0ca200dc10b022e02c408581130232006c26881a705c225a42e681db1d4a1dc20edc4b313c23e6a0d3c4dd1f6620ca00dc11900361f242068b190a41006e0858119023a02c43a187790e721dfc17082f30035042e08c800d023a02c427684e90672042c2568549091612ec1708351189a102c0d3861f06e612442478027040a072c11a8f01082e076a25dc82b0975122e058810b0f321ecc20581a70f42023424545498162003427484ad023a1df43ee87c3096624ba274c4d109d210342a4876b0b4b07dc752834b0ead168e7528b9a8a931dac290c92f0f8513ae23687d4881b02c400684ed081a358c4a644e9823220d2268c11d0f661df43a08eb10cc61bf414642f38c9a30f431e82f301fe173430844ad82160ce412a82dd1e0d1036170832f04aa0ca62048f0685e731247cd87388233046408b82f317663d7a179c35b023a0464058840b05e504663a688d502310a064ef867e823304743da40ff92e61cf43bd400d850202c400682e105ba03fc08c88b90652202c1a58e890eb207da194c0b101fe046445c8e8916223d7c140c0b101fe046445c8e89001a0b84162811d0e7e103208cc0b1001a0b7417082c5023a0a040858c4d08160624256812705e604642f4880a8233137437c832102310bce3d087b30f320bcc3be42818162003416e82e1058a0a0426e83290226062409384d10eba13a44978ea50ea513a649787c089a31d3437c4329850202c400682dd05c21dac25d876b1ebd0a06058800d05c20b1408e84d081ff02c400682dd05c20b1408e885b01fe3a2414084d1065211b45cd8f590e0a205a268c741096a1032140c0b11d120b8442d82dd058a0a04194cdad03410a0626c832905021d6427986bf186e230c405428189b20d2414083650de21a145c5875486531cfc27986cb0d0e0d9419440ff8162003417082dd058a047407f8117163210347af84bb925e202a206c7410f3224143be43299efa1de2140c8c3186e35020fbc0b91521076609986f881ff216c07f846d1eea3d64423885281ff136407f81d9115220aa0ecc4d901fe13cc35f86cb186e1a1c46181d9101503fe3d584f30d961a1c0ec8798801b047405884ed031e064407f810f03ee1894303833b081200340a285a503c2142c2a889591a3507de0588191021e1b340c78b8d145a2d54194840d03ee0a02206c1471ee5102612a8ebf04f6161a1f6cc8312b500360b0800d00b2208a140c4e9172509ee0ce88bc83b307641b242359df2073469542059cf6102c7c18f0d02c1003668d8dc700b205840f0800d1bd107663c982cd1192207208ec11d06b202c40618e890672043475584ed0c523dcc5c6411d81620d6473e84ed01863a2431240c38fbe3a943b940b18e6a02a60bd80b1066e098434681fd015213b408e8625048a076441e804f0c02030c4a58a5883b302a43da411d848a1a8a08cc31d0fb904563a9827b0f81040e26c84f4816302c40bd8734818331f42f78d72816302c408b80c10342040c08c885b0a423bdc77e8285050209b4127410381822e32061c15b10b21cd2060c0b109da040c06183710182112442d40c389da1894058810301520dc455582550182216c0ad8114818313b4312871b083201e42b58b4b168e2dda058c24f01821cac5c6811d05b6095405480c109da13ac395832f04c21a346b186250ce624dc0ae88e90162030c63c83ed13f10476060885b0152056c395811595f2152439a40c1948604740ec8115032e09843468351018208e411986d10b460ca2060c11d01820764269819704c21a341a8832f1e060dcc4a68d9f155a25b41388399046a2dcc2068b9883b310245c6411d84c21a3405484ed0c4a0dc4268811d047209047a882050da217843e6411d89da1894268837104c21a3408e81971e0631e44b6808d03b2290c2ed41d986a20cbc11d823103b212ea2edc99f00c229222d2c8231b8d0476276862509a20dc46b182610d1a02a420485db0b4a047411d8dcd040a178468d8d4b0aa23dc22f0c677039a142c7b8411d86a20cbc4cf8f1d023a3be418682431b6a31940e685d48bb7134412a8f0f0bc2176c2f9823b0cf917ce12a8351065e14942fb8937126516960048d290b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x66427689510b5613dc74e88690d421afc362808d0afa1b7c352864b1e6e126c05a4025804a008417b8651011f07444928473112a1d7a031c0f30e25009601082f70ca2009441b885705aa0bca012c02105ee194404b81d101e605ec20d87130d1e11cc01284af112a20b2012c473126a1b0436286c30d9619bc35686db0cb21a1c1b0882d0f9603cc389843303f20c8c2e685d100c6274c2be808f041e16e40ed85a70b5205e4094802480431cd4010860d01f213b431282f700360cc41a98e2b06e6207c44481d281f3006c41e8021059220d2010c02106521cd407c82f70ca21d8c18d89b881f3006c27680f9106a0cc417381b10c4a38aa0d8c2f70ca2222441081b103a7074c4d442e785ee0d4c48d801b0ca213b42cb8f37011a1dcc148c4b50b36272207cc2f700362c4441e84d9009e19441308f7301f101563b282e70e061c9c1488054843b0c940ecc3fb109506e63af8f77096a3a844e44021843a0bdc3288021065606bc39681d9111a1cc437e820d0d0e1c840dc8c310e1d0cae01082f70ca20b9c42d81d910a90086010821d843a1cd2010c2f70ca20ca4010831b035e1cb425789b8804319441308c3100421cdc3908f410e9e3ce46ce432989da033420b8916863b1c243c8817b00861224492864d0f5a1ec4360853d08f61e7a17dc23d10bd0bde17b87b485f313b435542f78fe226743348641016e1374322848518a109ee18d8cc282071d9408141c7866e0b7413d822f04aa371475f81c6848f12cc12342f388ee3e1210ecc95003506be618801a816b13342768ecd0b5602d4046821d06fa06bc1ec840285cf12c4027801a848f091c27a42c9868e3312163c245003502d62d58ecd043a16e404683d90afa26fc255406380c602d438e42979e6e16ac44b4125824a0a92148c4d90e610a36519845314162c2c0f78b0684cb3b34327854a83630b2441040d78172035c71281b084c701340ac41a99a3238d40d4425f96621b4c56d41b7873a38b402b81b6846b05040c440c38186173a117c2dd0811042e260810a843b136c2084211865e22c2092cfcb024908361998908837b000410e41ad866606b20dac19b037902a60b180a881d703ac12f417b82c605ea0bec4af02f9049618685fe823b156453040bd8b76049200dc7df1d4a047400d82770ee5025648a8c470029006e3ef8855036a13747d980bd000e06d400d880509ba047425784f50d8219bc10688490b0a02541084215971a0dc43e8420d89ba12bc27a86c50c9631e4046898e83b709941318712836b008408e801b036a001c3c680bd0bd60ccc7aa81db16463b8c2cf41b5817a06d20e0c5ab0f1102f60e0801b18da023425789490355006e257801b09ba02f427a401b8042006a0edc7b313de1ea42c185d3178d06860d08830834f160c426411d906a00840d3877d023a0c6c46a41a7834e07020ecc7831159070601087b4836b00843d941b3851a1eda080c1390201069e140887e81870674061419f858e07620c9c5630f390526091819b1a0d04ce09f8f228187132c25583df0b9d015628a84f48043008427680550186399c13b8a8e8187015405784ed082e1dcc6138a8480ab0084061827700aa092a076cea1032500860108854812f1fac117882c80ab3d1c02a8137065626aa02ac3590d2206ec07e8055093203b2010c0c3012e052401088671d5a1a6c41387cb0fce0f9c74188368043025c061885b09b211b40108651026612bc0d984ef0c7e1afc42686a513c904ce061809710b631b40468e8701de0084328846d09b212bc099402188da1364257800709de1afc360866f0042067c31f87e1109a0c8c04a83db0386083417b82f90cbd067e00387bf0ffe1a5c404402186b206643038e8709aa3d141a08929040600820a4c0970186001c445814910b63ab4755869b01660f9c1a1865106c61a043418c3d0c96035c44687e1012a21320a4c097095e030c26c846d0836067c0a4863f10be11b425784d909de1b2c3438f4511c2207a0cfc46d09b212bc328819f08da136425781b3068e06d20cfc3e71d5e1f940da4149800e1efc3ff819f097a3d1440440978292025c4338834812f052406184d3000e216c26d8f730836076c32881a70382367c0778096834f001c0ed8651095e3a1c63680ef011a04ce66b841b0cde1ab421a87df0fe2173419181f90265052625781491d560d0c26d80071116330a0a4c4db1ee605244f584af036905260618f7309b60d6c7a384af000e13b43d381490bd618a40cf81a7040b174c5ce41db928e1e9c3fd81c18c7e20da0dac007111633020d9c63f0fe5069e003888b1eda20820cfc00711163db43fb41498b6604fc4bb41339942274a08ec0070f75045675287d681f313cc36080df8c9a2b8205ec6c10c9a1c8a04bc6af10bd010641b81490f950036087806f0321001e06f80bd000e098400683f30ca2025c0208740812f098407c8007800e045458c8096822b037c05ec6950161025e00686450fe1001e130800d0fe20d3406f83f30162178c78582970afa047434a8097000e11c43ef80bd037219c433f81c1186e342446182c50eae20443f188f3102502f60588297089a1ad440588f31546230a04bc0b101be1a5408e8f0b0afa178c19d800d0fe20d340ca8113090e12d43ad874b03f206e418e86710cfe0bec0e08290800f) (ReplayFast.packedGroup 6 0x2154379881e8063008442f802512462704012892304963a1c07e8c6d1cce1324303844d09ce09840cb858d01360f8c25584270b823b12012c7b50062009419384e118721fc2018c7f10f6a00840188025008238c4046827710aa174c25c86130fbd01067188c31011a010413b8854808312e420d86050082212a018c0310042009412588290972106c617808d1862181441280418b02261a012c0410fde009402080430dee0d04717808d191a1e22021c0070636239c3c24041804a1ed418d84e1187100c664a824a804b0094018885f0042188c345403193820096018804104ee032c26f87b70fe6213401288568083098413b80cb0082188c43a80231142386a020c007019a105c56387ec806320cc73380cb09be1e6c3f3882d104e009658180cd032a16ac20d84b707b6278c468848c8043001c42e401b84aa0cc471582df1b8a062c0c8821702863b3a003c01b0162010426c80250966015419080630036001c058802103fa013c01883590086207a012c0a700aa0c7c25a801b0162010426c802500c70d14661402580aa029c00d8007016200840fe804f00620d640218041048a009427688210d46040c353881480ab006c0038021048a20d2021c337119604fc16e83571f96398a018c0430062183400d80070162008412284ed00821364315894b129a315402a879b0f0e26d202ac01b000e008412284ed00621834315894b129a315402184b310a2006c0588041000e00841228ba91019010e01884b3003600840038245004a1d147af875e8063006c0038021048a13b401886a3014e006c0038021048a010c3db4031814e12d400d80b1008213640038021048a00c43d2879b0d4e13d2018c0a70036001c01082450062010e42888368063008400d8007016200c425a824509da013c7658851034100c630381b5038d006e403804300c6006c05380551485006e018804300c6006c053806700ab3e3c2248055107a216c29e809680cf010426c80a7008602a200dc0631486018c00d804f1ee5010e047804300c6029c5218f8f00ce0c94224805509b612d405d8efd01de03b205dcea30fb50156012817b00a9023e0188043814e12d4047859b0085023e04780a7096a02ec020883d0e420b3c482870e8177136404780a7096a207c41a834504f5023e05380bb124a216c0a9808f0f6902ee053873500360a4405e80931095023e428883480c7018c047801b0042091405380410dca1b2c343881f11c220d2031c063011f029c407873480c700c404780a7017603e441e885b00c6054c428831d0f6d02ee04780a700821364054c835048e217a047c0a7011e02a406f80ba81f3249439a40bb814e023c05484b50176018c16789050e1e22743e340a98042006c02084d90dca1b04365864d0d0e091401280bd037223844fa8814811f029c054808f01bf019c40784b50d3a1c3a047c4b50176018c06f885b02a6214404740df89b22494753870e8177009441e8925017a0152054c021014e006c122801b00821b94360864d017a0872053c0250ee5023e384878105aa2412031c0250ebe2f043e54031858e0082012c025011e02a44034025811e009401882d506ca1a1435482fa8063023c0bd802506b60be2012c031064e023c24484b302f620d403180bb10b620f401280a709b613d43608c3d0c1e173477b8fb302c61f3c3e38ebd0f0102ee26c8fb3004202d612287de80c720d40188063107a136c7d987de814f1f5c2258fb280c7023c24484b30c1a05ec01084d908e624d461886c1187a018c05a80a70cca06ca053c6650f01018e25988870fad00c605d803110be018c42d80250f6a1374010808f02f6029c06f88f908f621043ef8855103e3bdc77e83230596094c4d185cd0ccd037e04786bf186e268c40f4063811e11cc27b86c30cb204bc40f403190be00c442d80250f6a023c010817b014e1374031841d0fbe0c8c05c82d7113e1b1c0e186b70c92244c178867904d63bea031c4dd011e05f442a4031811e00840bd80df006202d43da403190aa023c23980a9004205ec053803100c6173410a40df811e11cc27b86bf186e228a05dc837011e0be40bd40b586660412053c2451199023e39a808f0042006c4eb87b4811f06bc51e8f5f032a010400d802103ee02e40d582f51ed21afc04783db048a209a047c6a509b218c422a840e80cf09140104041907a006a010c0210fe10096433820c80430bdc3288021004a12241938041011e20f442d80a700ce010c32686c10479019e259860d02f61dd436086c5017630f432580670c1e15043b040a7822a1db2020c2f7004a12cc010817b008206b463c885b011a11cc132404185ee1944012832709661834053883d13720102053c021004a0bdc3288489016a0c9c259860d02f613b426c8935088e1afc4a880410d4a31440ab80a7105d02d641683470dde1f5c662883c811f24943b9402585ee0084012808f016a037c41e86eb0ee5037e0bd84ed09b211cc27b80bb0b561afc74e88690d4a02342be8296816b05ec0d6885b08e631e404689d4812f3a943f0408f85ee1944010802504c2058c0bd808f162206ac360826101bd023e1a984d3066631e46cf86bd13f5009601082f70ca2023c0e8802500420bdc3288473012e225441b409780420bdc32880970cf60d8204bc02108e6181c26c817b05ee)) (q (ReplayFast.packedGroup 6 0x139c3da40898042022472385fc81130e2404485fc831b06740cd89148113216c140802103060b740c68089044a05e428184c703690896010818d0112127c1d782a30306216c0768d7d030a126424e835f18ae245412580851a02093c112827b076211445c6418d85460a7c6be806d0042060c0c283c91da206cc1af89151a16315c12580851386093a044c2dd03060ebc42d80ed004206141e784fb09fa315c0448999031a09ec1d8845117090ec657f85b715f909ee5b585b716d9092e49f824c81130b7442d8281030602240daca350bd609ea044c2a3053e35f40448e75049a06d412740898c0e060c0c2835f122a067425580870112090c4e1824a875f00840c1856b078a0f340d986e310b601241d6c2150d2509ee5c4827b16010eae1278c5d0c4d0ea6666839d873a2da45c1831b16b90e9e5ac834516e90e9653b8a87151203e454143a1971a2d8c1a28b92873b0e7419c834516ad0e765b3832b16b50e6e34f8393892229bc71e86e285030d64140875f058a00ca140c835058a0a021c4c3c3077e0f1444d42ed9706114c57d40d5812602e406a86470c9230dc32682ed11ed0a061408cd486f313942828503078627c21b3c4e51bb20efc0d9846486c7114c53c436189ca06cc3fe81a084fb124c13e435f9ec6365c17241f989ca07e472840d181a22fea1acc0a9004106ee0c1802109ce06ec1ac8ef11a1d03b60768afa81bf0e9406f4357874a0de21a6c3b510810d2e2b18840868f0edc420434587662102034c06910810d0e23a884086830ec4420433b875e210219cc3ad10810cae1d4884086370e9c420430f8772210206bc4e301ad04961878124835f06bc18d425385b6094a194c1fd097d025e4578096817b133405e4129860604a2081c52b02050c9e1738f88864b002438842018c060802191cccd0736017a132c1b31df507e626184e50c6610742cc855908860e7c004826482d305a40fc431d88f2210209dc41d06f634cc09d80c2835f06bc5928457183d0126024872886372c846088453182d0bf62bc84aa85f70f4c0e984130ad108262728208841b08a410642f98b3e046417bc6e715150bd62838d2280bb157402e84e5074505660268d8918960562179cc810a063b246db42f18322057c39a428983120a22161c4a50942356422d82c283f7059c62a871682eb16ac3f8416d83f6017a0b4c16d02ea05a202fc05f07ae21020b6ca6502da2842173c4c700410b56250842516660052169c0011952380c1f5865285a30e4c42042cf90aa174c403416782ce164c38f406b80d621020e9c3d503a50b2e18685ca83a7074c42042c980b636a2163c3ab1081025e63b8096857b15b463442b99e5e3cd2153c24d0b16093a14bc5b716ed0a46523845314190a260b2873484fb126c281427b88a22dba135ce031f3909962d885351a6210dc1ee838a84a709541a782bc84a30cbc4dd424781120c6211ec7c5102508766898770842b143c7df421397223572107c603126508362c2884881e703c40798768841335e428140f9885a03e2102c591099d07ee2b38b370ad507e65898a4b02d62fb20fbc1f714062ad40f38ab083ef07dc50081e913fd07de0fa8aae83b72cbc7c5898b147d074e52e8c0d07720ebc60741d18b5e336a0e3c2250631070e5c38a2902d62bfa0dccaff170e05b45a841b3892237820d8c3a117d506be2278451164d06b617e8a9c8357131c294416785b20b444054165940e059c0b2817115f1059e5118167141106a668e805b1d6505be73083890b6205ba0d3c4931b2906865378d22833f10742128120832b139431a417d878635820bdc5050b1214020bcc4c30a0505ce6b988c103c1055e0758318829f142c0a74119823216140d3413f8e92160c3b3412f92de1dec2c187a282530c440008288822b09f40d4410d92460082082c3cd0829040e1e5802d071903ee0b9800681f30ecc639868881db2e0c2288b68800f001c24040df800e11fa05ec1130bc6111205dc0bb017a037c0f48b1708a22f9a06fcbc908a22c3205ecbf103d22f3205dcbaf16122eb2058ca2d11d62e3203fc07f1db902a62648c4d012d029e27285448143021c21e409b9c5a0e746668d510311012602485090031025e008824e811f0fdc707405f96fe08246018b448067138c4b240118066091401980a11862009442d88670042132469186e9082a009442d81450022003c07d839900da28ac06582a700bd00ce01080330992009442d84e500cf189c2814033804a216c01086e9067a13244b18c31021a30bc69184e500661634303800f004a216c0cb841507c603ec1cc806d023a0f4c37d890a804b0094031ce8b00410096012880680ab0d24109404f8f1e1ddc4c8878a8087139c400404182fe0ae2018c3191c3a29ec63382a4804b010413b80250042010c718824510be023442a80310fbd010e13b862310ea008c1228a168083008402080430c1a189c41a86b90f6a0c9c270819f103d010e0208021106a217c01289030f6a31b4046802512061e1c64640418086010430686270bd6081442a4043992a093a020c0211c8e1ed441a8021049e00941aa84c9067a0d9c07781fd0692065c42f89c305a60d7c12886810cf207ec7624031911a160c57a402580423a2c40387f1004a00840188923049500c601280310042248c7238c95106a) (q (ReplayFast.packedGroup 6 0x8140a381b5079a3c6c25182491a323d4c124859f06e202d41068a66850f0094017811d050e023e0bf8f1a802b13941b8836b076e02a40478287010228c400a818f00a23f541ce405780ae19aa04ec02100ca1cd41128371013904762f58cb9032e24a42cf84150102047204ec0650e6a018401284c91a46089410284fb1c62390401783ed04ee3a2c0b78333032e063c518809d0102167c2f5802f1972018420a836b023b0a1c25583110002047423183c1072e0eec29d8602823b15b408e86030bf6171417e425b86e2260a129cfc71255067e2728e311c8200bc264819709560f7c0cf4205804a0b7c6ab416f829a00847358c6d02de0fe428241a382ea0334065817d96062aa20b7c14d18da05bc26a86070666065c1f3892910e202040be834f1cde388c124417d829a3a1c636816f09aa0ccc49480810c3a181c0cb80e31d020c620b7c8a1029b188c010409d98f236c435e809d01c233ec00a81450049052629881a2820310943714011820205240a686270152051c1a7818f118e05f4036806f04a6260412d82490022048a0a6c2df0c4d052631281018152051c010824d05be0de40c740a98152106408040a982de1bb408080a9028e139427e8205000e2c544638e510dc600a40a684a10292025c047856b07390816080841502de051c0c782df01520eaa0b7c10102de39c420c416f8202051c0b78419044a1a7c0cd8189031e0d9c1d385f71aa20e7a0b7c101028e0e6c20c4101970204040b7856b03a505be0a38361004104060a38101000e2c52080c147193a040415f82df034218b2080c6ed028e17dc22f8459073e003c004856b00be04040c7818905be05bc1f783fd132a18b20b7c63707160ad421e4101939627341878884815300840548e7f02fa0402054c2050152189a080c0210dda051c16e85ea8153008405484e5040a051c26386150c2e140420a8101075e05bc19383b30bda3584371416f805a05ba1d9c425064e26fc013812305450ebe0a3818911b615ac6748d510bda0e7c1634101804213942638501082a1bb40a38101083a18cc72885d90bbe030c2fb8e3d0a2e159451d83dd087e0ecc329432780421bb40a382dd91b60fec6534205804239c410282dd07e617aa102cd57028e0e6a0a6c14d0d3e051c16e8b15029a348c23485f51756105410283af0c4d0816102832687f7051c27282dd162a1194250846907362eac1428d45045e0b740668d871cc620e418386270af63ad21f9c4c70d3d05f669284e5028e0b7c66c8d33031e15640be4073809a01ca1f6ce8b0021094612a82db065e2f3c12842fd848e0bf21efc197065e0d3c12a85331a72020449443d980d6286a153c021021a0a9a039c4c300e62cd44e743d7869219721eac9610a650ee66ac8e44876f13f42ce41659e22016c0b243b59c5a06221d9c937125a0d340c243b1961628540f38b0e872738b416343878c2a38e21bac4e518fa072c3714247848e12aa18dc2f10c6e017a166c2cd0ead0ad6286838307c504fe3a58585027d0a7e14f8a2083f3288c19c8a1e829b0e2401084c5074e1cd4261814d070e383c37381f8829b0e9c39a814d00d601e40c2ca250636288a0a6c021030a13f40a682b516c506161738021030a0d6c685418587260dd401084c5074e1cd4261818516b623940358a228727008426184c505b634d41c9437580420dd41c9c56b07410ad65c6834d145905361d3802109860e241738255092e123c24883931b96053423183671dbe0ad42fb85f512aa3c041008efe874f00840a382dd0726063a1d0c3a109fa0e9c5bb43af85ba095419788391dce063c0878d9886cf123c248836687131324010436799e2118a195cb6516b20cac5bb435f898a206a1acc34305a2297a18ec31d06b2114c22b8ac086b318ec54d431d958a2b3c2288a9e86370d1450e42f38ad60b1a176c2ed157a2b041958aca85db0bb455d834515850bb618d8339157d0b3e5368a750672298a160c33b061e2b0a151c007004e2682012c02510b50a7e5bb834716b10a6e38c812285030e7401b897e826b04d406f427b89ca194a064c0cb0192014c6d54215842a0fb20d8c29b03622f9422b8bf2836311440d8424b94362d340b58af2844b1324012869f10b507e60b1807900d627f20ddc32f05c209b20c2c31d105102261988e2a800f008407a8089030a058c28283cd000d02261b88088836b11a41e181a082f314140bc83c90932369a0c1c4c30c460cd4179850482630f0c1df8de281eb0224010856b02620d2c0ca82e1030a060c0dd85eb1c82201c0da8773059e215407a8aee836b06d43b841bb8986166420e87bd0c6506d642980f515b904c61a5808913a233342b58183035e008404481831b560b7c03087af1d862062076c5fd009102260108183011203b468781bb134903b604483af050200840c181850dda064c49d8add170604c40fc87af01da0bb416080188263064c3d4842f085a2e3c0988b5c833729bc34f403f807e10c2003c50517262e3457183c9000e2d8a044c06f00420224021824c8113022401084e5030606141ac8281075e029c036817b07861194212891509420d9c226806f058a058c030819b19ce06d404687990c860d920dac44d014e0e9404580b313621cec0498796833703fc05783a481130a04010818310b6022402483c302f6) (ReplayFast.packedGroup 6 0x5e60bc80208307060c0104225844a0082194ccd9004106d60da80208337066c01043278dc6008218ecda7004109ee13d8020862f0d7c01040c98192008218ac6750041017602e802084cb099401042fb85f60082053c0a7004105660ac8020862331c4010430b9b4a008217cc621004109f613e802085eb127c01042dd8aae0082104c20900410a6614c802085b715c401041a1834200820cac19500410b5e17a8020836706cc01041a7834e00820bdc17b00410b1e34f8020857f17c401040438086008215cc90300410ad64d98020853b15140104287932a008213bc9a7004109c640d802084d323d40104267923a008212dc9830041094e4b5802084971664010423d9b560082011c023004108b67d48020843b2904010421590fa0082109cf9f004108366918020840b39fc01041f590ea00820f8ce310041070e73880208383392401041b99a1600820cfce470041065e68780208327349401041779a4200820b8c507004105be688802082db33bc010416b990e008209fc4e5004104be26180208257139c010412988260082092c50500410486281802082371404010411789fe008208ac4fd004103fe27d802081b7131401040678042130c52940318e5e0082017c021093a125428184a7062e128c1db802f00620084303849d092a019a03ec989130a113c4cb402f8042127424a85030c0e01f4010849d062e129c25184950a060edc303802f01b6000430480ff0d9a346c78f88f081ff008430384a7062e128c24e84950a060edc1e183c91db211040bf811308ca216c05fc213009100be01080db093a0c5c25384a3092a140c1db89b30c0e189c01783c3079a01bc05f80ff022a02bc12280cd022d04563038001062a129c24e84950946045411582451b06045a08ac6e7114e22ac0f988b281ff032c1228114817f008418580431d5608b406681750802216a017c0210c0e125424e85030c4e064405f802f01fe03340ba894481ff09143738863114e07c445540bf804206440c780e10c0e127424a85030c4e000430586090622048c14580bf1d22179c2d68f7901fe016c1d188670002129c24e8495094604541228cf5022f05d458188ce822b02bc37388a481ff06440c780e1016e295401b828b024503c64ed89bd089e27a206dc021093a0c5c25384a3092a140c1db80db01e20f0c2a381290052127418584a30afe37342328e6301da216a078c735127221bc134825302d624040fa81e7127a34f449340db8042129c18b84a3093a125428189b30e6a000418a860701b603c446e82b9023e15d411582f881e324e40b8886e81b7008425383170946127424a850313661cd41db86090c0e0f0c1e480db1db203c407f8f49022a099c40341158042127424a8d7b0a0503fe010849d062e129c25184950a0626cc00083151aca08aa078c6070b3e25043dc813f01e2237206dc0210e6a127424a8001062a0c5c185860709460ae408f8f27005215d400980e1020208ac48e885b01b603fc09788b481fb087440340db825a2402069c021067a396a05bc3d3058d02d605d81f303ca2c3a056c87310ee223a04ec9f70041020e4bd8d4880ef376c1bb805e809f02740108e311c82023407780150e6a00c4027885b068601dc096817701b6196a03bc031002a013c39a885b0686027408680790ad6064c534404f8062008400a809d021a01dc03c856b009e01e439a809d141204ac0418c31082a2882041c079013a21bc7208e31005e13240b780b50b3e02b45138083033e08f205ac0790ad6139428083f7030901de01880211c8201dc71884e5099202742b5850113e60612027c193144900c601080150e6a132404e8333021a00c4122804f016a139428180cd03820dc40dc84f1145102d642d804f004238c40188219048a005439a8e41005e0274199810d032e034c1b883690d6212741388d390e16046c09080b5053a056a05ac6b1093a141408681c1019603347208333032e070c02883c91482038c680808196060c72027c021002a1cd47188031048a0234264809d009e139428180cd06e202d409380d6809f216c05b87f08063008400a87351c62390404e816f021a020442d8031009e04b412480fd022a2b547208e31005e0ccc12d8124822b00bc50480e119fa33ec5a189f71e1903f6199810d022e220412a82db0429013e010803102de020442d80150e6a3904718802f013a0ccc0868249022a0494027811701f904966e68e530da215fc15f863918ae0492027c205009e104c0d3816c809f167c027416d86fa20fc02f852702d908163d485eb146a11bc535404f825e013c16b8a4e822b00842648197021a0ccc0b78e311c8200540188249005e0dc408a89830d62167c6798ad5065204bc24e8e230a32319466d827e81fb220412a821481a7033406581c1037203840ac8a28816f02dc06988d6806309241a880211c8238c401784c90666065c07e8e6f13061ac46798f831e1a0ca424e8271006103f60408015021a056c42d8735013a0ccc1b885fd01fa394c02880488103008400a87351c8238c401784c9013a0ccc0868d2309ca029c65c85031e1a0dc4040819f1932394c07eca0912fa092a05ac1750371020656a886e802b00847208e31005e13240b78333032e0fb41128e8b04ee009469180fd06d60dc42728cb9002a029c5158081050e)))) (q (q (ReplayFast.packedGroup 6 0x44c0a481890ad60e4a002c415025e07040028f0b022606e40d982e11ede0c7401686cc84cb04a413241eb819a2c0c0ba8a05157207ac55b402f860600ba0dac56b036906ae0d58b6118b90906066824104a5097e12f82690cc22a4a134c44f06c5097e53f8a9908a22a5a117c3490f69085e09781131ead06fe51981bf061e0ec20fcc191005a26820fbcb710235078e58181f683a3053409241c9853200920e2c41f0b7e0be20e1c135144906fe5098a0f068a28520dac05f02520502083c12f020e120a0d2c907048a07440bec17502f903067948cad05c203020c9c8990cda07120c2c24f056209320bdc23904a505c606d83eb0771034e0138ced01a634b20aec2eb0b2a0ba2080c101183905060c28141068e0c3c5ad40058ad600140ae841500f2017a002c15d082a0cac002832282bb05741b88415176204bc0dc81b3070d057671b8ad705e105060a0818481a303440ae844f08a22c7a0aec6ff163505065c1834d16b904d60fc830f06822d9a03ac04d15a601d2060c6cd1d21023e0018391027e036c14e801f083a2cac19482690dda0352010c0f50792023c0108007048a037c0da80c10ada040e70f85d48043001c0c6806f00060e440a388c7002a008419381230946057207ac0df00de000c1c8813f036611940a380f481f30d4408a82430cd60dbc01784aa81eb04fc08d81b3079e05c42b6846281bf000c1c8813f079a06cc2328463028e370206ecb0305d9007e2b5801f00060e441ce401f81ea00b400f838d015215b206ac13f146211740d0401f805a16c470181030152000c1c8806108d205fc0a0828f003e035456e8b8f085e2e0a06ac33904be1e3476187f4812f032c0ba8b0315722acc0f98ad0808b064c0e1841d082a0fac15a401f8f523b0c40b4003800e0b5c00f8003008a158406e809700ea00ac1c581f3165d025e0038b4b0ac20f3c09f811b05ce12540d380050616049414c808f00c211340b18b7501f22b640bf81b503da2cf40f180d516fa17ac1d3809681bb007c00182d716b1025e003818b018208bc6c34045803e000c16b8097008a0f145b2404581be01bc09f811b05ce125c24a81a7000a0c2c0928299011e001c03080451a5e062c51880dd007e14dc6f682751c3e3114629403f807e035206ec1a70196092410f8b32808b037c0bd83cf072e04fc08d8497024a05fc0da8045049a17ec2b685c7042e387a022c17f01be06cc0bd836100de0a640478007089a058c0d2812301ba2bec5a08b4f1706011414a8134834b04fc08d82e7092e12540928587050609cc1018d4e82f701bc09f811b05ce125400388c7002205ec12281c9050608ba06fc3cf072e01bc09f811b05ce125c24a80050532023c00380df028e231c00881b506aa17d40bd81a5055a06fc1ea8285045d06fe09285eb0a760dbc10741a586aa271c2eb812281bf06cc1b08007146d025e00f800305ae04fc08d80a9012e372c1af4097836604fc23182bd0739007e16b804d00a201b405481bf0739000e003800300de02a4015801f18fa372c2ea401f9faa001c0378280800701d41e183cd00062da40b1844d000e0b5c0bf801f1462051c09f809703e62edc0f68bd5039635cc47d82390942142c4628394812f058c226800705ae05fc00f814716ce03e40f68ae714322bb42db81f315d619dc572401f97c62f945f380f915d1000e16b8075079a0f0c047800702c6062c19e8e1101be007c0018b48803f01d41e18327094612440108469000e062c0c680c10566007c367829b034a025a06fc0df17fa148c60a40df8a3a146c5ff4003889a2cec0f68bfd18222c8460a8045052a10ac06f81350d66000c63f8356867b01d41e683c305ae001c1cf833d07422e8c5dd81ed17590e8603a83c3000e0e840f98b48867b0f0c0108915064e128c19e8469000e062c09f829d079a063404780c11b0e080c36783a70a7618642cf82450c4d0e9e1428dbc874301d41e183cd16d10e7e1e18021122a0c9c21184a308d20b5c1e6818d011e001c1d083a717fa30445f381e517ae03046c382b30406359c1cf8c14874f0f0c00383a703e607a45e443a78786008448a83270846128c23482d7031a023c00380c11b0e0acc1018d6703e62f8c5f2839f17d10e861e18021122a0c9c21184a308d20b5c1e6818d011e001c5db8bb917762eb40f68ba30182361c15982031ace2ef41cfc42b10a9023e09f812f032610745948b2b063a023c03a42d7827e0b5c0c98b291bb10b5e016839f0a7208b416b439f87362cb41cf839b000e2d221cfc103073607cc5b4439b805a014434c40d58f52210c06a8768837f11a42a6813f037d0e2e5f7834517d90de61e882f28343036c0ce8c5e8293107418e4005841a0b9c06d8083041a064c0028379024a15f402f817f0342351410680db05ce064c14c8b7d0ed2210c28f8852800b0e2c2978149000a001c10680db05ce064c1cd8ba70b410e6e4ab800487170524002800712ae0a3a0a4c20d01b60b9c041820d0326001400388c701b605240d9835f00de0d8472a85d4800b06240a0838b032608340028f5103260ffc5d0438b841a036c173808300bd0de601b800486eb049416383c116bd0406609833b14e100860808020835706ac010436787da0082039c07300410d861ba802086bf0e84010433d86f20082098c1310041) (q (ReplayFast.packedGroup 6 0x8541a98213026e0064706801d1de209140bd859f10be212c2c0827e803b004400681d3025200bc05b800b004a0e3c091850f03223c84704401b84fa004400681d3025202dc005802500360b7c0448e2b0322063c057886b060200dc09c80950116032c11c8a2e8037002c2fe82f5002200340e98129005e02dc00580251bb6006c0c8818906da0da4569801d1f2e007c0fa85d91e420c642bb821a803f02dc0e981291bb600745c88cb313250076011885f0ee63a54425401b8022002c42d804901c2058400ac0591325003600580250022003409283bb002a0b8400d813b191600741d180091aa2087403d8992803b142c4ee899280370da41b682df05c2049401782f50016322c008805b0746144c2858f210632006410a8ad3039e264a00cc0850466032200ac00d0016322c01280110322063c070805b08c200540b08353042639f40918035145d00561a782bb05fe38aa006c00b1916009400883710322063c070805b08c2003406d812902da017c192816106fa1494091400d80160dc40c7805b07461444289846105920644070836f06d6322c008801500be00bc07f8115001a05840cc82150fd212ac213800519223874603400d8a1600440cf85250576006415281751606003455b81ef140900667a881cf1a3500560058371031e016c1d1850b032200441dd8037071e001403b8d1a8023006416f8011031e002c0128143032215ac00a801b04220ddc3e6401b86de32bc69f8231048a14ac1e8802f025203dc05782a8802b005400c82df0ad6002c012834f011238ac12d82ff015e0aec6ad81de8033004400580250ad6006414e8129013a096c09583d1064a0dc41b7852b0322063c69f80e102c2048c0c7805303a22d4c06081eb048a0a9423e40198ad6002c0128019024a0f1c00d801d034a06ec23581f5018208740ef8f5119c2007c09189e6803f002c0128f5119c2048c78b401d8016009400d82db047a08541a9813d0106356c73e801d048a010c719803b030209e200ec2491de20cc47958cf4803702bc0558245034a33e410a401986e20644077814d0016216c00880250032091400d4019802a36d40ba82a10031005600583ac802300542a7800b002200740c7401b90be08a42a18772802315ac1e0800b035215ac1de83c103a2030413b854f05c2002c09d8d510745002e008856b0022018c433801f05c2002c795837106da0da417a8375003606940188eef138a0922005c011003e0b8400580211c660dc4018c0a7044a04941ba80af078e01c2010c01110ce069200fc01101be064400f8551004200d43e640218022007c2a880df1046004400f855101be219c122890703d5007e00885670a5a037c0c7814702e61f32008c01500ce065400f80a90022051c010401f80ce065400f8003072204fc0978005083a362c194817f1609007e0338007011e007c057821f048a32242ea401f80ce007c037806d0146000c1c8808f00c2065443380bd048a032c16a8031064e3ba40bf803e817b019c047844d02c6092401086e702fe0e9200fc01f00cd028e04788e5079203d2033c06705c2028c6ed82df06e20b1c24883611325028e051818900ce0b7c05b8c7d05c2264c1b883691c6a0bd40cd8e730379028e05b8867017a049c05140bd80ce036c1b882c680cf018c09f8191031e05140338005065e161c06a80db014e0684163845b017a02dc182826a81ab03540338005020e064417d80b71c1a3e1c05e8faa81ab063c093886701470e443da85c31095019e03380a3031e051c0c88195027e03541c481f106660724112836702120dac08e40d581c204fc0918037006a02dc22d81cb145d019e0c781470322044420e813f0396019c3e640a3831e05140c880e100c604fc05180a701c6044406a40e3824600dc0a040bd831e051c0a2819100c6219c09f810f0b0e067407180a7034202f422d8203016e1c641c6850b03c228ba071c191031e0514087814701c602dc706838f0a1607843e640e380c6063c0c881450b0e041c0ca814710ce04fc22d839701c638341dd81e114a1038e0ce832f00be0454255824700ae0f8412c80e31f72145c29d859f048a384c0f54107882a0c6a05ec13f014e068406680cb02ea2c0c22d8acd05822812031c495005e083200dc125041232940cd400d842a2c0c568400580c6044c002813b017a0b84366800d00da04c40c181791bb226641e68107029217742f289150366091400d80cd030e17f42af8517040e15f43b9885f09820cb40ba86d881f72bc46118bf9184203ec60541b385c20cbc427898d008609220bcc005017a0b8400686cd065e044c09d812f02da08340bc884f04ae26320bcc005017a0b84366806d022606cc18e8dc9025e11142f28217041a05b4098818d02f204ec122801b019a061c2fe898d0abe0dac073820082770a24003818a817b0014089826500c620d43b980bd03220b1418f83650d0219340ec40bd800a044c0bc80070c4e2e7c1274005800a0704089813b000e07e2002c1c1000a3c2c05e83f5036504ee089819105c2062413486ed0ad600140e08385037203fc13980d581aa04ea139ce2d026b04d45128b8306762da2134c56b022604bc1638273000e0ed41344273825e0b1c2b586cd199a09a65c68b9306722dca0e0c113063a06cc0e08fd50382044c0a483a88383) (ReplayFast.packedGroup 6 0xcdc5bc82e480030e6c64e802f000228cc0188e451c5a216c00d830f052207a41468a38806332741cd88e3145e0fdc1fa83eb01b604fc01d81ad0072061445b82ff0526142c181827b09560e341618a2f006e00c47a8823505c500ee127803986e20482018c795066e07f445b8ef1042a078a000c02f07d6000411685390072376c0e688d90a2e1564018813f04f60dec76340318736216c018800b0e6a01ac1a1834b14d100c671688fd073632740c28309006203fc00280b10e6900c61f5843d051100be01780310a7200d64628286806332741cd8992805f0e6c64e80c503b5008e298857280430dc4092401f82fe003a00dca330762114c5398bdf03ce2f0a007c00f00c2004c1178d4d0f69004e0058834801f04ac2de800b049900362b5829e8017002c006800f03a200940308013025608f410a816d057e05fc05980db01a603645428b750ee6217c324809302162112009c00b001a003c0e8802500261bd42b58db50796217c00f877300360914483817c803f069c2be830b1106241c08c4013801e0744005802503460914009885f0ee60a5c00dc8bf0fbd004e00681a3048a001c0098d6d18ca040a009c00f16f5004606d811a801f0034003800f029a08140fa833512ae0dcc1a8826d11f60c5408285d4801f002c0068025000e216c007812907860f340088331065e373c08c86e7015e167c5438a9508a2299c2278a7d056e2e52008c011001a003c1e683c30792002c42d8e2b002605fc0764013801a001c74f826d048a38ac005885b019617f40104011801e04a4006818d005e001c1b5836f01fe045400d801f05fa0c3400889150e16039c0c5401181fe00bc006800f031a0dac1b78129022a006c00f82fd061a0f0c037800b10b60094009801102fe048c29980ec802303fc017800d001e06341b5836f0252045400d801f05fa0c340088215079a0f0c1e4800b10b6001c0c5898d01ee14cc1578021048a373c2ea4021819a2c0c0ba8aa1159a113c07d401f801a0634003800b003e2454213802119bd007e07280e90315006e1b7836b001a003c0c6802f003e108400d8915063200860ff82030491007e0028115001a003c1e183c90016216c18e844102fe02fa00dc30d0022003400783cd0252002c01284a10842245404580af048a087c0668215001a001c04b4011822a03fc1b7836b001a003c1e6806f031a01b4017800b000e006418c801101963b6c6708245047203e42e48427000a07742ea40118016067c11e81371356021c25580eb0b920014213400f801a002c017856b082a036c666800f0a1e00440cc812b047a08541a9831700320dbc18c8133000a253c1f5839c802315ac20a800f001600346668c5b002203740068c5b00220e0c1fb853508ce380c005800d004a001c1248dd903f20cc411589611aa10046632800b001a33342b58025000e0e7401683831c0614d46ec81f91b3235441528dbe801f002c006856b199a001c0078011033e316c00d81d7073a376475f81d50aa60a9200dc01b16062a8419c8aa680370334581817515990046007800b001a15ac20a8ccd10b60e74017800d005a0e346c783eb000a00440cc8020802300340058ccd0ad6004412280750bfa006c12f4011801a00b46cc800b199a03342fe855e801f002c006856b199a216c0078011003e00b46c7899b04bd008606d812b042a0d4c18b84ab00320dbc0ab401f801a002c1d44011801a002c666856b000e17f42fc834f073a0974016838d1b3201040e2400f882a0034005801f001e316c0cf85fc801f15ac20a808d001a002c00f800f199a001c1ce802d07d636640088c5704920d44121401180160c1c180831306e617e42e282b4801f002c0068ccd0ad6001c198801111b20e7428b802d07d60fd42e2800f045606b418982b506e5007e046800b001a33342b5800700360cc412280cd11b2145c1ce802d071a0fac1fa81f9083e003c1158ce90595006e0058025002b1f7c04887728023002c12285b4801b00440068141002a00341b88125082a0b8400883f51bb607d400d8ce917220624659826e8037003400a8371024a105406d800b10b60b846ed801b024212644e88011088a0604024801d9916264a00dc00b002a00341b882e1004a004404d8069059d0056006800b004a00440c8818f01c238b40e980b7082a0fac1fb8ce9006e036c007801502460cbc1358fab01fe253a00ac011001600340c78e2d03a600bc05b8191002a04ac1a9801e802b0044005800d031e38b405b81910872074c20a802f01c2006c07f80150185006e00680110016063c71680b703a610541f583f7032200dc00780e1002a058400d80891c0e28ba00ac00d0022002c0c78e2d016e074c20a83eb07ee064401b800f0029006e5228c9102960922007c0db1c06001447f400d80160094008800d03a602dc017812900360dc41b5836f01fe045452a8191031e00dc070800f0246007c36b801c803f00dc0cc82150142099a00ec011001a02dc00d83710322002c012818f01c200dc0e9812906de03fc08a8a55001e048c21c836b005e007404a819d05fa0aac3e6401d82c20164517400f80160014706838f05160944286894f0fd20f8c10a800f02c1006e008800d03a604a405b801b000a0b8473e8e0d14aa3e1a00dc2f5002200340e98129016e006c0cf82db047a))) (q (ReplayFast.packedGroup 6 0x1410a832f0032232c14e86ec8003000c16d823d021a002c0cc80110002005a008c005003a05dc039806b0022216c1a18a22802f002c08f85eb100e03cc56f80fd10aa35ac42f400185b6007410a835303320cbc0008019124100260078009002e209200fc00f106a013c00f885f0ee61aec3ef401f801e20d412281a2803b0024425401b868606dc1688b66801f0024007884a802f036c00b400f81b6003c1ad80178c4e09c2007c85f13b21ed2004c00500120e24027862702410026004885f05de3a543a84009801e005c04c87dd048a20cc1eb89af00121eca00bce95001f0f941ed87710b02005c122875b13b20fa40078740802f167c05782f6802b0014090401385e610ec0a04011800a01cc02281b4801f0f947bb83210d921bf434388bb0e6a067c166835d0ead00160078005009e004409f80050006216c00a812d01ad0046002800f048a001400184d711261fc2002c12b0f6a00140098011063e135c36e4011827e00140128772800b004400287348023003c0198834801f04ac3da40098166094a002c2d91069000e00587348003000c0008008800715ac002806906962892000c0db002204a40b68003002e0044002800102520de41c0800f013a1cd400d802102d1006e39a815b042233ec010815e802f029c008c56b001f001400080b701b6004409f800f048a21e401c8d1a8023001400081d30252000c39a885b00d60d62007c0050002074c0948003001e1c541a580cd0201003e002800103a604a403581d30252070a004c00300120ba4175812901b609341278011001e001406d84a9002e15f44368407043e033a007c24d049e07f41aa82551b02270c24e8627022d00260028001013a04a4007824d049e0044004837f003a237c00d401d849a0d5412785670a9a234c0d581b8803728bc01d8c551bb50026007824d049e0044002812900122942008c129000a000411d81d711b2145c1bf8378801f000c0b38005001e01940018734801f04a4525400581b6000c00380051e3a003c32b820d02b2065a002c003002200040028f1d04c601e400383cf06fa216c39a8b7508de1ea40968af6800b000c002800700620004001800f0022012c00d86931e3a216c13180808037000c002800701b6149c0fb4011827e000c0038010801f000c00380db041a003c001800701b605b2007c003018e000c03c800700360014007801d080a0c4412785970936014200ec0db1ad207da007c003000a003c03c8007048a0d440d3816b0616009c7768527008e36cc6e683331cde0a94107814d029d006e000800f00063c74131800700f20f3c3fc8dcd06fe216c00e89570069003e00180070042093c001800701b605b400180c7001e001c024400f80063c74131800700420004007823f1ada35d40ae400f800e008442d820b00f20f9446c800f000a002417482eb165e0d541308193030a35f4068400f800e008403c83cf0ff20dfc6e68517030a157c1aa85fc800f04a403c4005879601e2001c001000600140948007079e0de40048e20800f0014094800300462ce400140058006001c6ed80051c05001e00080030ad602dc0158007003e2682001c02f0006003c00d83cb0ad5006e005824f0036089c018c1a7062100be0008003005e0de42958d3f02a900be001800f825215aa001c0010006003c0e983f7016d003e001800b01b6009c003801f001e01341518129031a0a740b6849d19d609341278223148a039c64985d4803b02ec018802e800700040018007003a1752018c1f303da2e946d78ba2805f00bc05a81e517b611445eb402f977e2eec2288b0a803b00740008129079e0dfc001818d00da1fe4005808f10b6001c126824f046208dc11c8a4500622cbc2ad803d03e606c403e802e807b023c42d81af01e200be07381c7050d00760008003003e001c0fc839c8007074c09481348003036c00081290006007401e800b02da00fc2aa855d049e00bc20381ad00ae0612017c001025200f4005824f0b2e00ba01fc03d00160004020837f003a04a4018824e807b0004020837f06fa0e6c00e8129007a00c412781f1053a04fc1d181650e6900f6000801d007e01041cd855d0079014631382dc8083000400e80408093036c10640418252069c0b5403f8a9e0ef46a4816e807b000c4c9401d807a0074127403d801600f402886d4807b00f4001800104b60a7402e8371145d00f6000854f0ace0ef409485270079007600e80010252089c01ecb71053900ee05688ed12be079c4bc401d8736000c00083bd01b604a4052809f06fe0fc400e813f1e0a0e6430189428063036c28b858f1f6100be00581b880470314143401b81b607da001c001000604a406d854f077a14b428b83dd09f200f4188400380020e4400d8051077e00ac7a780030746142c00481cc80370004094805f06fe0e044628677050d0026110821f02dd00060048a4d0ad600040a04009800215ac0048391003632744c9401b800601e2004cc9d199a3914716885b037e28cc00d8453068a0c3c52d40019a3a0e6c64e80010aaa364c6c28023001200bc01888e3007631941c6403b827e0e0c32a841d0c060ff2018c5391c06231432a402f9b0a00246c9813f07363274017822d05a6237c03d89ed049500be1fb853f1b0a016c6c9813f0736327406d88e3145e05c401d8039116e) (q (ReplayFast.packedGroup 3 0x400480050c0e0cfc00680070432058c0cc824d0b7a094c488807f167e057a003c24102c60294003809f02ea2dec09483f7170e0d0c009885b10c20542006c33f0c0e0034049884b049a001e0b1819904a608cc0fd8b3f169604a400383d8801b09040b18199151a05d4129823303f62cfc540400b8002093a004c0030002002415c800b0e6a1a6c0028253053a010c47e856b073a00b409a400b84a602cc41a8773135e212a004c0010499000e0048001800a002c086823d05b6000c00e80010022003400b812902ee201c0798ad8802f000c000815310b60d4c00d400d800a345408f8029006e05dc009800c8023) (ReplayFast.packedGroup 1 0x1106a000c173814d0029000600087b5000a02e4271887b1875001600087b5000a01540074005809e20d2001c01f00030a9c3b980030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21425 : (runProg 6 (evenMask 217) (s21425,get4 s21425 0) p21425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u20 := (R (R (R (R (R Z5416 u60 60) u63 63) u84 84) u124 124) u127 127)
  have good : Claims4 f s21425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5637 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z6735,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z7739,Z1971,Z1971⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z226 65),Z5994,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R Z6935 u16 16) u80 80),Z1349,Z1349⟩,(R Z2268 u60 60),Z3615⟩,⟨⟨Z489,(R (R Z6236 u16 16) u80 80),Z489,Z489⟩,⟨(R u93 Z1486 93),(R (R Z7304 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2483 u80 80) u108 108),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z594,(R Z6448 u64 64),Z594,Z594⟩,⟨Z1751,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z1751,Z1751⟩,(R u56 Z2748 56),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5707 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2116 109),(R Z7828 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3209⟩,⟨⟨Z290,Z6034,Z290,Z290⟩,⟨Z1391,(R (R Z7073 u16 16) u80 80),Z1391,Z1391⟩,(R u109 Z2322 109),Z3677⟩,⟨⟨Z509,(R (R Z6294 u16 16) u80 80),Z509,Z509⟩,⟨(R u29 Z1504 29),Z7364,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2528 49),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R Z694 u16 16),(R Z6542 u108 108),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1815 u97 97),Z7490,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2785,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1184 88),(R Z6811 u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R Z2183 u108 108),Z3335⟩,⟨⟨Z340,Z6114,Z340,Z340⟩,⟨Z1411,(R Z7138 u108 108),Z1411,Z1411⟩,(R u45 Z2339 45),Z3759⟩,⟨⟨Z545,(R (R Z6332 u16 16) u80 80),Z545,Z545⟩,⟨(R u93 Z1536 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2578 49),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z883,Z6588,Z883,Z883⟩,⟨Z1850,Z7552,Z1850,Z1850⟩,(R u113 Z2927 113),Z5443⟩⟩,⟨⟨⟨Z141,Z5954,Z141,Z141⟩,⟨Z1307,Z6850,Z1307,Z1307⟩,Z2235,Z3456⟩,⟨⟨(R u65 Z434 65),Z6180,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1451,(R (R Z7200 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2395 45),Z3842⟩,⟨⟨Z564,Z6386,Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2628,(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6640 u108 108),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u109 Z1917 109),(R Z7622 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2990,(R (R Z5508 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5652 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u81 81),(R (R Z6764 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1975,(R Z7752 u108 108),Z1975,Z1975⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z239 65),(R Z6002 u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,(R (R Z6940 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2302 45),Z3620⟩,⟨⟨Z496,Z6256,Z496,Z496⟩,⟨(R u93 Z1491 93),Z7309,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6508 u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1760 u97 97),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2759,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5735 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z6789 u16 16) u80 80),Z1140,Z1140⟩,Z2136,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z294 u72 72),Z6058,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1396,(R (R Z7078 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2326 109),Z3686⟩,⟨⟨Z516,(R (R Z6306 u16 16) u80 80),Z516,Z516⟩,⟨(R u29 Z1508 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2550 113),Z5036⟩,⟨⟨(R Z719 u80 80),Z6552,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1821,Z7496,Z1821,Z1821⟩,(R u56 Z2794 56),(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5814 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R Z6817 u64 64),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,Z2187,Z3393⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6136,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 Z1415 20),(R (R Z7151 u40 40) u64 64),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2359 109),Z3763⟩,⟨⟨Z550,(R (R Z6344 u16 16) u80 80),Z550,Z550⟩,⟨(R u29 Z1556 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),Z5093⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6600 u64 64),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1857,Z7579,Z1857,Z1857⟩,(R u113 Z2939 113),(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5964,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1327,(R Z6863 u108 108),Z1327,Z1327⟩,(R Z2239 u108 108),Z3464⟩,⟨⟨(R u65 Z447 65),Z6196,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1464 u84 84) u124 124),Z7239,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2421 109),Z3854⟩,⟨⟨Z573,Z6410,Z573,Z573⟩,⟨(R u88 Z1637 88),(R (R Z7455 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R u20 Z993 20),Z6668,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1948 u40 40),Z7702,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2994 u124 124),(R (R Z5569 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5669 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R Z6771 u40 40),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7776 u108 108),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u8 Z261 8),Z6012,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1358,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R u109 Z2314 109),Z3637⟩,⟨⟨Z500,Z6276,Z500,Z500⟩,⟨(R u93 Z1495 93),Z7344,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2511 113),Z4973⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6518,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1765,(R (R Z7477 u16 16) u80 80),Z1765,Z1765⟩,Z2777,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5742 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1175 88),Z6795,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2156,Z3317⟩,⟨⟨(R Z299 u72 72),Z6078,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1403,Z7089,Z1403,Z1403⟩,(R u45 Z2331 45),Z3725⟩,⟨⟨Z524,(R (R Z6316 u16 16) u80 80),Z524,Z524⟩,⟨(R u93 Z1528 93),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2554 113),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z746 u16 16),Z6562,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1828,Z7516,Z1828,Z1828⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5842 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z6838 u64 64),Z1254,Z1254⟩,Z2198,Z3412⟩,⟨⟨(R u8 Z354 8),Z6155,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 Z1421 20),Z7159,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2363 109),Z3773⟩,⟨⟨Z556,Z6352,Z556,Z556⟩,⟨(R u93 Z1581 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2605 113),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R Z934 u81 81),(R Z6612 u40 40),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1866 u108 108),Z7583,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2956,(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5974,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1336,Z6870,Z1336,Z1336⟩,Z2247,Z3531⟩,⟨⟨Z471,Z6212,Z471,Z471⟩,⟨(R u29 Z1473 29),Z7288,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2457 u16 16) u40 40),Z3868⟩,⟨⟨Z580,(R Z6420 u40 40),Z580,Z580⟩,⟨(R u88 Z1650 88),(R (R Z7459 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2682 49),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u20 Z1003 20),Z6690,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1957,(R Z7712 u108 108),Z1957,Z1957⟩,(R Z2998 u124 124),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5695 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1124 88),(R (R Z6780 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7797 u40 40) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3199⟩,⟨⟨Z267,Z6022,Z267,Z267⟩,⟨Z1380,(R Z7020 u108 108),Z1380,Z1380⟩,(R u109 Z2318 109),Z3644⟩,⟨⟨Z505,Z6284,Z505,Z505⟩,⟨(R u93 Z1499 93),Z7351,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2523 49),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6532 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1800,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R Z2781 u120 120),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1180 88),Z6804,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2171,Z3325⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z6094,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1407,Z7124,Z1407,Z1407⟩,(R u45 Z2335 45),Z3733⟩,⟨⟨Z541,(R (R (R Z6324 u16 16) u80 80) u108 108),Z541,Z541⟩,⟨(R u93 Z1532 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2558 113),Z5058⟩,⟨⟨(R Z772 u80 80),(R Z6576 u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1838,(R Z7532 u108 108),Z1838,Z1838⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z5434⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5860 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z6842,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2229,Z3434⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z6170,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u20 Z1430 20),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2383 45),Z3827⟩,⟨⟨Z560,Z6366,Z560,Z560⟩,⟨(R u93 Z1593 93),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2615 113),Z5141⟩,⟨⟨Z981,(R Z6630 u108 108),Z981,Z981⟩,⟨Z1871,(R Z7606 u40 40),Z1871,Z1871⟩,Z2978,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5986,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1344,Z6923,Z1344,Z1344⟩,Z2257,Z3564⟩,⟨⟨Z483,Z6224,Z483,Z483⟩,⟨(R u29 Z1481 29),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3877⟩,⟨⟨(R Z588 u16 16),Z6428,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1736 u33 33),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2726 113),Z5211⟩,⟨⟨(R u29 Z1044 29),Z6704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,Z7728,Z1966,Z1966⟩,(R (R Z3046 u124 124) u127 127),(R (R Z5605 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5640 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),Z6742,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R (R Z7741 u40 40) u108 108),Z1972,Z1972⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z227 65),Z5996,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R Z6936 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2297 45),Z3617⟩,⟨⟨Z491,Z6244,Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2484 u80 80) u108 108),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z599,Z6496,Z599,Z599⟩,⟨Z1755,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1755,Z1755⟩,(R u56 Z2749 56),Z5225⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5714 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z2121 109),Z7838,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3306⟩,⟨⟨Z291,(R (R Z6042 u16 16) u80 80),Z291,Z291⟩,⟨Z1393,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1393,Z1393⟩,(R u109 Z2323 109),Z3679⟩,⟨⟨Z510,(R (R Z6296 u16 16) u80 80),Z510,Z510⟩,⟨(R u29 Z1505 29),(R (R Z7370 u40 40) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z5014⟩,⟨⟨(R Z695 u16 16),(R Z6544 u108 108),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7492,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2786 u120 120),Z5283⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5799 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,Z6812,Z1200,Z1200⟩,(R Z2184 u108 108),Z3337⟩,⟨⟨Z343,Z6126,Z343,Z343⟩,⟨Z1412,Z7139,Z1412,Z1412⟩,(R u109 Z2356 109),Z3760⟩,⟨⟨Z546,(R (R Z6334 u16 16) u80 80),Z546,Z546⟩,⟨Z1553,(R (R Z7419 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2579 49),Z5071⟩,⟨⟨(R u20 Z894 20),Z6592,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1851,Z7555,Z1851,Z1851⟩,(R u113 Z2928 113),(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5956,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1321,(R Z6855 u64 64),Z1321,Z1321⟩,(R Z2236 u108 108),Z3458⟩,⟨⟨(R u65 Z440 65),Z6182,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1460 u84 84),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u45 (R u39 Z2397 39) 45),Z3843⟩,⟨⟨Z565,Z6392,Z565,Z565⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u56 (R u20 Z2647 20) 56),Z5158⟩,⟨⟨(R Z988 u81 81),(R (R Z6652 u64 64) u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7688,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2991,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5660 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z6765,Z1095,Z1095⟩,⟨Z1976,Z7764,Z1976,Z1976⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z244,(R Z6004 u108 108),Z244,Z244⟩,⟨Z1355,(R (R Z6941 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2303 45),Z3632⟩,⟨⟨Z497,Z6258,Z497,Z497⟩,⟨(R u93 Z1492 93),Z7314,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2506 113),Z4959⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6510,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1761 u97 97),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2768,Z5238⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5736,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,(R (R Z6791 u16 16) u80 80),Z1146,Z1146⟩,Z2150,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z295 u72 72),Z6060,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1400,(R (R Z7080 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2328 109),Z3688⟩,⟨⟨Z518,(R (R Z6308 u16 16) u80 80),Z518,Z518⟩,⟨(R u29 Z1509 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2551 113),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R Z720 u80 80),Z6554,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1822,(R Z7500 u64 64),Z1822,Z1822⟩,(R u56 (R u39 Z2797 39) 56),Z5296⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5815 u60 60) u63 63) u124 124) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z6831 u40 40),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,(R Z2188 u108 108),Z3395⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z6142 u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1416,(R Z7152 u108 108),Z1416,Z1416⟩,(R u109 Z2360 109),Z3764⟩,⟨⟨Z551,(R (R (R Z6346 u16 16) u64 64) u80 80),Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2602 113),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6602 u40 40) u108 108),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1860,(R Z7580 u40 40),Z1860,Z1860⟩,Z2942,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5966,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1328,(R Z6866 u108 108),Z1328,Z1328⟩,(R Z2240 u108 108),Z3467⟩,⟨⟨(R u65 Z452 65),Z6200,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1465 u84 84) u124 124),Z7260,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R (R Z2433 u103 103) u127 127),Z3855⟩,⟨⟨Z574,Z6412,Z574,Z574⟩,⟨(R u88 Z1641 88),(R (R Z7456 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z5176⟩,⟨⟨(R u20 Z997 20),(R Z6672 u64 64),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1951,Z7703,Z1951,Z1951⟩,(R Z2995 u124 124),(R (R Z5571 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5677 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),(R Z6772 u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2067,Z7783,Z2067,Z2067⟩,Z3183⟩,⟨⟨(R u8 Z262 8),Z6016,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1359,(R Z7002 u108 108),Z1359,Z1359⟩,(R u109 Z2315 109),Z3639⟩,⟨⟨Z501,Z6278,Z501,Z501⟩,⟨(R u93 Z1496 93),(R Z7345 u40 40),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2512 113),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6520,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u39 Z1770 39),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2778,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5750 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1177 88),(R Z6799 u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2158,Z3318⟩,⟨⟨Z300,Z6080,Z300,Z300⟩,⟨Z1404,Z7091,Z1404,Z1404⟩,(R u45 Z2332 45),Z3726⟩,⟨⟨Z531,(R (R (R Z6318 u16 16) u40 40) u80 80),Z531,Z531⟩,⟨(R u93 Z1529 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2555 113),(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R Z747 u16 16),Z6564,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1832,Z7517,Z1832,Z1832⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5850 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z6839,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2199,Z3413⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z6156,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u20 Z1424 20),(R (R Z7173 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2364 109),Z3813⟩,⟨⟨Z557,Z6358,Z557,Z557⟩,⟨(R u93 Z1582 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2612 113),Z5127⟩,⟨⟨(R u20 Z941 20),(R Z6616 u40 40),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1868 u108 108),(R Z7587 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2965,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5976,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1341,Z6872,Z1341,Z1341⟩,Z2249,Z3534⟩,⟨⟨Z475,Z6218,Z475,Z475⟩,⟨(R u29 Z1474 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2458 u16 16) u64 64),Z3874⟩,⟨⟨Z581,(R Z6422 u108 108),Z581,Z581⟩,⟨(R Z1655 u80 80),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2708 113),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨(R u20 Z1004 20),Z6692,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1961,(R Z7716 u108 108),Z1961,Z1961⟩,(R Z3023 u60 60),(R (R Z5586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5697 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1125 88),(R (R Z6782 u16 16) u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z7802 u40 40) u64 64) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3202⟩,⟨⟨Z281,Z6024,Z281,Z281⟩,⟨Z1388,Z7059,Z1388,Z1388⟩,(R u109 Z2319 109),Z3647⟩,⟨⟨Z506,Z6286,Z506,Z506⟩,⟨(R u29 Z1501 29),Z7353,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2524 49),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6534,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7486 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2782 u120 120),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5771 u60 60) u124 124),Z87,Z87⟩,⟨(R u88 Z1181 88),(R Z6805 u64 64),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2179,Z3326⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6102,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1408,Z7128,Z1408,Z1408⟩,(R u45 Z2336 45),Z3738⟩,⟨⟨Z542,(R (R Z6326 u16 16) u80 80),Z542,Z542⟩,⟨(R u93 Z1533 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2574,Z5062⟩,⟨⟨(R Z773 u80 80),Z6578,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1845,Z7533,Z1845,Z1845⟩,Z2893,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z6846,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2230,Z3436⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z6174 u16 16) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1440,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1440,Z1440⟩,(R u45 (R u39 Z2384 39) 45),Z3829⟩,⟨⟨Z561,(R Z6374 u108 108),Z561,Z561⟩,⟨Z1606,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1606,Z1606⟩,(R u113 Z2616 113),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6632 u108 108),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7612 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2979,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5988,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1345,(R Z6925 u108 108),Z1345,Z1345⟩,Z2260,Z3589⟩,⟨⟨Z485,Z6226,Z485,Z485⟩,⟨(R u29 Z1483 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2469,Z3878⟩,⟨⟨(R Z590 u16 16),Z6434,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1737 u33 33),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2731,Z5213⟩,⟨⟨(R u29 Z1050 29),(R Z6708 u64 64),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1967,(R Z7734 u108 108),Z1967,Z1967⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5607 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5650 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),Z6744,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,(R Z7742 u40 40),Z1973,Z1973⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z232 65),(R Z5998 u40 40),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1352,Z1352⟩,(R u45 Z2299 45),Z3618⟩,⟨⟨Z492,Z6252,Z492,Z492⟩,⟨(R u93 Z1489 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2486 u80 80) u108 108),Z4931⟩,⟨⟨Z605,Z6500,Z605,Z605⟩,⟨Z1756,(R (R (R Z7469 u16 16) u80 80) u108 108),Z1756,Z1756⟩,(R u56 Z2750 56),Z5230⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5722 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1136 88),(R (R Z6787 u16 16) u80 80),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u109 Z2122 109),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z292,(R (R Z6044 u16 16) u80 80),Z292,Z292⟩,⟨Z1394,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1394,Z1394⟩,(R u109 Z2324 109),Z3680⟩,⟨⟨Z511,(R (R Z6298 u16 16) u80 80),Z511,Z511⟩,⟨(R u29 Z1506 29),(R Z7377 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z714,Z6546,Z714,Z714⟩,⟨Z1818,(R Z7494 u108 108),Z1818,Z1818⟩,Z2787,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5801 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1229 88),Z6813,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R Z2185 u108 108),Z3339⟩,⟨⟨(R Z347 u72 72),Z6130,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,Z7143,Z1413,Z1413⟩,(R u109 Z2357 109),Z3761⟩,⟨⟨Z547,(R (R Z6336 u16 16) u80 80),Z547,Z547⟩,⟨(R u29 Z1554 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R Z908 u17 17),Z6594,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1854,(R Z7556 u64 64),Z1854,Z1854⟩,(R u113 Z2933 113),Z5452⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z5958,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1322,(R (R Z6856 u40 40) u108 108),Z1322,Z1322⟩,(R Z2237 u108 108),Z3460⟩,⟨⟨(R u65 Z441 65),Z6192,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z7206,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2409 109),Z3847⟩,⟨⟨Z567,Z6406,Z567,Z567⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z7453 u16 16) u40 40) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u20 Z991 20),Z6664,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,(R Z7698 u108 108),Z1924,Z1924⟩,Z2992,(R (R Z5531 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5662 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),Z6766,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z7769 u40 40) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3158⟩,⟨⟨Z247,Z6006,Z247,Z247⟩,⟨Z1356,(R (R Z6942 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2312 45),Z3633⟩,⟨⟨Z498,(R Z6266 u108 108),Z498,Z498⟩,⟨(R u93 Z1493 93),Z7321,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R Z615 u108 108),Z6512,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1762 u97 97),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2769,(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5737 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1167,Z1167⟩,Z2151,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z296 u72 72),Z6062,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1401,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1401,Z1401⟩,Z2329,Z3708⟩,⟨⟨Z519,(R (R Z6310 u16 16) u80 80),Z519,Z519⟩,⟨(R u29 Z1510 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2552 113),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z721 u80 80),Z6556,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1826,Z7513,Z1826,Z1826⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5816 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z6833,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,Z2189,Z3397⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6146,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1418 20),(R Z7154 u108 108),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2361 109),Z3765⟩,⟨⟨Z554,(R (R (R Z6348 u16 16) u64 64) u80 80),Z554,Z554⟩,⟨(R u29 Z1567 29),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113),Z5100⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6606 u40 40),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1863,(R Z7581 u108 108),Z1863,Z1863⟩,Z2946,Z5466⟩⟩,⟨⟨⟨Z176,(R (R Z5970 u16 16) u80 80),Z176,Z176⟩,⟨Z1330,(R (R Z6868 u64 64) u108 108),Z1330,Z1330⟩,Z2243,Z3495⟩,⟨⟨Z455,(R Z6204 u40 40),Z455,Z455⟩,⟨(R u29 Z1468 29),Z7261,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2435,Z3861⟩,⟨⟨Z575,Z6414,Z575,Z575⟩,⟨(R u88 Z1643 88),(R (R Z7457 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R u20 Z998 20),Z6676,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1954,(R (R Z7705 u40 40) u108 108),Z1954,Z1954⟩,(R Z2996 u124 124),(R (R Z5580 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5679 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1121 u24 24),Z6773,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7784,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3195⟩,⟨⟨(R u8 Z263 8),Z6018,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1368,Z7004,Z1368,Z1368⟩,(R u109 Z2316 109),Z3641⟩,⟨⟨Z502,Z6280,Z502,Z502⟩,⟨(R u93 Z1497 93),(R Z7346 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2515 113),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6524,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1789 u33 33),(R (R Z7481 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2779,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1178 88),Z6800,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2159,Z3319⟩,⟨⟨(R u8 Z306 8),Z6084,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1405,Z7101,Z1405,Z1405⟩,(R u45 Z2333 45),Z3729⟩,⟨⟨Z536,(R (R (R Z6320 u16 16) u40 40) u80 80),Z536,Z536⟩,⟨(R u93 Z1530 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2556 113),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z6572 u40 40),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R Z7521 u64 64),Z1833,Z1833⟩,(R (R Z2839 u103 103) u127 127),(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R Z6840 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2204,Z3417⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z6158,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1425,(R (R Z7191 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2365 109),Z3823⟩,⟨⟨Z558,Z6360,Z558,Z558⟩,⟨(R u93 Z1590 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2613 113),Z5131⟩,⟨⟨Z979,(R Z6620 u40 40),Z979,Z979⟩,⟨(R Z1869 u108 108),Z7588,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2967 u60 60),(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5978,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1342,(R Z6873 u64 64),Z1342,Z1342⟩,Z2251,Z3536⟩,⟨⟨Z478,Z6220,Z478,Z478⟩,⟨(R u29 Z1476 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3875⟩,⟨⟨Z585,(R Z6424 u108 108),Z585,Z585⟩,⟨Z1712,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),Z1712,Z1712⟩,(R u113 Z2713 113),(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R u20 Z1005 20),Z6694,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1962,Z7718,Z1962,Z1962⟩,Z3041,(R (R Z5595 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5705 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1132 88),(R (R Z6783 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2110 109),(R Z7819 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3207⟩,⟨⟨Z282,(R Z6026 u64 64),Z282,Z282⟩,⟨Z1389,(R Z7061 u108 108),Z1389,Z1389⟩,(R u109 Z2320 109),Z3672⟩,⟨⟨Z507,Z6288,Z507,Z507⟩,⟨(R u29 Z1502 29),(R Z7355 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2783 u120 120),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5772,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1182 88),Z6807,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2180,Z3327⟩,⟨⟨Z314,Z6106,Z314,Z314⟩,⟨Z1409,(R Z7130 u108 108),Z1409,Z1409⟩,(R u45 Z2337 45),Z3756⟩,⟨⟨Z543,(R (R Z6328 u16 16) u80 80),Z543,Z543⟩,⟨(R u93 Z1534 93),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2575,Z5064⟩,⟨⟨(R Z774 u80 80),Z6580,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1847,Z7536,Z1847,Z1847⟩,(R u49 Z2895 49),Z5441⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z6848 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2231,Z3452⟩,⟨⟨Z406,(R (R Z6176 u16 16) u80 80),Z406,Z406⟩,⟨Z1442,(R (R Z7196 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2386 45),Z3830⟩,⟨⟨Z562,Z6378,Z562,Z562⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7447 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2617 113),Z5146⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6636 u108 108),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u109 Z1905 109),Z7618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2982,(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z6927,Z1347,Z1347⟩,(R Z2266 u60 60),Z3613⟩,⟨⟨Z486,(R Z6232 u64 64),Z486,Z486⟩,⟨(R u93 Z1484 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2475,Z3879⟩,⟨⟨(R Z591 u16 16),Z6440,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1749,(R (R (R Z7465 u16 16) u40 40) u80 80),Z1749,Z1749⟩,Z2734,(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,Z7735,Z1968,Z1968⟩,(R (R Z3048 u124 124) u127 127),Z5623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1088 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1974,(R Z7748 u108 108),Z1974,Z1974⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z233 65),(R Z6000 u40 40),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1353,Z1353⟩,(R u45 Z2300 45),Z3619⟩,⟨⟨Z495,Z6254,Z495,Z495⟩,⟨(R u93 Z1490 93),Z7307,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2487 u80 80) u108 108),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R Z612 u80 80),(R Z6504 u40 40),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1759 u97 97),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2754,(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5724 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),(R (R Z6788 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R Z2133 u97 97),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z293,Z6048,Z293,Z293⟩,⟨Z1395,(R (R Z7076 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2325 109),Z3684⟩,⟨⟨Z512,(R (R Z6300 u16 16) u80 80),Z512,Z512⟩,⟨(R u29 Z1507 29),Z7386,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2549 113),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R Z718 u80 80),Z6548,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1820,Z7495,Z1820,Z1820⟩,(R u56 Z2791 56),Z5292⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5804 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z6816,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,(R Z2186 u108 108),Z3392⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6134,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,(R Z7148 u40 40),Z1414,Z1414⟩,(R u109 Z2358 109),Z3762⟩,⟨⟨Z548,(R (R Z6342 u16 16) u80 80),Z548,Z548⟩,⟨(R u29 Z1555 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z5090⟩,⟨⟨Z926,Z6596,Z926,Z926⟩,⟨Z1856,Z7558,Z1856,Z1856⟩,(R u113 Z2934 113),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5962,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1323,(R Z6857 u40 40),Z1323,Z1323⟩,(R Z2238 u108 108),Z3462⟩,⟨⟨(R u65 Z446 65),Z6194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u84 84) u124 124),Z7218,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2412 109),Z3848⟩,⟨⟨Z569,Z6408,Z569,Z569⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z5163⟩,⟨⟨(R u20 Z992 20),Z6666,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,Z7699,Z1943,Z1943⟩,(R Z2993 u124 124),(R (R Z5541 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),Z6769,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z7770 u40 40),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z250 8),Z6008,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1357,(R (R Z6944 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2313 109),Z3635⟩,⟨⟨Z499,Z6270,Z499,Z499⟩,⟨(R u93 Z1494 93),Z7326,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2508 113),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6516,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1763 u97 97),(R (R Z7476 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2770,Z5245⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5740 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),Z6793,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2152,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z297 u72 72),(R Z6074 u108 108),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1402,Z7082,Z1402,Z1402⟩,(R u45 Z2330 45),Z3710⟩,⟨⟨Z522,(R (R Z6314 u16 16) u80 80),Z522,Z522⟩,⟨(R u93 Z1527 93),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2553 113),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨Z722,Z6560,Z722,Z722⟩,⟨Z1827,(R Z7515 u108 108),Z1827,Z1827⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5840 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z6834,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,Z2197,Z3399⟩,⟨⟨(R Z352 u103 103),Z6154,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1419,(R Z7156 u108 108),Z1419,Z1419⟩,(R u109 Z2362 109),Z3767⟩,⟨⟨Z555,Z6350,Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2604 113),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6608 u40 40),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1865 u108 108),Z7582,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2953,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,(R (R Z5972 u16 16) u80 80),Z182,Z182⟩,⟨Z1335,Z6869,Z1335,Z1335⟩,Z2246,Z3528⟩,⟨⟨Z459,Z6210,Z459,Z459⟩,⟨(R u29 Z1470 29),Z7280,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2456 u40 40) u64 64),Z3866⟩,⟨⟨Z579,Z6416,Z579,Z579⟩,⟨(R u88 Z1647 88),(R (R Z7458 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2681,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R u20 Z999 20),Z6680,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1956,(R Z7706 u40 40),Z1956,Z1956⟩,Z2997,(R (R Z5584 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5690 u60 60) u124 124),Z35,Z35⟩,⟨(R u88 Z1122 88),(R (R Z6779 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7785,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3197⟩,⟨⟨Z264,Z6020,Z264,Z264⟩,⟨Z1369,Z7007,Z1369,Z1369⟩,(R u109 Z2317 109),Z3642⟩,⟨⟨Z504,Z6282,Z504,Z504⟩,⟨(R u93 Z1498 93),Z7347,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6528,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1799,(R (R Z7484 u16 16) u80 80),Z1799,Z1799⟩,Z2780,Z5259⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5752 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1179 88),Z6801,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2170,Z3320⟩,⟨⟨(R u8 Z308 8),Z6090,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1406,Z7103,Z1406,Z1406⟩,(R u45 Z2334 45),Z3732⟩,⟨⟨Z539,(R (R (R Z6322 u16 16) u80 80) u108 108),Z539,Z539⟩,⟨(R u93 Z1531 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2557 113),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z771 u80 80),(R Z6574 u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1834,Z7522,Z1834,Z1834⟩,(R u56 Z2841 56),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5852 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R Z6841 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2209,Z3430⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z6162,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u20 Z1427 20),(R (R Z7192 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,Z2382,Z3826⟩,⟨⟨Z559,Z6362,Z559,Z559⟩,⟨(R u93 Z1591 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2614 113),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z980,(R Z6624 u40 40),Z980,Z980⟩,⟨(R Z1870 u108 108),Z7599,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2970 u60 60),(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5980,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1343,(R (R Z6902 u16 16) u80 80),Z1343,Z1343⟩,Z2255,Z3543⟩,⟨⟨Z482,Z6222,Z482,Z482⟩,⟨(R u29 Z1480 29),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3876⟩,⟨⟨(R Z587 u16 16),Z6426,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1735 u33 33),(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2714 113),Z5209⟩,⟨⟨(R u20 Z1009 20),Z6696,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1963,(R Z7722 u64 64),Z1963,Z1963⟩,Z3045,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),(R (R Z6784 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2115 109),(R Z7821 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3208⟩,⟨⟨Z283,(R Z6028 u64 64),Z283,Z283⟩,⟨Z1390,Z7066,Z1390,Z1390⟩,(R u109 Z2321 109),Z3675⟩,⟨⟨Z508,(R Z6292 u64 64),Z508,Z508⟩,⟨(R u29 Z1503 29),Z7360,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2527 49),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z671,(R Z6540 u40 40),Z671,Z671⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2784 u120 120),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5776 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1183 88),(R Z6810 u40 40),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2182,Z3331⟩,⟨⟨(R u39 Z320 39),(R (R Z6110 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1410,Z7131,Z1410,Z1410⟩,(R u45 Z2338 45),Z3758⟩,⟨⟨Z544,(R (R Z6330 u16 16) u80 80),Z544,Z544⟩,⟨(R u93 Z1535 93),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2577 49),Z5066⟩,⟨⟨Z776,Z6586,Z776,Z776⟩,⟨Z1848,(R Z7546 u108 108),Z1848,Z1848⟩,(R u113 Z2921 113),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),Z139,Z139⟩,⟨(R Z1304 u81 81),(R Z6849 u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2232,Z3455⟩,⟨⟨(R u1 Z408 1),Z6178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1445,(R (R Z7199 u16 16) u80 80),Z1445,Z1445⟩,(R u45 (R u39 Z2393 39) 45),Z3831⟩,⟨⟨Z563,Z6380,Z563,Z563⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2626,(R (R Z5147 u63 63) u127 127)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6638 u108 108),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u109 Z1906 109),Z7621,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2989,(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z6930,Z1348,Z1348⟩,(R Z2267 u60 60),Z3614⟩,⟨⟨Z488,(R (R Z6234 u16 16) u80 80),Z488,Z488⟩,⟨(R u93 Z1485 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2482 u108 108),Z3881⟩,⟨⟨Z593,Z6444,Z593,Z593⟩,⟨Z1750,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1750,Z1750⟩,Z2742,Z5220⟩,⟨⟨(R u93 Z1076 93),Z6734,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z7738,Z1969,Z1969⟩,(R Z3049 u124 124),(R (R Z5624 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21425 ok21425)
