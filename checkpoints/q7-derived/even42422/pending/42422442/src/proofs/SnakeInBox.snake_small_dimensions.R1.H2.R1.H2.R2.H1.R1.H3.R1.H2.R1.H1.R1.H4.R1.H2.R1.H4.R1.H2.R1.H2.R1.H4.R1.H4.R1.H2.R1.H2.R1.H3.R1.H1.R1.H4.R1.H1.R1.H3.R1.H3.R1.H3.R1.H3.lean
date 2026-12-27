import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620802142238) (lf 140750776483908) (lf 57349)) (node (lf 8633859947400709554314) (lf 95668115193886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298815690) (lf 139652339056726) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 860241) (lf 8707538817509052563464) (lf 860241) (lf 860241))) (node (node (lf 1122437) (lf 1144008874291871788) (lf 9076897093423981297774) (lf 1122437)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967257) (lf 738675560569667598) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393817) (lf 1153011673955860492) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3556941843) (lf 1144024269602144328) (lf 3556941843) (lf 3556941843)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 936839992360697894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358969537) (lf 8707800032884510294036) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1843393) (lf 963865988238589998) (lf 1843393) (lf 1843393)) (node (lf 11953940561512599404548) (lf 8265060179407863906358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 140754334302278) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 9076734923155465437220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 117658684194902) (lf 140753326932036) (lf 1335443)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 698140414741495816) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712114419) (lf 8781397851398063046664) (lf 16712114419) (lf 16712114419))) (node (node (lf 1207006484530044932) (lf 1144009973803499566) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 101165472841748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283577) (lf 1153035863212032012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 108864000450630) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 972878684648833046) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 918834390011314230) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 8265042170506912530496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 1130531064315183192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391821) (lf 7674737338654227218470) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 9076861042636729712710) (lf 10000375941)) (node (lf 1071961176664227982) (lf 9150485867354883948574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154915823764) (lf 1130531058946473992) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023543) (lf 140746615717896) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 1144021519816441908) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639157) (lf 9371909854331165917228) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 891797948437413910) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1062950676659535886) (lf 2056435) (lf 2056435))) (node (node (lf 5972860937) (lf 1135043456478969976) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 9150503893848021368884) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 17181376539) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8707836062781040951318) (lf 3375385) (lf 3375385))) (node (node (lf 12282290311) (lf 13691486284) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852041) (lf 9150548936441364922432) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 1130534364192292972) (lf 68726792429645) (lf 68726792429645)) (node (lf 3162467) (lf 9076897053841562697766) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 1144001175226966046) (lf 8781695132953935151192) (lf 10134560903)) (node (lf 1482805) (lf 9371909846634584522782) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 85221546950668) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775440087) (lf 9002983960264349253640) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14026924173) (lf 12885450816) (lf 14026924173) (lf 14026924173)) (node (lf 1007679) (lf 8264961095818015064110) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 972867689868099620) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 1153051256509267982) (lf 2089087) (lf 2089087))) (node (node (lf 10551816850382935736334) (lf 783720903631814700) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197728441) (lf 9372062981116543303732) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 135250333057092) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 1107986674409717796) (lf 3211559) (lf 3211559))) (node (node (lf 15637717129) (lf 1144052854287220860) (lf 15637717129) (lf 15637717129)) (node (lf 1044953874296258696) (lf 9372081006510169096264) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735087) (lf 6051171642093026263048) (lf 8523735087) (lf 8523735087)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 95668451639342) (lf 1071971067906097220) (lf 1106053)) (node (lf 3020201997) (lf 9297942726354516951070) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 139654620758136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 7305649318299359805448) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 864786796906020910) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 137998239301646) (lf 16711885015) (lf 16711885015)) (node (lf 1693419988264484952) (lf 140749837533196) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99516339626117) (lf 963882483530252364) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 136351119769646) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 1044926383417786406) (lf 17248821471) (lf 17248821471)) (node (lf 141304224555201) (lf 828752501456273430) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 1144009973333737518) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 117659958689846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130531063778312272) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 1153040262869221412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 138551552606332) (lf 8707800060372300988486) (lf 872488965)) (node (lf 3154468879) (lf 8264961087021922041886) (lf 3154468879) (lf 3154468879)) (node (lf 1728659) (lf 1130494775062216712) (lf 1728659) (lf 1728659)) (node (lf 16443662517) (lf 936849886690279432) (lf 16443662517) (lf 16443662517))) (node (node (lf 112710479093899) (lf 900827139937992756) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418983) (lf 112161729380396) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 936833944576983060) (lf 2056413) (lf 2056413)) (node (lf 141303956185305) (lf 9003074034455920082956) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (node (lf 9298023808193998979228) (lf 105565196386356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 118759605100632) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 891795194289618966) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1116992773615976502) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 140754334449752) (lf 15906726059) (lf 15906726059)) (node (lf 3490135) (lf 1153030367398641702) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 918841536971112478) (lf 8560262142076933308496) (lf 1105927)) (node (lf 532527) (lf 8265060166213724373022) (lf 532527) (lf 532527)) (node (lf 65426915254343) (lf 1098963530357309448) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511223) (lf 8707754990291166740488) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1215997190170861578) (lf 963870386754863158) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16711622839) (lf 9372080991117006307372) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 1062934734277804054) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347516) (lf 972855590743736334) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 153937533632520) (lf 774706007795662878) (lf 153937533632520) (lf 153937533632520)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 138001997414468) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 9003074039953478221846) (lf 3522841) (lf 3522841))) (node (node (lf 127005875364007) (lf 1135019266753396812) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1130538762238869612) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178857) (lf 129754720993348) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 1153051261475323992) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 9372080983420424912926) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191327264458147414166) (lf 972862741059141644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 8781713103371979554824) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1155209) (lf 1008911876090257472) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 141304358887647) (lf 7674521155976508391444) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671546511) (lf 918828892453175340) (lf 10671546511) (lf 10671546511)) (node (lf 1597507) (lf 7896071254737473241142) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 936857584546742342) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 972867685371641892) (lf 3326247) (lf 3326247))) (node (node (lf 127554490237064) (lf 7084324430306089467934) (lf 127554490237064) (lf 127554490237064)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 6124985639985762959368) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391869) (lf 1071986466035187820) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 105564056289344) (lf 1044953867785797700) (lf 1597573)) (node (lf 130303739125925) (lf 7379508364282998194206) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 9371954913417183887446) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 8781388844198808289288) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1044920335231418382) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 140746884153356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733704834072708) (lf 1135019269370642508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1071947981182058534) (lf 15101305041) (lf 15101305041)) (node (lf 1157564759124213952) (lf 828753600967917590) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1466531) (lf 12080873524) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 139650191573046) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032777) (lf 1130534362313244752) (lf 8121032777) (lf 8121032777)) (node (lf 3227973) (lf 140749837746214) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 1153035867104346182) (lf 2483134469)) (node (lf 25841409253391) (lf 7527136360068471586846) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352149) (lf 137997836648456) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 140749837500424) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472325) (lf 963869282075574307) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 9298077842039919706156) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1062934734143586324) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360920) (lf 8781325797102559870990) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 819742003734659206) (lf 1008923977362178134) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592287) (lf 9371810779537410097204) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 129754721378412) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 12886179904) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9298077853035035983936) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 1153035864956862502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 963877533244899358) (lf 9076770976141740277840) (lf 4764803079)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 140747891343368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113038991888536552793096246) (lf 8560226073697495678984) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671480967) (lf 1135007172595253302) (lf 10671480967) (lf 10671480967)) (node (lf 16711688377) (lf 98967723868206) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 747687708499165220) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 7969885230639977381902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 864778000343236638) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 8265105214304626065460) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 138003205521476) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1153056754604359702) (lf 3490079) (lf 3490079))) (node (node (lf 12416508069) (lf 16644276344) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 117661166649416) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965)) (node (lf 3285391) (lf 972886383511928902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 1153056759033544792) (lf 13356032135)) (node (lf 101716973740181) (lf 7527055302971760164908) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1071941932861472780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363734) (lf 9003083039456151584776) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 114358739894408) (lf 1144021520621748288) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 140748495478820) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 972878684514615316) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140077751713934) (lf 1135001674567352364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 9371810780636921724982) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 8781541981979301953572) (lf 3359031) (lf 3359031))) (node (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 9150593979034708475980) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 7674512142180183867400) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539325) (lf 140753864425588) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597575) (lf 112163273539660) (lf 140751984590916) (lf 1597575)) (node (lf 846771849111306380) (lf 8264952079822667284510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556937) (lf 698134917183275016) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936103172250681396) (lf 7305658325498614562824) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 7527136367765052981292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 136905775456441) (lf 8560226075896518934540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691241495) (lf 14362001475) (lf 3691241495) (lf 3691241495)) (node (lf 12953559197) (lf 9298276001523035996206) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 140748629696550) (lf 17248821465) (lf 17248821465)) (node (lf 3187075) (lf 8781397859094644441110) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 1135006072613863476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1130538760359821392) (lf 15638257865) (lf 15638257865)) (node (lf 3211591) (lf 1044926379994939430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 9076770970644182138950) (lf 4630814725)) (node (lf 855780147877691534) (lf 9150449838557864919070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449493) (lf 1130517864806744072) (lf 16443449493) (lf 16443449493)) (node (lf 139104664461493) (lf 1044909887320522760) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293049477) (lf 1135006073083625524) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 138550008840236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 101165472858134) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 1153011674090078222) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851398) (lf 1117015863829921888) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341879) (lf 9371846808334429126708) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 138005085356148) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 1135012669683630144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 136352327729216) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 1130538761970434152) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473761) (lf 1153040263003439142) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617434119) (lf 1134996726899245086) (lf 1153049061915164752) (lf 2617434119)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 738675560435449868) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775538359) (lf 9076734907762302648328) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 96217938911367) (lf 900827140743299136) (lf 96217938911367) (lf 96217938911367)) (node (lf 499739) (lf 7379517380278345973806) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 1153035863346249742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832345237) (lf 1008893188419354654) (lf 14832345237) (lf 14832345237)) (node (lf 12953575609) (lf 9150593965840568942644) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 130852286480452) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 101166076166180) (lf 3260709) (lf 3260709))) (node (node (lf 15637880999) (lf 1135024764311535702) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906121) (lf 8265105225299742343240) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930401964) (lf 140754334695542) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3252619) (lf 1044949475108126800) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989884648439812) (lf 1116987276527599660) (lf 9076870070726705397868) (lf 1188989884648439812)) (node (lf 134702859493557) (lf 9297942734051098345516) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288983) (lf 1130538755796418572) (lf 6510288983) (lf 6510288983)) (node (lf 9372063017957162926262) (lf 1153003977374351372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 91269867536422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002361) (lf 936830091722784788) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1843359) (lf 864786796436258862) (lf 1843359) (lf 1843359)) (node (lf 11953940561512800755778) (lf 9298059833138968330294) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1071965573368102982) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8560226089090658467876) (lf 3391803) (lf 3391803))) (node (node (lf 15772000427) (lf 6641611579735509680158) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 9372081008709192351820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909417) (lf 828744803935240200) (lf 909417) (lf 909417)) (node (lf 3441023) (lf 1044943972181000260) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 107212988186654) (lf 972891874627551300) (lf 90119)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 136354475212896) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657385143260479568) (lf 1153003977105915912) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13490004101) (lf 810743593928343587) (lf 1153056760509939822) (lf 13490004101)) (node (lf 134702322458773) (lf 7896017206044386557996) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 747682759824424974) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295513) (lf 101164465553420) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 9371864819434403758126) (lf 2056347) (lf 2056347)) (node (lf 15101321433) (lf 1130517866820010022) (lf 15101321433) (lf 15101321433)) (node (lf 141304358772929) (lf 8707836061681529323540) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123158188507292) (lf 1008901984512376878) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 972891879123910736) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1153035864822644772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 123156242333792) (lf 140753461166148) (lf 1597587)) (node (lf 1062952877763625100) (lf 7527091324072197799966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 9002758780282980319240) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537246859) (lf 819754099167117364) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669479) (lf 9371810775139363586092) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 138001058529300) (lf 1827037) (lf 1827037)) (node (lf 136905641238745) (lf 8560262104693537964044) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488019) (lf 16644333688) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 8264961099116549947444) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 138001998348358) (lf 827427) (lf 827427)) (node (lf 3416479) (lf 1062950677196406806) (lf 3416479) (lf 3416479))) (node (node (lf 12148056197) (lf 12215091254) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1062968269717995608) (lf 7449976939) (lf 7449976939)) (node (lf 3178833) (lf 7969885243834116915238) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 1153051260267364422) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 9298059819944828796958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184259220) (lf 1062934733338279944) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440377431) (lf 7674737322161552801800) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 136901614297269) (lf 9298167914032467279916) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 936833944711200790) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 140749837549582) (lf 2056427) (lf 2056427))) (node (node (lf 153933104447496) (lf 1144050655733727352) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575599) (lf 9298077846437966217268) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 17181376667) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 8781623039076013375510) (lf 3408153) (lf 3408153))) (node (node (lf 15503646887) (lf 963882480913006668) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 9371909865326282195008) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195235) (lf 108863999754308) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 1153049062452035672) (lf 11208302727)) (node (lf 33538661720085) (lf 9298167906335885885470) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 891797947766325260) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 9076770936559321677832) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1171593) (lf 13087801408) (lf 1171593) (lf 1171593)) (node (lf 417835) (lf 9150404811357684154414) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1044925283906158628) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 1153052356020912142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 810742501396086828) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559293) (lf 9372080995515052818484) (lf 17248559293) (lf 17248559293)) (node (lf 16443547813) (lf 138005219033156) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 140749837729828) (lf 3227943) (lf 3227943))) (node (node (lf 15637880969) (lf 6420241643651337650206) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443769480) (lf 117661435084876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485231) (lf 639585918440816648) (lf 140203773485231) (lf 140203773485231)) (node (lf 3187075) (lf 140751985377368) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 107214061928494) (lf 1098992666072973380) (lf 1138821)) (node (lf 7315234853) (lf 9371729702649489375262) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472298815628) (lf 139654889193596) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16443662515) (lf 7674584199774221926408) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 900815587817930787) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 891797947900542990) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988130267224) (lf 936825693676273676) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312389) (lf 1008918477656555596) (lf 10537312389) (lf 10537312389)) (node (lf 4362575917) (lf 138550143057966) (lf 4362575917) (lf 4362575917)) (node (lf 123709890961617) (lf 1130531060959739942) (lf 123709890961617) (lf 123709890961617)) (node (lf 1157564759124410592) (lf 7674584207470803320854) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1351843) (lf 819754098697355316) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1062963871671484496) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 9003074047650059616292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 139648916750462) (lf 8781587036667273412678) (lf 1409359877)) (node (lf 3154436111) (lf 9150404802561591132190) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 101165472743432) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 972878683709308936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112711552835723) (lf 918841538447507508) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 7896125292435443646508) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 972862741596012564) (lf 1810587) (lf 1810587)) (node (lf 141303956185273) (lf 9076861010750892507148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 138003206307928) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 936831191234412566) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565637) (lf 1135007172125491254) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 1062977065811017832) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 7969930279830390702118) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006706695) (lf 10940039198) (lf 8707836094666878156880) (lf 1006706695)) (node (lf 532525) (lf 9150503881753393463326) (lf 532525) (lf 532525)) (node (lf 48934106488855) (lf 1130537656016338952) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 9002902895471056437256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1215997190170861574) (lf 963877534855512118) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953526453) (lf 6715425586424339398702) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1071941933532561430) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 1044913185855406094) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 253979) (lf 783713207050420254) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 136351522422836) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 114359611818052) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 9076861016248450646038) (lf 3359007) (lf 3359007))) (node (node (lf 127005338427527) (lf 1144026466008154188) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614601) (lf 9298276011418640646208) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 140754334613612) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211625) (lf 130854232637508) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 9003083083436616695896) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 6641611587432091074604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 1044920335097200652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 9003074032256896827400) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14026907785) (lf 1008913531800387648) (lf 14026907785) (lf 14026907785)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887615) (lf 7674584206371291693076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095703) (lf 11544002604) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130517868967493702) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 140748494766116) (lf 3244337) (lf 3244337))) (node (node (lf 127555698213000) (lf 7527046288075924013086) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772246155) (lf 9150548943038434689100) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 828743704423596040) (lf 131407344877742) (lf 131407344877742)) (node (lf 3416479) (lf 1108015263054217324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 107215269888064) (lf 1062968266563715140) (lf 1138823)) (node (lf 130303739125901) (lf 7527082316872943042590) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 9298276023513268551766) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 9002749773083725561864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 918829992434565166) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 9150404810258172526636) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 1130531059349127182) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300009) (lf 7674737324360576057356) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237015) (lf 1144026466477916236) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 9150593962542034059310) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 1130537658029604902) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758855778496) (lf 7305658333195195957270) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1351717) (lf 963869286773473332) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196222757368004680) (lf 1098992668690514000) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293509) (lf 891803990382641190) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 878297595452440606) (lf 8560262136579375169606) (lf 4630618117)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400341) (lf 891797947497889800) (lf 16443400341) (lf 16443400341)) (node (lf 136905641205941) (lf 891787497708224520) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611119757) (lf 1008905283517022260) (lf 11611119757) (lf 11611119757)) (node (lf 7010591510958326464662) (lf 9371864818334892130348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360888) (lf 1153003977508569102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963857191810515078) (lf 1117010368419266646) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 130854233006190) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8560181045397803286550) (lf 3326217) (lf 3326217))) (node (node (lf 10846928735012479320070) (lf 963875883843240000) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 9371864829330008408128) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1099005862830047336) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 8560262118987189125158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543626759) (lf 1008895937332641822) (lf 1153040265822011472) (lf 1543626759)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 140754333794312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113039213249465437307715638) (lf 8707800026287440527368) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 11745222791) (lf 1135007169977540662) (lf 11745222791) (lf 11745222791)) (node (lf 1116998273120780468) (lf 8264952088618760306734) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2072797) (lf 101166076878884) (lf 2072797) (lf 2072797)) (node (lf 141304224653533) (lf 7969930266636251168782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269899) (lf 918821195871780894) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 9150548929844295155764) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 127553751547972) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 7674593222366639472676) (lf 3178789) (lf 3178789))) (node (node (lf 11208532105) (lf 16912711804) (lf 11208532105) (lf 11208532105)) (node (lf 128107668971721) (lf 123158724870216) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598604) (lf 140754334629998) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3457393) (lf 1062958376059502662) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7305658333200028598407) (lf 13087637548) (lf 9076861061328427384936) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 95669054717996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 1153052355618258952) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 9371810776238875213870) (lf 1564843) (lf 1564843)) (node (lf 1144037465621446814) (lf 140754334023716) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099733975230) (lf 1062950677062189076) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302685) (lf 1144008873822109740) (lf 1302685) (lf 1302685)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 9002902910864219226148) (lf 3408183) (lf 3408183))) (node (node (lf 3020251147) (lf 9150359766565317345310) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 9298167931624653324364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 8707529810309797806088) (lf 7449976937) (lf 7449976937)) (node (lf 3359103) (lf 140753998643318) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204363) (lf 1335452) (lf 1071984262045827140) (lf 1204363)) (node (lf 1062952877763674276) (lf 9150395795362336374814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432137) (lf 698136016694919176) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781798452) (lf 7674593206973476683784) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206988890263601156) (lf 1008901984982138926) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11437512780695877238806) (lf 105564659515436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 1107970730014720014) (lf 1007709) (lf 1007709)) (node (lf 136905775325369) (lf 8707800028486463782924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838725143) (lf 14362894422) (lf 5838725143) (lf 5838725143)) (node (lf 16980123837) (lf 9372080992216517935150) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 140754334040102) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 1153012774138593302) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 1144013271868620852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 9298276005921082507318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 140751448268880) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 1062940778772856870) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 878301993499017246) (lf 1153040265150922822) (lf 9463472261)) (node (lf 1071961176664260774) (lf 9298023791147809767454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134155184308434) (lf 972862740790706184) (lf 134155184308434) (lf 134155184308434)) (node (lf 16980549813) (lf 1062924286098440200) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093893) (lf 1135006070465912884) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 8265105209906579554348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 138001058545686) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 7674593210272011567118) (lf 1040507) (lf 1040507))) (node (node (lf 1543675913) (lf 1135030262339436640) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 135252279214107) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 8707800033984021921814) (lf 3162383) (lf 3162383))) (node (node (lf 12282355879) (lf 1144019868938387520) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 138551351017536) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501005) (lf 140753058881640) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 9076861025044543668262) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 1134993975838007326) (lf 9076861048134287851600) (lf 4764917767)) (node (lf 16308953267) (lf 8265105202209998159902) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 1130493675819008012) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204444672231) (lf 1153035862943596552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 783713206178758790) (lf 918839882200670272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1007677) (lf 7527091332868290822190) (lf 1007677) (lf 1007677)) (node (lf 16980353181) (lf 1130512369127571492) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 8560262105793049591822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345229) (lf 1116979579476443166) (lf 14832345229) (lf 14832345229)) (node (lf 141300197744825) (lf 9298167918430513791028) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 138004682096708) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 891813892295540772) (lf 3309861) (lf 3309861))) (node (node (lf 15637733513) (lf 1144031963566293078) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874766045382) (lf 9150548940839411433544) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9298226494919463764140) (lf 630578719186059272) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277175) (lf 1062963873617641552) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1122439) (lf 1135001675037114412) (lf 1153052362329145452) (lf 1122439)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 140754333827084) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 828752500785184780) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 1117002669690388552) (lf 12013723795) (lf 12013723795)) (node (lf 1466523) (lf 7896125293534955274286) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 137999849914406) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 7674737328758622568468) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581213) (lf 900815593455288366) (lf 1581213) (lf 1581213)) (node (lf 11953832472922519257092) (lf 9371846809433940754486) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1098987171132375110) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 8707800041680603316260) (lf 3506491) (lf 3506491))) (node (node (lf 11745452171) (lf 6715398556030482104350) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 123159664394326) (lf 130306155323595) (lf 130306155323595)) (node (lf 909393) (lf 675614715459846152) (lf 909393) (lf 909393)) (node (lf 3506559) (lf 1062958370958917700) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548871) (lf 94568940011564) (lf 1044949469739221060) (lf 548871)) (node (lf 3020251173) (lf 8264925058224903012382) (lf 3020251173) (lf 3020251173)) (node (lf 1062963875027697804) (lf 138553498501216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395))) (node (node (lf 1646729) (lf 810743601377476654) (lf 1646729) (lf 1646729)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 138001058480142) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 936849886958714892) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 13690830915) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 972868789379727398) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751841) (lf 1153040261795479572) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1335331) (lf 1116988375569465390) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 9298077847537477845046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 1130522267685158992) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8707836070477622345764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 123155772080195) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 738675560167014408) (lf 1761491) (lf 1761491)) (node (lf 16980549875) (lf 101164197117960) (lf 16980549875) (lf 16980549875))) (node (node (lf 11610988683) (lf 864790095440904244) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669463) (lf 7527172396562072010796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 85222083821588) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 8707836057283482812428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 9297978767246163886132) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 114361558589520) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 1107986673470193686) (lf 3449251) (lf 3449251))) (node (node (lf 15369412773) (lf 963870386285101110) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 9298059838636526469184) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1071975468972752984) (lf 16040960235) (lf 16040960235)) (node (lf 3359063) (lf 8707755006783841157158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 918823944785068062) (lf 9003083073541012045894) (lf 11074183301)) (node (lf 4362461229) (lf 112160789856286) (lf 4362461229) (lf 4362461229)) (node (lf 134155184308372) (lf 1071941932593037320) (lf 134155184308372) (lf 134155184308372)) (node (lf 66528440377399) (lf 7969885227341442498568) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 9961448981879698046982) (lf 878307492667850806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526455) (lf 9371954890327439704108) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 1044920335768289302) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 891790796243107854) (lf 2072701) (lf 2072701))) (node (node (lf 153937533648916) (lf 1144052854756982908) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953575583) (lf 9371864822732938641460) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 17181925560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1153040261929697302) (lf 3424537) (lf 3424537))) (node (node (lf 15503515783) (lf 1008918477186793548) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745161) (lf 9150593972437638709312) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260771) (lf 114361557975108) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355786375) (lf 878297596391964716) (lf 9003074076237361938520) (lf 13355786375)) (node (lf 64324987297813) (lf 9298275992726942973982) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1130512367516958732) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1153040260990173192) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026924169) (lf 963875884313002048) (lf 14026924169) (lf 14026924169)) (node (lf 94905178124558540946620442) (lf 9297978763947629002798) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130531060825522212) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 1153056754067488782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 819749700650844204) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 7527136373262611120182) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 17181139012) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 891802890871013412) (lf 3260711) (lf 3260711))) (node (node (lf 101166211170440) (lf 6641602572536254922782) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874766045320) (lf 123158993305676) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 140203773452463) (lf 8707502788712033533960) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 1071984267011932264) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 98966986522676) (lf 1107999865461932100) (lf 1204357)) (node (lf 7315234829) (lf 6715425577628246376478) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 7969732104954111623176) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 900815593925050414) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 936833944174329870) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956300021) (lf 972854491232108556) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12147990677) (lf 1008918479804039244) (lf 12147990677) (lf 12147990677)) (node (lf 8389140541) (lf 8265105211006091182126) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 1062940781927301158) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124410560) (lf 7969732112650693017622) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1368227) (lf 864790094971142196) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 136351656640566) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1130533262801600592) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 9076861023945032040484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 9002947965552190685254) (lf 2483101701)) (node (lf 7449468967) (lf 9297978755151535980574) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 138001058430984) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1062950676256882696) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 12080144436) (lf 10537246853) (lf 10537246853)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 1044920335634071572) (lf 1827027) (lf 1827027)) (node (lf 141303956054201) (lf 1153051256375050252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 9150449850652492824628) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 127555698122856) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1044917583901917206) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 1144014371380248630) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 8265060184905422045248) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1130533264412213352) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8560226090190170095654) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 10603749406) (lf 8781623070961850581072) (lf 1543577607)) (node (lf 167130062766124) (lf 9298077834343338311710) (lf 167130062766124) (lf 167130062766124)) (node (lf 65426915254295) (lf 1107970729612066824) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 1153030365385375752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671480971) (lf 1008906383028650038) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184565) (lf 7084360467899201519662) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 140747891458070) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 140747018371086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286299) (lf 810734804814692382) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 138550545711156) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 138002668585028) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1153051257046138902) (lf 3408159) (lf 3408159))) (node (node (lf 127005875298439) (lf 14362574934) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906183) (lf 9372062987713613070400) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 1130537662861443182) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309929) (lf 17181376580) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208417415) (lf 900827139401121836) (lf 9076870059731589120088) (lf 11208417415)) (node (lf 11363716799950764670996) (lf 6715398563727063498796) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076770979996205891734) (lf 1062934733606715404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 9076861008551869251592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1712269) (lf 1135012667535679552) (lf 1712269) (lf 1712269)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1098968479434702884) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 8707610881700160389140) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579351) (lf 963864888726962220) (lf 14966579351) (lf 14966579351)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 972886381565771846) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 7674737337554715590692) (lf 3391797) (lf 3391797))) (node (node (lf 127555698196616) (lf 94568603549726) (lf 127555698196616) (lf 127555698196616)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663150) (lf 666607516205088776) (lf 139654017663150) (lf 139654017663150)) (node (lf 3441021) (lf 140753327554668) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 109962102800456) (lf 1071975465952673860) (lf 1204359)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 9372063005305799114848) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 918841538044854318) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 9297978762848117375020) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570696) (lf 1062934733740933134) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956299961) (lf 7969885229540465754124) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080563219) (lf 1144026468625399884) (lf 2080563219) (lf 2080563219)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1107976778201088038) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157563659344150720) (lf 7674593214670058078230) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10773348927599370608674) (lf 1008905283047260212) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 963880284776317062) (lf 9298122883533751631926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 1130537660848177232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 936839987327434790) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 8707836089169320017990) (lf 2483200005)) (node (lf 131403384971431) (lf 7896071241543333707806) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482329) (lf 1130512367248523272) (lf 16443482329) (lf 16443482329)) (node (lf 16712114357) (lf 936823494653018120) (lf 16712114357) (lf 16712114357))) (node (node (lf 13758603405) (lf 1008913530995081268) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1107970730417373204) (lf 1728715) (lf 1728715)) (node (lf 9445854497302812229816) (lf 6125057700878335901710) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851410) (lf 1135024766928781398) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 7896107282434980642868) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 138004682702958) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1153030366324899862) (lf 3178765) (lf 3178765))) (node (node (lf 10847144907794593103878) (lf 1008911880117026880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1130537662458789992) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 8707836071577133973542) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 1008893184392585246) (lf 8781695128555888640080) (lf 2617368583)) (node (lf 12148170899) (lf 136350046027806) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 698136016963354636) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 8781587002582412951560) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745353871) (lf 1144014371850010678) (lf 11745353871) (lf 11745353871)) (node (lf 516157) (lf 9297969756748374245422) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 138001058660388) (lf 1810589) (lf 1810589)) (node (lf 141304224522429) (lf 8560226076996030562318) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312397) (lf 10604478494) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 9298122882434240004148) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 138004279394372) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))) (node (node (lf 15637733541) (lf 17046929534) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013001) (lf 138551887888456) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413930598572) (lf 140753864188020) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3277173) (lf 140750777417798) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1122313) (lf 1008900885470511148) (lf 1153051262549065832) (lf 1122313)) (node (lf 103916265447589) (lf 7895990184446622285868) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 1130537656284774412) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957968232630) (lf 828744804203675660) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 101166211096614) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 1071957876316946452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12953313437) (lf 810743600907714606) (lf 12953313437) (lf 12953313437)) (node (lf 1663171) (lf 7896107283534492270646) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1062958374113345606) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1153030367264423972) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 9297933719155262193694) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 9298276018015710412876) (lf 59928820162573) (lf 59928820162573)) (node (lf 909421) (lf 8781316786604770230280) (lf 909421) (lf 909421)) (node (lf 3383707) (lf 936857579513495620) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335435) (lf 1278019) (lf 140753058463812) (lf 1335435)) (node (lf 1062944631225090188) (lf 9297969747952281223198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 1130481580922486792) (lf 15101206733) (lf 15101206733)) (node (lf 13724936103172250566708) (lf 7969741112153366380552) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1207006482449645572) (lf 1116988376039227438) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11437512784544503480342) (lf 7896071249239915102252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 738675560972320788) (lf 761883) (lf 761883)) (node (lf 141303956283625) (lf 8781587004781436207116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191888) (lf 12349300804) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 891813891356016662) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 864791194482769974) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 140754334384208) (lf 15638241481) (lf 15638241481)) (node (lf 3293511) (lf 1071947978161815590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 1153049061244076102) (lf 10000343173)) (node (lf 1071952929991475342) (lf 9371810767442782191646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960776290452) (lf 1130522262853320712) (lf 120960776290452) (lf 120960776290452)) (node (lf 16443547829) (lf 1098953083654275080) (lf 16443547829) (lf 16443547829))) (node (node (lf 112711552835717) (lf 1144013272338382900) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 9150548925446248644652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 85222218039318) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 1153012773601722382) (lf 2072827) (lf 2072827))) (node (node (lf 5972877333) (lf 1135030264486920288) (lf 5972877333) (lf 5972877333)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 135252279517302) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 9002947939163911618582) (lf 3211535) (lf 3211535))) (node (node (lf 11745419399) (lf 13423050824) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 140754334580840) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 1153051258119880742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 1135014319085289502) (lf 1153051260938453072) (lf 4765048839)) (node (lf 16308920467) (lf 9150548917749667250206) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 747682759690207244) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 8560262102494514708488) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9597722761) (lf 918841539252813888) (lf 9597722761) (lf 9597722761)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 936838892849070116) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513899808129212) (lf 1153040261392826382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414155484147122316) (lf 1134993977985957918) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 9371954894725486215220) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 134150821412932) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 936849888569327652) (lf 3326245) (lf 3326245))) (node (node (lf 12416491657) (lf 1135043456009207928) (lf 12416491657) (lf 12416491657)) (node (lf 972891882211819656) (lf 9150593976835685220424) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135037413527748780) (lf 7674476113383164837896) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342711) (lf 1071971072872398928) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13490004103) (lf 1135001672419401772) (lf 9076897092324469669996) (lf 13490004103)) (node (lf 134702591025317) (lf 7379508371979579588652) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 698139315632504846) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 7674584201973245181964) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117002671837872200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 8265060175009817395246) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 891803996086911014) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 7969930269934786052116) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843357) (lf 918829991964803118) (lf 1843357) (lf 1843357)) (node (lf 97926681079912863791333380) (lf 112162400469046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1107994370387132486) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 8781587017975575740452) (lf 3522875) (lf 3522875))) (node (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 136353804124246) (lf 130305886871693) (lf 130305886871693)) (node (lf 893033) (lf 7305586267904576503816) (lf 893033) (lf 893033)) (node (lf 3539327) (lf 1098987168514752580) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213927710764) (lf 1062963868517138500) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 9150368773764572102686) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 828752500516749320) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 85221681168398) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988264583256) (lf 1062950676525318156) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925139) (lf 13691805772) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 1130522264866586662) (lf 15101321425) (lf 15101321425)) (node (lf 141304224751809) (lf 9076861015148939018260) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 303139) (lf 1135002774078980142) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 9371864823832450269238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1044949473161969744) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 8781623046772594769956) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 138549405122684) (lf 8560226107782356140102) (lf 1089541)) (node (lf 3154468903) (lf 7896026205547059920926) (lf 3154468903) (lf 3154468903)) (node (lf 1990867) (lf 747682759421771784) (lf 1990867) (lf 1990867)) (node (lf 139104664576181) (lf 891813890416492552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758472331) (lf 878307492533633076) (lf 13758472331) (lf 13758472331)) (node (lf 100617327796375) (lf 109962706092076) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 137998641954836) (lf 1810635) (lf 1810635)) (node (lf 136905641107641) (lf 1153040261258608652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118209782145171) (lf 16912769148) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 7527136372163099492404) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 138002669437008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 140749837615126) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 1008906382558887990) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 9371846814931498893376) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 140751985139800) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 8781541983078813581350) (lf 3424599) (lf 3424599)))) (node (node (node (lf 738671712145571973) (lf 918821190502998046) (lf 9076870049835984470086) (lf 738671712145571973)) (node (lf 385069) (lf 7896125284738862252062) (lf 385069) (lf 385069)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 8560181037701221892104) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1215997189164187654) (lf 13087719478) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136902151184567) (lf 9372062976718496792620) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 936826793187901454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 153937533648904) (lf 1144052852273938499) (lf 153937533648904) (lf 153937533648904)) (node (lf 17114341567) (lf 117659824472116) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 108862053597252) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1153049058022850582) (lf 3473689) (lf 3473689))) (node (node (lf 100617059360903) (lf 1117004868243882060) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311039013063) (lf 9298167925027583557696) (lf 119311039013063) (lf 119311039013063)) (node (lf 139104127639725) (lf 1108015261108060268) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342691) (lf 118759604551748) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 9076861052532334362712) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 9372062969021915398174) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571270) (lf 936833944040112140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 1153049057083326472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1712271) (lf 1008911880586788928) (lf 1712271) (lf 1712271)) (node (lf 1564861) (lf 7527136368864564609070) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 1062939682415673380) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953199) (lf 828744804740546580) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399822) (lf 900814493943660588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 105565330604086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 17181925444) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 936838887815807012) (lf 3309863) (lf 3309863))) (node (node (lf 127555698213028) (lf 6715389548831227346974) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 136353133035596) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663206) (lf 6051198663690790535176) (lf 139654017663206) (lf 139654017663206)) (node (lf 3375485) (lf 140753059119208) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 100066498150454) (lf 140751447654468) (lf 1335429)) (node (lf 59926403915789) (lf 7084360459103108497438) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 9298167937122211463254) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8707601867903835865096) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 900815587818102830) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 972862741193359374) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 1044912086343778316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 1135019264605519939) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 9150548926545760272430) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 1130533259983028262) (lf 15101305049) (lf 15101305049)) (node (lf 9482770506747171569856) (lf 1153011674626949142) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1400995) (lf 918833290499686452) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 138550679928886) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1071971070926241872) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1153052357497307172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 878296495940796446) (lf 9076734941847163109446) (lf 4630585349)) (node (lf 7449468943) (lf 9371765731446508404766) (lf 7449468943) (lf 7449468943)) (node (lf 16443449555) (lf 85221278515208) (lf 16443449555) (lf 16443449555)) (node (lf 139104933028021) (lf 1071957875511640072) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11610988677) (lf 13087703092) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322663) (lf 9150503889449974857772) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 1130531059751780372) (lf 1827019) (lf 1827019)) (node (lf 136904835801273) (lf 6124994650483552600078) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782145159) (lf 17047249022) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 9298023803242437673012) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 138004280049768) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 140747555242006) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 918839887569453120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 9150503900445091135552) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1071984265065775208) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 8781587019075087368230) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 9002983999846767853648) (lf 2617319431)) (node (lf 1466419) (lf 9371864810638310735902) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 113039213253971786519593046) (lf 7969930263337716285448) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11745222795) (lf 1116992774085738550) (lf 11745222795) (lf 11745222795)) (node (lf 16711622837) (lf 7527082325669036064814) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 140754333909014) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 7674737325460087685134) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302683) (lf 819742004069449758) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 139650057355316) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 118757658394692) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1153052356557783062) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707295297670) (lf 15033663584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 9372081002112122585152) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497500845) (lf 1108016360619688046) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342697) (lf 936857586492899398) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355901063) (lf 918841537910636588) (lf 1153052360986968152) (lf 13355901063)) (node (lf 101716973740197) (lf 7084333445201925619756) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1130533258238197772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 1153051256106614792) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712265) (lf 1144019866924638272) (lf 1712265) (lf 1712265)) (node (lf 2056381) (lf 9150449847353957941294) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 936849887495585812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819095695) (lf 1116987276057837612) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 9298023804341949300790) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130522267014070342) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 7895981169550786134046) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 7305577260705321746440) (lf 139654017630382) (lf 139654017630382)) (node (lf 3506557) (lf 140753461772398) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 109964250284104) (lf 1098997064119550020) (lf 1335431)) (node (lf 130303739076749) (lf 7896017198347805163550) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060552) (lf 9372081032898448162936) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727597867061) (lf 747672309497905160) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437260579116744491030) (lf 9371765739143089799212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333)) (node (lf 136905775456473) (lf 7969930265536739541004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2080563207) (lf 14362632278) (lf 2080563207) (lf 2080563207)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 1130538757541249062) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 8707610882799672016918) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 1116991674104348724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 9371909859828724056118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016103) (lf 1107999867945271376) (lf 16712016103) (lf 16712016103)) (node (lf 3162439) (lf 972868784883269670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 878300893987373086) (lf 8781623065464292442182) (lf 4630683653)) (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836757) (lf 936833943771676680) (lf 14832836757) (lf 14832836757)) (node (lf 16980549861) (lf 972852292208853000) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 1116991674574110772) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 7674584203072756809742) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 963870385950048390) (lf 1144031964036055126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309023) (lf 9298059832039456702516) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 134152767889524) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 1116998271174115392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1108013062084804712) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440993) (lf 9002983976757023670310) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764852231) (lf 1116982328389730334) (lf 9076843033735778336848) (lf 4764852231)) (node (lf 16308936883) (lf 138549069316126) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 698139315498287116) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 9002947931467330224136) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96217938911371) (lf 900825489529700416) (lf 96217938911371) (lf 96217938911371)) (node (lf 499763) (lf 7084369475098456277038) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 90170355908644) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 8781587005880947834894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684861589) (lf 963857192145567774) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028284) (lf 9371909858729212428340) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 129752774836292) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1153012775078117412) (lf 3227941) (lf 3227941))) (node (node (lf 12416508041) (lf 1117010365802020950) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035209) (lf 139651399532616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 140754334679156) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3162487) (lf 972891881070067792) (lf 3162487) (lf 3162487)))) (node (node (node (lf 4899020807) (lf 1008913530458210348) (lf 1153052362060709992) (lf 4899020807)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 1107970729880502284) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 7969669056758351577100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 9150485876150976970798) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 138001058676774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 891794094777991188) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581215) (lf 819750800162471982) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 7969930278730879074340) (lf 3359035) (lf 3359035))) (node (node (lf 11611234443) (lf 9371720695450234617886) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 9372062994310682837068) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 6124994647185017716744) (lf 7449944145) (lf 7449944145)) (node (lf 3408255) (lf 972886377069330500) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597579) (lf 1597596) (lf 1108015258624950340) (lf 1597579)) (node (lf 1062952877763674252) (lf 9371756724247253647390) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 1130484879457419272) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028083) (lf 8707610875103090622472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797121270128132100) (lf 1135002774548742190) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 747682760227078164) (lf 680011) (lf 680011)) (node (lf 141303956283609) (lf 9076734909961325903884) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 16845832260) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 936849887629803542) (lf 3293443) (lf 3293443))) (node (node (lf 11611185285) (lf 900819991501799478) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 1044953871208480856) (lf 16712016073) (lf 16712016073)) (node (lf 3342663) (lf 140748628983846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 864777994370547742) (lf 8781713137456840015942) (lf 11074084997)) (node (lf 1071961176664260750) (lf 109961766567966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854691476) (lf 1044920334828765192) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9298276040563618513076) (lf 1107960283043233800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112711552966797) (lf 1144013269854871604) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719541) (lf 9298122878036193493036) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 137998776172566) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 936849887092932622) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 1144037461594194016) (lf 5972877321) (lf 5972877321)) (node (lf 8523341855) (lf 8265060178308352278580) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 138005219573878) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 1153035863883120662) (lf 3244303) (lf 3244303))) (node (node (lf 15503581351) (lf 1135017067730141256) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 8265105220901695832128) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 1071986464089030764) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 1153052357631524902) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 1144003926154002462) (lf 1153052360450097232) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 9298122870339612098590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 101165472776204) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 8707836055084459556872) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171597) (lf 12886237248) (lf 1171597) (lf 1171597)) (node (lf 516123) (lf 7896026214343152943150) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 1130517866685792292) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 9076861011850404134926) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 1144001177240715294) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 9298276004821570879540) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 138005084799044) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1062950678135930916) (lf 3162407) (lf 3162407))) (node (node (lf 15637880997) (lf 1144050655263965304) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249747592) (lf 9372062992111659581512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1152998479547695112) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 140751448506448) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490004103) (lf 1135014320024813612) (lf 1153056760375722092) (lf 13490004103)) (node (lf 134702591025301) (lf 7527082324569524437036) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 698140415144149006) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393833) (lf 9002749775282748817420) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 1144024267454660680) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 9150503890549486485550) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 1130512369261789222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358969569) (lf 8560226080294565445652) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15101075613) (lf 11678220334) (lf 15101075613) (lf 15101075613)) (node (lf 11953940559313576148996) (lf 7896125297933001785398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 140750777180230) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9002947946860493013028) (lf 3350935) (lf 3350935))) (node (node (lf 15771984011) (lf 7527055295275178770462) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 138552827412566) (lf 130306155323533) (lf 130306155323533)) (node (lf 893009) (lf 7674521149379438624776) (lf 893009) (lf 893009)) (node (lf 117660831105059) (lf 1107994367903711300) (lf 117660831105059) (lf 117660831105059)))))))
set_option maxRecDepth 524288 in
private def p33459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabe7bc82af23cd472632a85448a4701448e342af8a46147c8ff91f323920aba305c60b06090abe7a9804f23990aa615482af060947ce291851f1eda01448f985810af63d4c7be91cb00f21cc43d88767236947ce7b6805123fe472c03c91c91ea6148c28f87310f621d9c0da822523e548067bf85531ecd47fe7bd854f1ecd47f603c813f0282009c8d38f5d1e163bac0aa827f0bb947ee3bf87dca3f31f943e185268faf1f8c3eb51f7827e3dda8fac01b018147368e687310f621d9c0da82250afe47ce11691ef1ef947c62d285d6a3df16942f551ed8af246028f5c447052204da8f4c4612231479e7bc91c91ea6013c8e6872d0fca1e3c7b391e586d600bc1bf51e383fa0c128b7d16f0f1d478601791b2a3bf06242bb8295036d47762bf8373079a0e5a8edc1890af206da237c46f1ef947661bf8f66a3af15ec2f551d5805646028e9c22b036947460dd85eca39f089406d51cd80f2472e0178f66a39307647ae51c786da15d42248388a37746ec24a51c582823baa8e1d0d50f3147063d88766a37f1ab47c151bd895e10028ddc5191f0546e62c1867b0a7617c222bc45b08ae12fa8dbd15b0f9146d611681b4a3670dac2a9837e88df1b9c7c1446d88da12b423751b180e243da8d7c42508d546b614a91a2a3570e742c991a98a963d9a8d3c02d005239f28d2c575089e0e22138c04100360234138830485771ec439842b985720bc415d51a3831246628d0c189045606d406287d98ec61cfe3ec873ea33f117c1cc519d801a0024098519b801204ca8ccc56d00b206da597c6070d2219da1c9c37307250a3e035839685170a3c174828a950f11741c94a7b950e2cbc1898a7a950f0c34184830b150d04e625484a3069a1bca09ac139002a04d22eec0f5022117662ee852b0bb1465e2b58592a32b181c31f519386920aca8c8c0f50265463e08682888cf31afc35e870e8ceb19d429a86788fbf0b943ef87e6a31b06340e7c58b039d1df63fe82e50f161df28c5c2990ff21dd63f08774a313160c3738672a30f19cc33882b108d14616213861284e309c40885183831e07dc012518180a245aa8bfc2250bd545f62bc838786da0e1a8bdc36d00ba0e228bcc04f00ba392a3eac7d10fa945de1298304a2eb06342c38544a2e717bc39551678756459a8b8c0790eab1d548b7c7e50e591dae3ec876aa2db17bc3e451678fd2459c03c47a3a2b61e8a8b5c36d070e45a603c879722cf1f8c395516583ea08e28b1c5450d82183425f47e986da06243af8797036e192c1c447df8fea1dda391c7e90e461ed427d47258e4a1f7a8b0c30d0d91457e1b5837ca2bb1d4c8adc7e30f2d456625584bd0805065e0c381968d931ae43645157847217aa8aac6b906221b228a9c57b0b4145461b5854b076a0df28a7c7390ead45362a583b90b25452e31d86daa29313c41a986f4a28f134420151458d7e13b433786f2a287052c19b811902c9450631b86250a8944fe18985c30d9944f63dd87bd0f0d44ee35e84d30c5a1b7a89cc3470de944de22991358f4e1d3a36ec4d70db91c7635e86db0dba181c2af85448e37001c38e871aa26716ac1f6439b80de0e6a898c6bf0caa1bcc2568612a25f13f4372912d8fe61eca3a2c7e10e890e6e1b984650b120e6a895c3510ded44a62a68196a21b0dcc8865127869a1bc2868c45d07310016002800121a1449612d83048d6f18d435b512386e60f242bf8398a243094c15a511f88be0e6a88ec01b0265446e3f187c8a23303d409b46f78d7e1bda1cac3730729445e21284bea22b07d410c4c999932325c25f47938f621e4a889c7e50ea90e5622f83c7072944461e4910f8afe4422886c45f078e0e623aec0f706091c86390875c812f054c04b50d18a96164c864837e8e9743443a5510b86e60e52884c373072d441e3688714a20b1614881c58d047543de1b990f6a203067c01250efa1de1d2a87fc5df047d1b1e35c86c6a1fb006c09850fb8b4a179a87cc6bf039e161c2c586f6a1ef16341cb50f5831a073a879c0fb026143c607a8130a1df1fd43d950ed8216041401250eb8a7618fa874c1f5047d439e268843ca1cb0dcc1cd50e3a1a613f2870c3730b1a0e6a86fc18d0b1a073a86ec4cb0832100a86dc425088543663c887398fb21ce286bc6bd0db943563f2878e8f4b1fd43d250d3a1221ed2868c7f50fcd1ea63de87a88f4f1c943d350cf8f261ec43ad50cd89ae1022865c317215d1bc635f86f0a1931e3c3f287caa18f185c18886caa18b16942ea50c38ede1f843f650c18b06179a85fc1f5047542f62be85a0a17707d42e781a1043542e629a853b0bcd42de294852b0bcd1f4e2c186728e4f1c9c3e950b58fe61f9a859c2bd05f2090a858c18f03220c12857c1f5043d42b63af87e30f1942ae1f484bea1531af419285d10dbd429e19687c0a14b42541ab50a3833a0c7410c50a18f061db63f5876ca13f0dd41bb84bea13b01bc1cb509b84a642660fa831d0609425e07f8144a12b42443c147c184a20a623c4c7530bdf1f8c3af45ed8bda14cc2f747298e521e2238cc7190f82149a849c425087d42463f587e8a11f1e04846c7f50e95422e3fd87518f7a1d423f9c7f50fe5422617482b4a10f0c7410d4e9d89c2295274dce9b0bea3a72842c14b09c20cc40b2450187ce100227fc501092e13fa5f3c41317cd) (ReplayFast.packedGroup 6 0x14ec2ea4f538b0a0e4a785c05724253ade02e91da8a470ebc291428f86e60a3a75ac6c1230939f602e917c9c170dd489946dd8d7a1b72597c6bf22710e5603783948fd301bc88640fd82a203f2309c6c10c2508060c782008ddf1afc37746f38d7e1bca37ac6bf0de90fb61ba83ec82bb05340ae41af831606ba2d8c6c30b611b6e35e86da8db31af436c46d78d7a1b5a1ccc3730731097e0c8825e82e3053c0b846df8d7a1b7a3eec589244d1e3e1a691448ed31afc8a4475f80e2437a232c4d721510e5e02b805d1d690df617c82f3056900060008f6d06fa015c3f442af846e17b2111c42508cd00060b58223000219f42328f77079e1f72000c16b243e0abc0b583971ece0f3c7bb839d1ea615b40c4914d0f961f243f287e30f1e1d7c3b48001006606d473e822b01ba3ada1cbc37302d6088c0308f7b072d1fa68d38eb68fbb117c8dd47cf8e2618b4388446584460abc34186851eba3e047bf84650b120a94597476986fe0aba0dbc56d0312382c0db42238ed23d7210ec21d05d6088a3b4c16b03ae3c2c1578f53031201643f48f771efa46643b4877f0f9e0abc1be856d1ece45343418f811ef61f727bec2af00b21fa47bb856d03120a4414a8f81234e3adc11581b50ed21dfc3e782af2436472a7bdd1bf055d1fa602c87e89dd7019488447e982d60df41579107079e1d96032846f8b0a44221bec2af1eda48bc88d92030cfa0abc7ae837d1eee1a0c3428f811efe3e0c152860723890df688d92031eba47a477591a9055e3db42b5836d08de3e0433f8f831efe3d9c01b921d1ea617e43f48f7d0fc61e341be85fd07de1d947bd52198b4a174a237cf5d2236480c33e82af08c20a9433a85f908dd446e7b682af245e3c2c90e8f531eda473490c8f808f2f15ac3cb911b232d480e1578f6d245e05ac8d4922303120abc7b6856b232e1f243f1875f036a08ac901509b8692426a917c3a31ecd48a607d8136a43b48747ae51fd81ea47f2911c16b1ea6487e0eb8f5ca43b075c0b551a9a3520aba90cc2af0bf23df42c187dca3d71dfc3b451e982d60abc03084391efe19fc7c082a523d11e5e0c4836d0ebe1e5c0db91eb071147f61588136a38b486415751a781c605aa138c58304e1193e290864ea2db13b48954e0ba2da164a543c589150d337e368863e86ff0dac2a5837e88970db42254cdd831208cc0da445786d60dfa13bc189036d09c63738670839f01b40c682b1039d05ae7ae8e0b08ae471422391fd1eda0dcc15783c50b1e337c66e81e9031a01c409f8f0b08ca0a847c085690d06050477580f521e205ac0b48eb70096487403c8027234e00940aa827104ee177290ec2af0e661dfc3e791caa4370abc33e86851efe3e0c3039219a312441a8fec2af078a0db42b5805107121e743cb87b10fc61f3439591d923fa3dfa8fbc155022147662a48685232d472e8a68f66a38b0abc70584570b1e3d740f491c5027e3c2c03682a12231112e2258388a36b06248da445788ae3dda8dfc585220d46ae2b691d2a33f01ac872511f8a9219fc8cb51078bf23df23eec2af0bfa17e47bd8f831efa1f0e2d286e70bcd116e2d384be88af0abc2c781ed237e0abc2c781e90fba3c2c036845706e6163488f4457855e163c0f687dd1e1607a47058f6d07be014415783b10ad60db4150806d031a441c22383890f2e1f8c395919f1dd603d422d805119be337421b8457213e1f0c01391a7011e00928cfc051055e0ec40158078a20f12540bc81348fbb0abc2c781ed03d2382c02687dd00e21634884839d1ece3de4245845d1f0215a487091ab0cfe17f47c18f7f1ef60d9488350e1805e42763e687318f621cc403c4f7980e243823eece0b009a0abc2c783df2376472c1578f6d0ad60db41d8844722d20e223e1c2af0ad60db41d891bb088e47641c447658abe16942d1c6d10ba50abe90c82af073a3de42bf8373213a3d747bc85a30d4a3dfc34c8f810c0a486c2bb86af1eee19f40c48059089a0a5432887db0fa21d940db45a39ef248642bf8373055e0e742d192231c15168e7bc92190afe0dcc157839d213a168c90d829523ee3e02329c06f233d168e1578f7924523d9c1b585591ef6156c7bf85472436013c0c492190afe0e7490e806b1d6e08ac0d987610ed21f943bf87c30fba487c7c085770c0a149c2d18f7d0726111c32986e1216d48b621884bea43f3d9c15783bb243e3dda915c57f24430dcc910509da13a3c2a914c2af073a3de490c857f0b4147de90f91f6a44f0dcc03784650731487e7bc92190afe0dcc90f82aea4373de490c857f06e60abc1ce921b1ea54896268843ea44701941cb5221873a0e5a90fc39d150d487690c82af073a443c7bc521b80e20e5a897c4df225d48667b692191eb91cee3f1873aa4333de40f18e0b055e0e947b3521782d204ca3bbc7f50eee0b928e9c18923a548563038670a3b31e643f2878f23b147fe2ac91f0a3b347fc8ec52138ae20e1a908c3730afe0f441cb520f8fb2031a8fdc65123f61da2222c6650571110622084a508894836332846c855f0abc7058f7903c63d72905c3872413031c39f879aa40f14ac2f55205896a12bc233520381c63ada900c2eb047147fe21c9200a33f15fc1b983cd233d47ce21484bea3cf14dc29c8024a39b0db414a91a523b647068e0879ca1a30dcc2be83cd21a1)) (q (ReplayFast.packedGroup 6 0x48ee91d9072a53b3b7c94e80df1d554a8e91b8237025a036a950d2511cda4a7e0268078a53b41cc83c85851dbe01ac91092511cda00b40c9929103da07a43ad923705760a8403c804d1e954a6e0278078a52f037c76f528d89d61bca92acedf20f20e7492b92552081495e035846ea47f117c92b47318e621d9a8bfd17f0369416e017837e9dbf416c9288e6d1dbe012c80f802f00f21cac2f7923f1f76474c82d92511cda3b7c025901f005e01e439690d50a3e115a8eac0890366419e062811f0e35416e80f92511cda0e9482083bb20ce41e41de90730af60e741db905b0726116494b91d5247e3fac35785a10a2e10dc29590b70bd60d44379823906ca1c5417586dea4bb1cac2f787d0a4b300ac1dd8456a3ab47547835253a0ce49440a08e6ca3ab4944736925d24a239b409d925320e64944736923f1f7649642b691d5208241e42c28f4b00de117c8725259a4a239b483c83c30762416c82085850fd2495a929d2511cda00ac91f8fbb1dbe012c92c90410af2474c3b382bb24a601e291fd28d247e41ca94cc55724714a5e2ad92511cda0e741dd85a10d46419a91dc0ed24754a369288e6d203e00bc83c8587251a410403892210a963b7c94ac04b24d14a369288e6d251a494473683b1252715ac8c0528d805a4a32948c54d24994a3e2a59268a25344a4396528da5063e32705c08f1c154a2e0149289809601e2943c45908aa12fa942c3ef22bd41f692880791cd941e683c907d0bf241ca0b4d2511cda04ec0b4528383a23faa8d4c27b022141f683e92511cda46a4820928507564a0a942d01f20f246a4820857124a239b40179180a507039c82d51a9a4a239b48d4927d809e49028d4d07d24b6416c9288e6d24fa46a4940c02f203d49f69288e6d076e407a8d4d07920fa496c82d92511cda01e4396872b21aa17bc8da8fbb24fa46a4755527da03e44fc0ea8f8ca36b15cc8da51a981be41f683c92511cda3b7c025822f20fa1cec06380891d5603b42fd905aa0fb3fac93f92511cda012c83c872b0ea601e49408eab011241f47839259208215c40ec91a91f7541f69408eab24a239b480f83bb20ce10e483e8553249a49f2940d01f24a239b41db80ed20b549fe9288e6d005a49f60ef8f8ca4f715cc3e352798ab61a742d0527780de443a93ac3ef24e7155c8af525b8afe496a931c5730052498a89fc557227d49c62b8926f80524602936c3e70b6149ae12982b6a4d3115c933c7950e6601e20b4c1691e954996035910ea4c708cc930c07922e606d292fc571230149760a09066a4b70f241475259a4a239b409d81411e96194c833525782763d2a92ad2511cda494e1d2901ea4a303a47558feb03ba078c0eb8f8d20e63eec2a6924d0ea617bc88d8edf01ca48ea927c055235549360188209032d492e223838aa493094c1a482b6a48f0c748575245816e1012921c05d0af246d2920cfbb247f07647f5523d8aae065c8678456a4230194908523b8c02416a91cc03908ad102e38a870b06b61bda202c405094e102a7bec6e71ef93da62bc805d045a3da21bdc03706f548de11b858721e948d61a582b6a45b10dc916444b80b6112a919c61f0a89023610985a9011948c61a08366a45f13ec3bc87b4a413015c785822f2411489e3008000a447096c75a40cb83fa1512064c0cb0006032290fc5330ba502360468200a43b18d421d4115822a1c6a86cc54f011200cc106809f21b2457a90dc15f242b13d40c15213869a0c12907d0b90cf5480e26686d6a3fb01848c851e98b0a43928edc27f08754766264843ca39b181c3468270a397132c20051c5a1aa0e028dfd0d506fd46ee08380fca15300cc8544f8180ae3e027bbc57904563dda8d5c089235308ac3ec51a782360e2a8d2cb0502422b728d0c57d0d1e48528ccc51f22bd461e8e18388a30b12d4201517d80ca442a8b3c0651ecd45462788170a2970fa404b4cdb99b2336c25f50b3869242ca8a4c2f905791c7e38f8766a28b43541bd513f87e6457a89cc78106ad44ce3e59129a1aa115a88dc055235544362b681b4a20f470475b5089a1120d9a87cc51921bf1aa424a50c78ab21682854c3f322a13da67b48e7c9f07166c34b86a30c261512051c0a300493e0673e857904563da27bfd0b722a53df685c82709ef715ec87d47d9818e1f640da4f698f3e47ac0da4f659eca3dbc1cf8f689ecb0ecc1d38f649eef483c0dc4f6d8b1a0e627b3c57f07311fd62bb91668fd7162c8c347e580aa46823f1c18d21f11f8603691fc8fb70eb48ec47d1809646aa3e3c04f23a51f1602e91cc8f7b0db48d247bb830e44a23d8c6b9227d1ebe35e914a82c3052c0b041678296059a367c6b90d9d06560c381948337061c0cd4199830e06621bcc36b06f10dee1b5837a87030dac1c04165829605920b1c14b02c506e60c481b8836706240d9438986da0e220dac18903691b8e35d86e28f171ae486346cb8d721b2a1c2c36d07090e2e1b6838a8d9b1ae436646e58d761b923a4c78b0e911dfe3de87ba8e671dfc399471f8f621c7a3cec7b10f391dbe3f0876e8ef31fac3bc47178fd61c5a3d0c7eb0f4112863fa84a08ee31fd43b847ad8fa21f6a39bc7e50e6d001e3f180068a4f1f1c293477b8f8a149a250c7ad09411de63d784a085cb1dec17247178ef20b92003c717000d1c7e38f80069ebb) (ReplayFast.packedGroup 6 0x4cde073823e90e7039417682ff043e054417a815310e608ec0c68025264205344034873a64221940a9814f01b605440a99335031a21cc0125321a66e4c846365337841208346735335a66a08bc1158d10a66b12f425984ab0972320c1168c989b87054c0a780da90db33e41158c8681cb370c17682ff043e21b40a881532652082c1068c590316009407293338bfe319a072c20d06e6318c6308c5d266601742bc80e5183200bc1d29260a66714f429b933185fe0bd48ab526182a6053c06d822524c14ca617682ff043e4ca2997c33106ad4cae99583f507e23182995cc6707ee352a994c15102a621cc4388024a64f0bfc17a85eb01ce08e26e1c2ed05fe087c0a8815318da370c012818b19ce08244385323810a07a26e1c2ed05fe087c4368d0d18da054c0a783731aae35d4019857900ba370c67382090aae065c99187529b8734341b98d7500ba15e46ab80330a5e054c0a781af1b8636ac0f08c43074a01e439593238bde474c0da91cf1929370e68683731aea355c01983a30a96370c991879308ad4c8e3b3911b0c0232540728d8a9b87355c1b98d750746163c686805d0066310c0f5827d00f2370c39690d5236521b60a88153031a00949918c6d10da339c0e88d3090db355c019820910da36ac6ab855700660dcc6ba81db18860e94993486d86e635d46ab83a30f7621b43ad80850576310c0288078a64712ac25e84092646082c437932926564cb62fe8c6aa65712ac25e8409041621bc99481d918bd4ca6105855106e6161c17684ab00620fdc6a385fd1aa616ec6b2887f0dbe49e40ed839d185e4c9e0288dc8a6474c8c106886f07ee335c0ea93258bfa354a991cc5903a2317a432c15102a621944318024a643082c62c531f8236058a3d7c4d306421eba98ec55f08754c6e26290a50d994c66196829706ae4c5e3ba8784a62b1b0c2d584bea627063c0c68238a62304940958024a61f1094238530d884a121c21e530b85064ba2984c1fb047d4c1e1ba8400a60b189c31c8544a607137c80f912d09f54c0626e84df17854bfe1f283dd0afe439280fc339203d4bf687784fea5f702ec0ae52f9896a12bc23552f782ce4bd687784faa5e70d141a98712a5e3401472883a5204d4bbe2d383eca5db0c9c36d4e0b9c1612fa975c58f03d14b1e26d92c6a52f0bac17381bd252d4ba62b181ae8483197427686f2847b0904179823c8f63130c92987b0a5cf06ec15c52e5869206ec971c37d04754b862ae81aea5bf0d4437a52dd81320fe296dc4c50f1503f621680fca5b30c6c86b52d7867e139c37252d5898e1b32969c27f0c7d4b4635d864904a21df437150ff818643fa967c2d7052d4b3632f86f28ee71c5c3b98296a597094413452c98ac6158436f501f89be407a367c5c3098e1b3a963c32721ad4b1626387b085c70b8c1028268a58718bc36d52c1838e464a941c4e325054afe19986e28f531ea422952bd833a095414252a1899a0c9427586fb069a435c37986f50b8e4a82959c0af25654aee0fa8351047d4ae60ce8284a56f16042d052b58bc21b92959c0a500494ac60ce81e4a55f094c14452ab8c5a4aaa956c4e720814aae1928705099a1b6a861c31121861b2a954c7750e9d4a862c1871ca53b1fcc372529781a608e2941c6470dc54a060ce927f0da2086a93fc19d050d49f62128468a4ab01a401252538fde1dfc27b5251816e087a907c583241d490623b84fea187430c135523fa1221e2a91dc21f012a16bc1f6516b851a459e17c821aa0ff109421d507da16a1b2a217c42f097d41e632686e2a0e7047414c50418672407e32486e29fd7035411f47a98f521fea7ddc5891dd53e363f687250d153c4e1f684be9e0f086476fc1f90ba539b6022929c9c33044c32082b69bfb06ec11c4df780de442a375c6eb1bfa017402d8df69bfb1bac70c80591bf91bae026804f00a23c4a1e8c55724990d861e8916682d341e476f81690dd6495c82083610af249021b0d2551e0e41e476f86eb24ae41041b0925122d639b27a5c72b22b60e1a783c16924fe3faa755c57903691bae9288e6d06c20e7480f802f0dd63e342ab8dc9252e3aaa6e4d17124991bae0b481df1fd50d860b4925124fa39b20b4d2511cda48ec7c68169009e4a020b4c16920820d8478390790b0a3b7c03592511cda439491f836124a63c1a1b0c169208241e42c28edf00d648849288e6d06c21bac75580291b920aec83e4dc9a0e6407c2a5816920820d8483c85851dbe01ac910923b1f1a1f3494146eba03e48ec7c6804503160dcc76f806b0116009407a8f4b20f241cc2c2922124a239b4017854b25420aec3e692a886c319f47f58169208241e42c28edf00d648849288e6d06c20aec80f802f00f10d86839923b1f1a07447dd856d04f605a48208767221a09dc112829105a641e42c28dc91b8e17b42f5907f0dd614ec2d68361060a03de07b825ea55348ec7c6907320f2161476f806b24424a0e2c9856d25034a0c7dd4169a4a239b494092511cda41cc1d8856b20fa1cac2f7915b02d20e22953c069246d485e033921682d3111c91d8f8d254e4aa47a592831dbe3eec75b8291026a44640b452a9823a3fac75b81d11f754a9e76f806900ce3eec7a5811d1d6d4a7607c811082d305a4783523ba0e64a74820923b1d564944736805107624a9601691712521))) (q (q (ReplayFast.packedGroup 6 0x4736028928e9b2712f425592270806000c2b085a300520e6c91b85a50ba64d348e6872d21aa18046a58d9b23661b446c95355844a370a9a6c6011b0548de30085f91b1d489e2d1839b246e0a8491392910bf24b4c3ad82bb0c0247346c75293a4ae03c291bc02925250a862c784bd096612ac25c8cdb254a17e4027804b009a35e467e8c8b198248dc15081eca5a74a942fc804f009636946829347191d4a8e6529209a69a04ec65e51cd80524a2c03c804f009a4d3465b934718fd168e2d1911f8bf23112624c0e7186d1f5e04492088b47000c6288c2f073630ec60c85670b4a054c0a79349186615ac3278c4d0b46312406d8c1b00ae1f5a624c7d700ba015c613823718351f5e0a8814f0f7a0e2461086e1888e04ca2d1c0330a961e643ce90d522261f348af9291223e0fbc6128c490ac2168a327c5830f85159e3008c3687370e6c61780030ace318495185f90c0235646a58d650b4a4b4c395915b0fae47346a3858521ca1f0c2f384471ac21b842b4864f26a147362b585230fb6326c6b08d5d088e47321f0c18b02a212ac25c815307c20094022843ca5a74a2c0738c86a54700a43e587cd22260aec948807919ae013c68e81d119f1159e23980030cfa1a143418566a0b70a940984567895612e468e8d5d1aca416c6b0439b88e6000c2b3867d0d0a1a0c1cd84ab097230ac6248c51189a416e2af86070da24b4c21e439b8006159c34186850cfa11cc01792a320b61e348ad85f926ae4a6c1cd935508fa326a9aad3551af50e6e1cd85850b12373a9abc0030ace4a8c2fc86830cfa11cc25584b90aca15ac2b6843b07364d5625984b91af235f46bf8cfd0dce181c3f552a3805e152c8944c9b80a20e222b3cc9b0e5a0aec86a87cd0ace453264dd3550a96416c86a87cb0bf245349a891970aca15b49ab839b18c635e46be8cfd25160a8c9538c8a873711cc25984b902a643941cd8d1508d6373c63b92a32516326a1cdc39b26b21f0c09f8ccaa6b304fc66653579a6634f43e18d42a6ab306461593550ada309c0e88c2525221d6c3c98566a6ab00cc2a591330b25159e2b485670aca152c8f28c45189a1f0c62853538b4a45d21f0c37307c1476e0a8814d095612e48ed8110a6a315a43418592a69f14cc2eb534d82a2053c22f8132a697069c10c4aa78a320d940c146a38d462a9a8f3c15102a6479a99cc23b01b54cae03c91450e593e0e2ac83d30b4136fe2d28f830b412a9e35486da901705440a781328337066c072c80b0eb5000e07282ed05fe087c0018d572656310c01f93211b7e020c0778d751b160e7c5534dbf800603949958c431b7e020c2374dbf800636fc99c800301ca4cac621803f19ce355c636802724560f443ad8793227e4cce0778d8aa657000c0728d5718da009c9998dab077a4d2c99585f91b7d4cae6e18237265634329a5c00301ca355c0138c6d266636ac1de854b192a44a49455349878e11ba999cd572666339c99dc1df1a614cce1e8875b05764cec6d593331aea01441d28078a6770f443ad82bb077a4a2c03c85f9192a013c6df8dc3046e3432999c3d10eb61e4c15d922b251644fc64a925b1b154cb60a08da28a9f022404f400381ca000c040854f0f2317fc61b454f80060394040932d041a009c999854f07ee039c60d8089013e1ce43c88380a66703940018081185d4cb660c85fd18d6078c62f4873895612e421e46a38ab61a8c2d0400380064cb4001887318c64444001933290e7000c43980e52692315499d83a518c14cee01385fd18d6014403c872d0e56444c2f7933b03aa31742bc91d2a67731642a8933aa693009c0738c6707564c9299dd321032e3162992c05102a6053c06d823718ba101e2bc9260800721cc07280270006101c9928051267617f46488dc3046e34242bc9261268b0e946a9533b8bfa354c1d290d8a64b4c942fe8d70a64b1614884839d264a039c99d5325a1b24c9299dc5fd1921101e203800300ea21cc072802702a6053c07885ff1b0e35a492b839d01b608dc680932b809e15b49304969873a0f0c92b8d70880f12f425584070006083403a82ed05fe087c1c1932b12d20eac1ef8aa4a6570fd44b4c5fd1b0d000e43980e5004e25a42a8933b000601446e483a524cf0eac6a5400380ea009c001839d01e2495c93340038aa249343ab8739041a3724001932b013d4cee4b48551249a1d6c15d887301ca009c0a9814f22224cec6e4928b00a2013c645934519f94cee1ce9267074a0ebc6a784ab097a10246b285150841499e2a8924d0eb61e4c0139266a6531aa46bf5267a652351a676cd6d0776351a4b4c873041a039417682ff043e12f4255933b19da077c2049267029a25a2933c3f71a3933b61068075004e0bb417f821f095633440f2804f24ce1b7c676934900ea12f42558409156233c43558aaf0c2e011c0878a7ea4cf156c35293490af6168466b839d0a9e499c8af534987ee335a9a3c153029e4d1611b80daa677075499d50d987ee43629a1c0e3047d4d061d28d58a67f329409d8cbd1a3a4cf6150919ca677076466952f789c24bda994c3f7070121ce17682ff043e12f40a684ab081217d46ac8c7107ee08344b4480b8f260e02072c15102a60394439818b004a4ca4405820d0bea31c2405c2ff029a0bd46df933b04763434116880aa677075499cc5f91b55) (ReplayFast.packedGroup 6 0x94022871b993e04ec0a08cb70ca63412370c0290dc2340467c8cd10dd70f44867913e8dc300a402780790e5a1cac88985ef236a33ac1e88d58873703cc1508c6b187e361c6848d53009e00a41f983b700f21cb439590d50bde457c28f87c7036a4d5464840f385421b843758c6b1b5e30fc0148c8f01e631dc684804f236a1d843b39113057601e41ce839b19221c6c8f380451aa60f446714c7786e605440a9818d0b1a00940228d5319c60f443ad82bb18ee1c6e910928a81e70a843758c3f191e1b846e1839b18d632446d78cad1aa603cc87b8d0881e70dac044804b0052062493191b507761d846cf871b072a03cc6624dc3995a0f1c0a08d9e991f0a843758c8f1ae133be0a8814d008a46a266fd33d1989323e15086eb187e1b846d78c6b1aa60e943eb8c7781ce3242375c6e101ce0bfc17a823f02a6054417686eb0432062c0cf81d5004a4cd444c4c699a420e9468e48918476370a397c029005e3182375c6e105fe0bd499b8c690e5e370c3708003083615648888891266a1baa448c15105da12cc17a82fb0972053c2c081d921ea16841b386930d52447a375c003191e1cbc370841b083a44446e18c770dd6079435788911f06011c8f348918966053c35782c51f061254878857d261d1bae001855902a2054c6768891111a00940f282d1217a1baa63bc1510972054c0c58c7719da2244012804521cd31de17682f503be0d9c3548f8323ce01142ac84ab09721aa47c185350346337c2214c698e5e05340a7841d0305202e87585d48e5f12ac39784b910160f4c21d480b8e5e000c2ac85d70bb212ac29984b90b421a8c21d472f81ce47c41e483d30dc20bd425980030bb21b4437a815302a215642eb853d0a7e0094299853b095612e42cf872f0ce646843f58469054a0794022930c8e5f1b8417a91f107920f4c1ce80030bb21b440a981510ab2175c29e853f004a323c176814d029e107c375836703051bae25c84b308ce009c0a8814d029e07640ef9335030604cc1aa86eb00f21cb439791130ed6093463b8cef18d2202c6314cef841233ac640926319a131de63b8d6107a233ba8f8c0030bb215642eb85330c5a1682647c6e1191e30628a7d14f013d323e8818c8ea39b0b0c1444c8f991e45a60ec8c2a991f30941048c4505fe053417a8c27047608b44b046e1800616943709169191d33b667683af074a353a351c2ed09561a8a62cc02d005231628b4c55923e217542bd82ed09660bd425585e70836168437c86db0d1e1bca647c0030dc20a846358c3f1aa600a46478ce307a2155c3ad82bb22d23724945804f19224d1c6845169873a0e942378d70991f30fc2b08c8f0ac247c48b491cd00964d1c64851cd8ac247c41f78d5300f21cb486a915f0aa636cc8e6837b19594736022930aa2d3342420d804f08de01e46b8872b01ce15e46ddc5ef0f8e3242370c00305420bfc1768219239a489c63582030ac2323c370802922d2160c3e18dbaa2d3367c2b0818b0b4a12cc17a82fb097236dc4058d7106e6161423785450bce184c37986d10836174a405c05122d2148a370c029269235c402886e10aca479c0228cad027601e4662872b1016456c2238c9a8dc34d246b88029254a36dc2ba805102a2053c03c872b22b61ef464d86e119894a969a48d71254a4b4c1aa8dbb0dce145438952d380a200a403c91ef0e5e08943b5824ca54b1a6c69652938af6179a913c00305da0bfc10c81d50b4a15ec99351cd85420bb417f8219220630fa88fc46702660ada881c1df1855323e1ce846f191e30cc6178c3f074215ec2d08c3b1b271aa46284c8f873a323c1d283bb1ae235b42bd93290b41323e1ce8d471aa60ebc2bd85a11a9e1aa46b242a18542323c6c9839d08de43941e283bd0762473a872cc33074630ba6c9cc8f05420e746c98c3707524a4c6194d938542323c1ce83c307624a4c6b44d7b9af60ef41e18d4a9af730dc1da8c2e991f0a8488f83bd0b4717e46ac439b85fe0bd40a9814f01b6440c14742a18736168c6c9922700520a84647837f87c2014403c872d21aa17e41bf8d58991f0a841cd8d93191e0bfc17a8153029e0f1c884858d0476036c99a8af4991f17e46d24c7f8096013464787e918fd0f862fc8d7885430e6c6c982a1239a473c2d192270052000c2b090e507c24d246bd85650b0e33f4027926100f249746454d7b8a96169401485eb0f8635f42b492a50e5a0aec86a87cd22be164c1f7867f0ba61b446bd52a580524a2c03c8c8b009e08dc67e43e187360a848e6858f1ada0f8423750e58b4a15840c584b305ea4a946b683730b0a151487285e70cce1bca952d3491afd473e6a793491a8d473600185a50b460e6c6c982a1244e00a42b0856b00a201e4396872b0e5e0aec39b915b0ed61f3464d8447239a353c95285491aba35940a9814f0a2a1a7c36885d50ba61c5410183ef06aa153c12691cf190d4a962b58151029e164c33e8d651efa35843de8133197947362d1839b1b26489c01491cca44f31a463085f918e200bc9a491cd18c50a866c985a3073617e41508c6918b231c4016934918c6473463042a18bf2364c2d1839b0052489c1508051254a01e439690d5246f0dfc66b5227897a12cc25584b9244e4d2467592a50096039c64c5227a5a633826c9cd930c02319a6c9c5a30052364c3008d691a96)) (q (ReplayFast.packedGroup 6 0x25a262bcd8f236a3402628cccb027e369260cd08f06ad2b7e1de83c51a9d240e27392ad2116450a3c8c5170305031e0638c1b1206039c3c88c4292072b7c05080c7183601ac6198069184e15e40338c2100920bfc17a85591832311411d822d0bf6240c61b8c510afa1a4c2d08f83073a30ec8da91c10895306656f80a1018e306460d4c498f861c7260cc57b183130ae2ac801700320bec25c857b1b7d30662d280d30bd52b7e0638c1b187e180462449039842309c61984b305ea0bec25c8c4d057a11c42278897852a2b7a063c0a1018e30cc03882f501860bfc11c806f096612e444b857f1832310c07883c90bea311462885eb0bda0e4c29586e71206168260cc0c71866225c2bf80a100e20bd406182ff047230641e491ef193d306644b8559018e30cc2bf80a100de16842bf84b309720e4c628869312071aa423548978142031c619807105ea030c17f8239187e17f462185f9188a21b62c291ee818f225c063822f188a161c11283831832240c0ea8c3f070630bc872886c920730646128209006230ac0ec8c3f21ca48f461740c78142225c0de80c69133030c07840c78142225c0368c2118320224024814f018e1cfc3cd8899188a15c48d38a009133225c2c391ef18320bfc176821f1886083453948978706306404480c3014201240a78c2700e608ac2bc8f77018e0a4439f81350f36492a44ac65d08cd21b68f790d918851b860a8814d005631648d48c5686f700e42ab837b07a1101e28d86da814303cc07780a086f7433c8af40f3897a028407984ab031a100c17682ff03a60864001808102a2054c012852f0a7a175a079c37b01e50a8625e84b3095612e4631820919b503ce17f840701e6000c17a82390dc20a8499a839711222254948875b0f2642a44364895992208ac684489199a208ac64043978b4a475a150c2f505fe08e40a6880901e60e5c05084bd02a212ac0a9840305422242370c3970142318c04091e7010a44221cbc0a105fe054417a81530dc20dec11c839718ba3154115889711230204012439785ea0bfc1bd8239097a1b841768407043203cc05084ab112a100c44883f311320e5c104808315490e5e6688397190215e4044822b241522660a881531206009244ac39f1123335c6438cf9041208ac539486585fe0bd444846e18a7a0bb417f84070432000c29790f6880f028400182ff02a20bd40a9818b007e479c012837b047222648f7933486f7038c05042a186e602846318d4707e6038c1b98cfd05fe0bd411c8c8b04562252079c0a102a2054c0798d6906e60a840c5803f00490a866808c6701420bfc17682f50432000410480e304723234115808110c903ce68080a101e6319c2bc805d02a6053c06d91ab191903ce17f82f501c608e2050c2ff05ea054c0a780f3080e48ac07980a106f60a8488f81d91a49101e37080030b4a0a84079837b223e15ec2f580a1186e35a4028872f05fe0bd48808239080e3402880c0030b4a0a84079837b223e15ec2f5823701e11b86079837b014235a461b83a51a950286370872f0dc20dec0508c63075603cc8c0857118e24c9407840a1854203cc1bd911f01420fcc1f780030ab20bfc0a882ed02a617ec2098d591aca16942bd91ff0bce174c10c86fb0316248488046e1814230641f98c2e8143000c15080f306f6447c25e84ab0142468461284030dc247fc0a981510316241c88051a181420bfc1bd82a101e6447c17a8153029e46848b4922ba67203c28d0c2ed05fe064c10c8003054203cc1bd91a1223d489e2ac922681430dec05083ab076e351a913c5a50af61754630c6a30b4102861bd80a118c601443978c61244301e439690d523e331dc8af40a1854203cc1bd911f000612f417f82ed095600a405081930dd608642018d4723fe49c46ac40a181e60a841bd911f000612f417f82ed096612ac25c80a10432336c9388ceb234345648ff40a181e60a841bd911f014245160ef8d208143451401491a10f321cdc05051a181e60a841bd911f03aa077c73e8cf4a28b03cc00182a106f6447c10491a10e5a1cac8ad91f103be451469051f1897a12cc25584b919b6334c0ec8e7d19a145169388203005212f4255840323fe45146ac51a181e60a841bd911f22e601440278cfd03b234828b9c02900f144fe67581df1a65447e6358c3f1b0e35c401483ab00a2447c9958d52a23f0fcc6a94c778a3e46021bdc2a101e631dc61f837b1aa6054c0a88373031a00940138c6b1b0e1bac67181d11a591bae1db86ea98ef0dec079800305fe0bb42ac8c770b4a075410c90f7a2b2175a875c61f0c2531de1bd81d918ed370e6e18d4f076e360a6e1c3bb0782352a6cfc14d029e060a63bc0f31a4a17ec699439b843217621bdc0f307360dcc25e84ab06f6100c63b437b86f603cc64fcc370dc317ec622437b81e60e6c001855906e612f417f815105da12ac0a9837b18ba013c64f84030e5e01e439585ef236a1b846384d0580f245cc8da4c9f86f603cc63383b718c10dee1cd922b06f5323e68083b719f131de001855905fe054417681530dc10dee079839b000615641b984bd05fe054417684ab02a6100c1bd86e18b4a175c10c818b22010dee014837302a2054c370818b004a011463b804f00f21cb439590d50bde46d46c78d5919660fcc1bd4c778dc2054c0a883730316) (q (ReplayFast.packedGroup 6 0x1f441ff886d0182080c10b80791eee224463647d18fa234023e1c3d50c020dfc1f081890f8631f663f8d01009e31f263fc2ff05ea21b4070823898fb15b463e47d1991a1cc43e84c7d83120bfc17a886d24c208e23e1c3d50eab18041f087c3266a1d54025807918db1cac2f7910d19591f0e061875487ab0f841bf83730fb2010c020858d00e2152c3008189226631b464e8ca90bf20ffc65985a5268e4d2463e8cab00964d447bb8cb504061f0c1ea4c6d86fe0f842a586012252163403880790096050463693470eab17e43aa4c6d809631fc6464755897a12cc25584b9193203846c745a3829e4cfa13dccd7194a158410b81af04f607aa1bfc3e106fe168c013802f005a18040c4814d02a63144060821719ad168e30085a303121d5402880790e5a435463683ef192e3142636c05100f21cb488990d5031205340a980c10406085c3dd92368eab06240a681531ad20ffc07080c11916080c10b804b19b201e43aa87ba98d7012c06f8c8a8b4706242d280af0162010c020814f0b461cb403c8051009e013467e8cc1267a34822d1c189222646fc6528cd70a9a06642eb82650abe35721bfc5a306fd31461ff8d4a8b4700bc2d14969842e0302370c04f0012009c93043e181420f8403486e1195a02841f080690dc231b4673896918a200a46774c518142012403c872b0bde443411680a1009215b403c872b0bde09dc148915b05ea019c2598d79199631443e283891b9e111c699869b0cea2a9c37a4969814201246358d091b5e00a468246e187c2039c0c485a501420f84033806918da1b8466889691ae2342466287c5046636da4b4cc6d07c21b84050804912d21d9c15d872f00f125a663683e10dc233440c485a50142019c034823312d233f466091ad1af925a605083e100ce01a43008d0119861f146cb46e192d2361c1d88d6887c331b437083e11ae131563eb8d570e391f5e25982f505f612e430986d10de50f866458c6303123324945872b0bde446c67e80a11a620f82370c0a1009200243eb83b10ad649bc2b583b118aa3d2c3708c5e992f152c8af47d7814201246358c910052325c03c872b0bde1f5c662806d1a1235d62bc87c68faf324463580a118da01d408987d700e5355e2d286e70bd11f5e0c48c970fae36bc698c5870b4a34360de85ea99df17e46384ce7992e35c4664c3bd1a8d325e1d89344990332047858cea98db01d4050807103d20bd4050806b05fe01c411c806f0092002403a818903d621b46368cc9192e17e46484cc98dc21cac2f78cad0fa249ec6d74cad9a1217e46884c6d98da0ef465e8cef0276329264ac06b01e131b66628cef027632b2370c07925161b82621d0e30d99112e0a08d2887af469450043d585da12ac2ec85d70abe1b6a1e5c15102a614f429f802481e703bc07480f28467160c2f5418998da06246c58c9518860f2c6ba83d71b5615ac1ea8da31aae08cc6738557073a05440a78d0d0f1a43548ad87cb08964d446648dc700c2416c6984d0d98da355c1198ce70aae00e4658c39d08ad32566ab823319ce155c01c8c6d073a44a464a8d7500a2355c1198ce7007243946364c959aae08cc673803918da0e7464a80790466339c6368d570aae00e41ce9128992b325465883730092013c68687d90082000a64ac1891b1642a4636423398da06246c58233007e01146218cb1192a35d4854c3c726593256119803f188631b41ce81891b1632546d183d31b5615ac880872b22b6326c2238233008a32c401f8c43001205440a790a8a20331b4119803f1886014401390e5873a01e2854c13b0266332264ac233007e310c0228c94846742a41198c4303ba34c2119c18b18da06246c5815102a643946ba8373078e00946d1806f0465439663680511aae00bc1ce928e992b05046584c6d9aae43946368063188600bc0388d752202012400482ff05da05340a980790e5a43548898c950a3e15ac8af8dab07de0754673821b032e03049904c95a1ca31b40388d752202018c621802f009201e4395915b00da33240c48d8b097a12ac2258da30a2e1084076840898db440487280491a1a447c621802f18da35d42bc91a10312362c08980e700e531b6686911f188600bc88090e5009206246c5806b00de3254664822b00f21cac0768007011231b28d0ccc900ce32548b8c7310f8d440688f8c43077a0e940178dab1aea4cec673855721ca006400487d91a1a339c0378cc900d63254024822b220231b4044924d000e1d4a88fc189266544060c480ed1b1543de3c48196a1cb06246c58c6781da02823ecc15102a6063403880248313319c6738d570aae00e420684ab097a10043ec8c95031231b48728c43076e4a52553c14d029e2a9a872c2ff05da05340a9803b043603027bbc557007236fe8b8819698cf180485447d98312037c636418981321f6464a81891eee36fc63390a9a67636aa633cc67188600a402780790e5a43548548d569eef343403480a09b7f339c6df8d568313319c0c48c429b7f319c62186eb80521baa633c7d9192a026463347d98fb2343406182ff029a0bd411c822b12fd1f663ec8c430132018c00147d98186103404c852580ea03c2119c13f199106261db8d56823f08cc2b987d8800f062439d85ef036a06cc0628525023e001a668c0d30141327e273816698cf017c00149698756) (ReplayFast.packedGroup 6 0x8e42d0886d266a2234012804900de03b417a82ff04724cd4445888f05f601e4396872b0bde1cec1bf91b518ba320c65b8d1918a21aac1598ad886ff12f425984ab097231c46888c9923aa332a0b5c18904f60f541c2827102d615646a3837f0142006400b804900f21cb439590d50bde147c0348cfd236a35e42d2857b0bce15142f58789044a174c3e881b48a3f12cc0b584ab097a12e40c4827b07aa0e146a3837f18c609c4050804900f21cb488983d119b61cac2f78c491af246d40ea8cfc86ff06240a6815307fe03840608c8b042e012c1bf8cd8870b147c0b5827b070a1cc40ea8cd907aa351c635837e8e6305ac28f827b228a147c0b58cfd009e0e140c4827b19b200b403c872b0bde46d46bc85a50af6037c998451f870a037c1b983d50fb2147c027804b1905147e17a837307aa1f6417f823902a60544398802503160f2c1c2827b0afe17ac28f4731870a09ec0c4837307aa1f6417f814d05ea054c024806b04721b8428f821703be03041f78d1d0e5f00bc99546e18afe47ba28fc51f0bf6352c62b802f0e61147e0a6815319d635640168f7700f2080c39680c121aa49d21c2c075014232540b580a122b2012400b8019031209ec2ac807518c600a403c872b0bde03c40348cfd236a35e42d2857b0a3d05ae13d816b00520e1462c81df18bd0e160b5802d005e0e1466b451f8bce174c3c48544870b09ec0b5802f03aa33e47c080df190d09c6016802f029a054c3978cd707fe25a20b5c16b0a3e01441ea827b0eaa075406f80790e56456c640805100f21cb486a814d02a646044328571040603041f792731ab105ae28f818904f615642d2816b0ba602dc2ea416b84f615ec0c485a50a3e01441ea855905fe053417a81530f8e01e439690d50bd6037c11c917502d603041f791f100a201e4395915b23020e1447b8575088e167c6b082711ac905ae0c4851f0406085c2e880ed070601d4370816b11ee241c67883dd0826146449046e180a21b823e3c57b0b4a15042a187c68f13169417684ab0f11147e050818904f6147c624806700d215ec2d2805100f21cac8ad85ef0bd6179c1128eab196e1ef468a86e71a3131262bd85a505fe0bd4624915698a302248334c498af6169468680a08a3f014413d91810a3e15c46388dc9227d2b7e2b885791a211d568f687548cab005c00c85590b4a15ec2a285a10bce12cc17a82fb0972195437992790c2522468af90cf032d1b8603c872d222631dc0cb46a38a2e10822d1c6af042e07921eac02704f606241ea86e10b461a8c0ec8d2124be34ca432c72d0e56444c8ad83870a3e15c40cb8cea8faf037c05046a38b020024050839d19da0f847c183ff0d4602bc2ec45a384f61b842c08009014200440c485590b4a168c8ba46e18dc20f5400480a1001e00440c4827b0ab21f5c67c8cfd074a009c3aad25f1a211b861ea800904f606240d8804f0dc233b43aa8865266a224439585ef236a06d42bc8d789123009c03c47558012028400780110ab21f5a370c1b107aa0024050800f0022062413d85590dc21d543ebc5a50af615142d1c5a30b4a003c00887c785da12ac2f3878998921f5a3aac027009e01e439585ef22b646d473e8d788897002405080430ab2112a370c0090142010c2ac807507c2112e1ff81e50d5e3e0c29980af0bad0f861f083a5076e35a21f0d2671a8d0f5600480a104f601d40c4844b03620f848ee804f0afe010c0208027001206246e183d50dc2327403c8f770e5a1cac10190d50bde49cc8da83ef23fe32ca370cdc3009e010c013818900f21cb439590d50bde46d4370925922be33846d283ef1eee080c8ff46e18086062428f8557036a33ac112800f0022156417684ab0b4a15142f48c550b47174c05e85d487ab0f54652444b84f6168c370875503b2112a3aac27b001202842d1804103b2328238dc009221d1b8600491dc8b4709ec00480a100821c6a1f0c57f00120284021855902a212cc25c814f0792448c2d081e50d320b24357813108d50f560a092091a9d09ee03a818907c209ec1ea83b107860ef46bd8adf18a2351c2d1800900824a8a2d1c373031205340a987d9018233e40708203042e15b46438cd70f8e00b43c487ba87ab09ec1f08d53076e03b46c3427b84f6354c01787551a12168c6b883d50af2013c03c86e11b761caa1eac27b0eaa342402783e11aa600bc03a818907aa01e4671872d0ac2085c0d790d503d609f48d98db28b4709ec3aa8d09009e0f846a9802f031205340a985a3001201ac1ea8c9100f2338c396872b042e43542f780c123a61f461f791988b470dcc13d83e102a2054c2d18ce30f87062c02180248b471d5413d8d09009e168c6a9475584f60f840a7875506e61f643e18d2d009a337a3e1c27b07c2354c3aa83730fb2010c67185a38aae168a3aacd53005e06240a681531ae201443aa8ce3042e010c06083ef24411d566a9855700a2168e017926887ab354c1bfc557005e05340a980791eee1cb410190d5250a030213dc3e100ea06241bf837307aa009c017802d00561f6413d43d58c020dfc1f0818907aa1f0c2d18c7d0f860dcc1c187d90082352c6528141239d168e1f0837f07aa0dcc3aa87d90082168a3e1c04900e201ac03c8cf924ba321a1eac60106fe0f840c482ff029a0bd40a983d50f860024024806b0472))))) (q (q (q (ReplayFast.packedGroup 6 0x54412a909881af036406b4d1d82124bea0adc15b017e382a68cc1030212009268ad08f02c1344617c823a9a1b13442004d09866230643e14d01863e463a67ec5a5043533e618e82f904e60862677c1cf0fc601a432a4ceb8a52481a673d2a70fc601b40b84ce3823a0512670c2f905d60bfc0654cdf85f20bac14340d781ae009266dcb93023628a266cc2570c25335e43a88770a892ab62de8aac99a3095c3119130999719748b64cc984aa0092662c31d213242c412b854498d31344634843a998713640ae4c838cda320a660c1bd01b208f265ec3510d7e19b433480cba162032c1824cb786620cb45144cb3865e32ca65ac19d03d132ce1968ae0995b095c1824cab8a5a14a433b4ca9860a42c40fc8544994b01b43f14c9d9832450a64cc01b026d32563068544992308cc3aa405f80be1952647c73b21310246048820084df09bc1824c8d89e20d4c37b4c8b821a0572643c5e50a89320e33485449903109c21d4c7f83f249b263ec32d214931de394835698e3178c9364c6d86960c12635c12109ca0592634c4b50801318e18e810d017e0572630c5bb25a9317e0d281ec98bb151433181c9056931660d2854498af094c61546638cb2198c2a24c5584a648d2628c19d03d931360fa821a98931aec897429d87460a7208fc055023d3116186931a85c70c3c171488b8c6a222a61fc33d25690dfe2a4837e84e315541384c3789ca4c7a615c31d24fd309e01c923c984b01548e946e389ce1b8a271c33909c5308601c9272983701747554bd987764782543c03723651b3e18986ce8f7b0dcc543405b80b61ef22d1c5610b452b7e26d92ec95b301c47b64aa7867e42343f984e70dc60594320811308d525a61a885e5037e42fa448c4c3082613f2447c10b02b9222e129810d23991b8e19f86e290e706ec8c944e389c641e2436c4df09f5219618e814d0166426c254815c8fb3046484247d1a26e05923e3c2f305ce086a3e1c4e5023605923c8c4fb225a1b8a3c4c3491bf91d5627883530de51cee17c82e9033a086a045c23b047e022c92a4731863a459c93f471b80d24632370c5d10db91a8e32d91c88cab0d4c8a845a38086085c0d745678abe4d4a14ec56b005e152c14e919708fa461c22b429d805e44ca14dc29d05ba0a6a2a7c04f2219147e86a92988967018488c444b8906120423e8bd887c305440a987c287af117433a43d58b0a179a1c5c5150e150dfe2b4867f0b2509c6132819882d718b436d40c780ce036a01dc2ff05ea05ac01d838b18760dfc60d8271186e30bc1d9844b184e08e41158af502d60e2c1bf8c1b0896309c11582f505fe08e41f08c3306e60f5401d815105f6054c0a780c70966062c0ef802500de0e3c61082b307ad12ce0b5803b0716112c063887323b60792063c0c7095612e4020843c889705ac1c5916907a90f861ea838b02d609c461b837f183600ec61d83a71f0245a461343d5871605ac1388c370c0230fa138c38b04e10dfe0b5838b06fd0f2e1e58d6d1ad20ecc6a343cb8796353c1d38d4a87970e841cf8d828543155c150403b879600ec03280f2879705ac1e5803b079a30fc1e38566879705ac1e58c3f07aa440c61243d582d6031c06f816b031200ec1e58c3f0ca63084063837305fe0bd417d8c1b07aa489c622823f045e443c5438071189a0af41c28c2687ab194c6108053031230bc01c855706e6080c05781970fb21d4c61385ef23a646d42bb8c45189a30ac86843cb82d6031c1e580ed1af50f2e0b580c700760f2c61f80df0e36306c1b982ff05ea1f64613823904562bd21e5c16b018e03b42b3403b82d60e2c06380ed071605ac2b3803b02d630fc1c5c07b01e50a8601c889084e305ac07680c6807705ac01d83d907a6062415082710b4a15ec1c59330879315e402e85ef22fd0e2e0b583d906ff037c06342a182d600ec1ec9168807706242ac816b007616042d081db1b2500ee0c48559007615ec32a92270b42028410b86af01d2079201dc03b0012012403d816b031205340a980c7188a309c8da8c2f04e21d841ff91130182080c10b8c2504f700e42ab8196807705ac0c480a104f600ec225827084f70624050855902d60f2c8f38c610ba60ffc05080e904e330cc61b8c45185e309c1cf8f6882d706241ea816b06fe09ec67682710b020e742ac807505da0bd42d08c6103b21aa41b382a100d20e2c1e480f087170e741f083ff0d450a8605083cb0ba60ffc1f04271831209ec0b5837f19da0e742ac807504e215ec32a92270b42168c050427182d60dfc67682a1096608b413842a199fa0e9467c427182d60dfc1f0816b06fe062413d83d5096609c41c583a519fa013c8da87610e6e0e7435180e701da0fbc6458c630a9e0a840ef8c688717351c0288cf91d561d9c3ce8adf1a8e01441ce838b088e43e46b244b3a68235e21bfc07506fe028403580f104f605ac1bf80a100de06242ac857f073a168425984b90a3e1b8434c846b07251b8669483bb1a39147e17682f50d521abc1b383c9829a053c3c8437f81be06241b983d50fb209ec17f82f504721b840b5839d04f649dc1b983d50fb24cd417a82ff047205ac1ce82fb01da323c6e18a87057a0dfc1db8cbd1ac20e1614a8adc86ff34945538d9a82d70f540c4827b0ab20bfc0a882f502a60e14138816b06e615fc3ec83c924b6) (ReplayFast.packedGroup 6 0x1a229b7c47909022f0264cc01319314db62a085370ced351e3f9908d03ea0d246a34c158c4230529b0c11b08fa0cec9b0536b86761f0a9b4c06d08d14d9e26991410db54d9623e936382364d8689487c2a16b42d436652838c2a4a0a9afc25126550a7e182829f04714d763258b50a4b30c6492c4cdb94b6336a9adc55921894d662b1863ea6af0b14165825ea6ab0b240dd837d0f1135a61678d68a69b135421e4da386a6368c1208136992b427c64a84bea68f097c182462b8b9a18ac36c534589da4b7a9a0c60f04bd048619b8120a46f134c21d4cc38646330a447c119246d02e626a83230172223a99fc06d21e5481e1a492068287050c0b2533d8cca04ca945c34125154cee18d816a8d9316f43645339861209aa99bc30d0d994cd61138296a2c716248b153339b1e1924998c74f265b1dd46c9532b83e20c3c38b46c98c2e1b226c9c2511b254ca603a8146a64f044c859528381fe09aa880c33f22024a0a992d0c50b4a49d2556caad17e616fc5614aad8b762ab2370c3250dc102f60cf80bca6430c9430f86daa63f0c94182531b85920ad2118c2310eed4c6610c85a50ac2174a986c09307d94c2e2e385cd190549ce32e9272a5db134422152d5832616cc10e52d38b1e01d40f44ce388fa338a05ec0bd043149861a3870124c110b6308842d04bd46ce19f91b2a59b096c15a4db383760d246d952c183760d2485f4d5d8666357295ac25126314ab61a785390a7e179c8c0425d8d82097418252a98a7214fc2f352a7a11a1fcc6a352a58b3e4a8e24983e4a52b0c24938529386223182947c18b031a079a945c2c706cd05ae269816aa50b49ec603527f833e02f410e527b8bc22c1a93ac5290bd1489e08e9226a4e712248d7527186660d5a937c7810fe64a0a38fc36d0e3d49a608d8144a467135c919526783d64a4c11e526389a61b6a930c2d106cd48ce2e5862b0dad35e61a68d788dbb135c36e86db0b8a172c919525d868249661628366a4ab15fc2a242698c2a09a2867c34b219d492e0dd90b2a2af06ec3c4823d05f2455a38fc05d0e3e306a91ec59f03d548d61a481bb058a48d43a887fb0dc64b5c32085df25c548d6162833f09ce327c0b280c30226344691a878890e70d3432f87010de5058e0b1811325ce21cc3738d10a1130d04380865f211148de19b8771211a0a5c0b081b1018608e291ac2f910e548ae2bb81b4804f009c2ee5227867219348c584e29017157c4055221854e08e2905c259060948263108eb4a40f42343f98d5705f2351a134c19304d147c62ae821ca3cf18c43108c86a3c71e0c6c54d47867e351a8f0c03d022131ae19b8c6a8533005408841218242139414c92a902c947762ad863ea3b70d0c1b34c158c621512608c3770875187602180410509186630c8c150c96304230cc6490c9a3032290c61d0a421862643c5e3190d475e0948654a3ab0a240228286a117422c6c751d3807a07928e7c4e7067e05928e6c3210c76134c36f4c9f867e327a8e4c10f21cd47062688409096a110a8dfc39d184146ce1ab908f1b1d46ae0fd80a9229546a623d8bbe840f081c36451a783de090a52dc11d0232296a8d2c5df018608f28d0c53b0a6619da8ccc487084a439a8c9c1292581463e2af85d4a31b04240d6c1ad0515461e2c586769abb357437251578dce455a8c0c18f031a08ea8bfc1c72582019c11e516d89da1bda6d2cda51b1d45a62b085d4a2cf06fc11e463384a618cc3118c5ca2bf1b0c8f151598dce0c148abc235056945462128487228b134421d4f818a661752149c7f31f021aec19b814b211a1fcc64f829301861ddc0f7823ea27f04a40918024a26f01b411c42938672139c371829302c932b63608caca2670104021828aa22f134488b512f8c5e1be456f4d1d89b20c7c68e50738c9641ca680c63b1a0144a63a787450289448e485890d0049440e31a84d52205355e273833f211a1fcc6ab511f869a4b32887c2850ac60a22886c06f026d31b61298c6c98b30434680828b04ae3162881c10d21f1050e3a78745028544063fd87510f8543fe0838288a1f3122484950e389de05c2868c65f056d433e277812d02e142a625b84a9087942960898144a0f313c484f4dc98af637223e8c4e50fa1419e29b853d0bcd416e2c385e89f03177c96b4f6d8c2a0a1a7a5c58103d93c2e21586570c463362755c769191a1a5438a4d59867e139c6ac92d69cfb0e8c7214db3867e36ca705c2530565017e030805e9bfb1fcc2714dcf80c204c26e4c57d0ded371e17c821898c713546314dc38afa19ca6ddc273060936de18e81a702120a126d9c1f5047242fc06185df1b4a327a398c1a90e6136be2bd85e89b5707b40f3806380c646326d2d08b25ad33161a88cc49b47197c3aa4d97869e42626c9c1190531322e26a8c8a9b1f139c8a14d8b865a0d5a6c3c1f90435339e278835319cd35f612a80f5050935ee18686ca9af319bc37b4d71836208f26b6c19d043933162f285e3198904e637c865f02721b6a6b4c633034a0a2a677c3510bca08ec2c58c8c99cf33bc6738c8c9ac31b441454d5d98ee1ff26acd08b02c9355e3718e1902c9354e25284b50811353e0c88cc89a8f4b5c87f8c9e9a670fdc7e24d318d8607e41824d2d863a06a431982869a53163c0f54cc3817e330a692c6151855348684886cc81b3)) (q (ReplayFast.packedGroup 6 0x1fa60ef8d271ae61fd4a1687e88feb077c69385830fd336e46b985791882362402786bf1aaa0f7c017929b0fea1cac5ef85ef22b609dc326917a870b34d40ef8d271882342c18082f7073a3554a0a83b7077636246d087c5047636c41168d0b05ee0bf41ca87bd198e0af41c28db88f8b1b0c18082f70d7e161492b82390be1148e69a81df1a16349c2918cc70f8a35546578c408f8b077c6938c41009e1b0c360818b1aaa00bc03c872d0e5643542f791b51b621f146b983731b691f163e2813f1b721a6c6d045239a6a0b2416781df1a16349c6208d55005e148c68287e925360dcc6938c41009e1b0c360818b0e5a1cac86a85ef236a36c46dac5850a8a151c8f247e9876e0eec6c48da108be1fa48868529001a06ba682cd271a6a077c1648c410a460dcc6aa802f1a16013c36186c1031606842a285851b6246d43b382bb253632be1dd8dbd0d5a3682291cc411aaa00bc6858d73282a15e46828523192630943b382bb2535148e2bc802f009e1afc033929b0e5a1cac86a85ef22b606d48bd8225088e46e488c8db9195e148c5438da10d4e36d2682cd0b009e34146d8542d8d821afc3388673088e0a44883542b8c8e3762a14c6bd0d7e508438594278a363612883d10722f534d669a8d1ea4ab15fc0f54d359a4e07ac6938c2d24aa348c1d28cf703161574a13857b1a69509e67b86c30d821514a138d359ed234d2a13c6bf20cd495636186c103160dcca138d2f0aba4952a13cd271a51509633e914d1879508e6b383a518a5508635e86bf0a321c2aa0fd41f187a35bc1d28d50a83f507c61883af1a91507e1d083bb186950762fc8dd2a8371b0c35f941a9a4f07740f08d2f01c6074c0ee8d270bde33dc88d8c84a83716142f84d278f9207740f08d271a5d50662c185f09a4f349c36186bf0bf20f5469a54178bf23702693c6bd0d7e348c68f940d0cfa18046938d450a361c2aa0acd731aaa0e9462045498a9615246af470986361c22a09c20b032d504600983ec8a17142c943540f882616ec621540d8a960e8c8cb540b8af6161c0f4427384e603daa04c56d0b2546168c28442a4430be49105407866613149f554038bc231229fec3130b7a310a662c6bf19894fee2708c4284eb0d2413a4ff1823244a48a1419b8aae066a7b1c31d213234c42f547639ec63fc472647398e721d8a34bc697206240041d9903a9fe340041dd903a9ec73d8c73283a520313d8e1d083af1c811a5e34b9019073e414a34bc383074e500a2a9c0b508090de634986991f9a1a5c7f1868f1fe20de47188bd90f2a1ccc01793fd00f201440268fd51e4e167c3ee4379a7fa1a6434786931fe23f342a993fb1fbe03a474483f306f21e543908f62a2f715e48bd4f6383c249347b153fba7fa1a4c34c8fcd03c23d8c613820927f54ff634c86931f9a1a5c7f1857d073a4ff2a02cfcf07423f12a01d00f074240c2a00c03901c942b61c090ad03714ffe7e88fc30776389a9bdc4df26f64afa9fec3a1077638c47758fd4a7f703ac74453f989c213f489686e2894f12d4253843aa7ef132421d93f5895a14729f9c0b704394fc608c833725e91c2638486daa1271324242909288b74c742e986c308b5489e1289226a7df137c18693ed86664fa427e53eb861a21b49f4cc770f7d4f9e39387b8a7cb120427f53e386ae4dc43c3533b8e0e4cea9f0c3510de14f7e2bf8392a7bb13fc9edd13d24e14f6689684fe8b2b124c2ca83daa4db171493653d78b9618dc36f53d586120d5a9e9c6fd0f1d1df635d81f10efa30fa23bc4dd08ee13ea638c33d0f210a76028829c8c570c94315488b83fa31c2138c31f111500d601a8270a3030bfc01d85b305da087a3cbc02d0001022e02e879680a74604045400780a6001a968c33925a14a0618e92808feb01743fa4c43898a310a12ec15104b94f461968c448e63156c398529d89be4a7427d53cf88be0e629c5d3a727164f3671b83b51cb94f2e240847915794f26009800901814f1e26f84e109ba29829e2c3310f854f0e03691908c27095c3148612873301bc1cc53c1a70a13f29dfc58d0a8916c6240847f17bd07fe0ff85b0a7534e9c71b93a91cb94ef619086dea6f74dec3fd529da53a1eca9ddc2f105ce0a1a9dcc2571d694ede31a8442a76b136c36f53b3866631229d8c4c5137d4ebe3af81ea99170c7c64551bb885246ea9cac25727294eb61de900298db053c63653a7a74e40441d29032a7574e9c71b93a9874639129d3c3b1077a3fda9d2c5b300754e8e2ad855d050d2f06324864d17814e8619093050dbd1e4626f8790a73f135c200539d86764bd29c7c18b271d011e0d180468c3b1874060539b816200928ddc25523754e6631e8286a72f131426189c8a72b18a475a5393890211e423f8bda886b10f4141843a885f10d421750ff8c5243fa654c31d19514e4617386f69a6734cc7ed538f831a07929c6c33b15cd4e2e81290490762393a8b5c31d22d519a61a6866925992a961fb8aa4a7130c341ab538786160c344b85385a1de059297ac4e125ea059213acc830ded09be13a826ea4271afc1299212a70713142618a4ca7030c2c186887aa6ff13142618bb0a6fb0c7c0a68cc9a1623324182537b8efe13f29bcc4e106624dde27e90ef02cd1ec627087b0a6eb30640b35373909220bc962885ca6e31dfc27f46898902) (ReplayFast.packedGroup 6 0x1a14288853d004600441bb933b150e110421d85d302b238ec07681111bb60984106847f116921de2978537073a38dc1b98e33075a38e42d087630a221a141bc92791c7e112423f837306ee23ac498824b08ce21dc276871108ca108244ac4ed112914461b9941f183a1a1461983a1075e30bc2884c3b8772391a619cc1d0d0a0dcca0f8c3b1866144261dcc1d0d0a0dcca0f8ced0a2130761b9941f183a307c288c37506ee144260fc373183e38dc722839f1c9d307e1b98c1f07560edc7fb4c1f86e6400c1d29024983b0dcc6768c3a8fd3138419b93c08e13132c98345138a260dcc1ba83770e12308c28c85030a1e0e7c6bf8d81097d1c2628983730fd21c241e5840d0a36307c1d08d7e8fd3144c1b98079081a146c60e83a11b011c261b9837506ee1fa434b85118a22141c25f451386e60dd41bb8709081a319434b85130a1201e41e584be98cb1464281850f1ace359484f4c4f83c63f0a618c68506e63fd41dc902703c63f3a342c68506e630c2625d14f2499311e81981e31fa130f61de8e7c916b14f429b852f0a82335c6b688b4986b03a47464c31985a38cc1d38e34985b0ecc1d08e428d0b0eec3424c29862e4982611c5170a32140c2878d9b1b3a427a60fcd830a36369a60ed4271b513046268841b080522561b9837711292f7e20d8404950f13446084709950e146c2888708950f403c6a68d4b0fd124ce28c900e8feb02141ee47e98a12144c84f47c5890211e4499479d8826241a3b3c6bf09d6427a384cd651ace141c84f468586e60f041d78ff48cff12d468645f18d4a18fa2c9c5a50b5208fa2c6c529269d162e028802d1b7d152e18985bd098a1b322a4c68d0abe1b448ca452387e60dea22fc5a524ea174a22bc4cd0e110c0e28c8302878f1b0c18082f70d7e179c2f6858704710e2e3008dac870b1af435f870a86071ab43fa42bb8d821afc2c582a30ce50a9635e86bf06ca146c388429d9b7a19fc6eb408b8bc22f5a03cc079011635bc1cf8d8481170ecc1d08d6a80f335246a683a71aa1001603c800503a2348c0c58005053a15842c686c30d7e0a9400281d501150a962fe85f90bce370214ec6c30d820dcc9df4079800a07446938c2d000a075403c808b83a234ba03cc3b100a200140e88d1f053a4384a0686010cfa50a46a240059a4e34d41c28005185233ec03c8cff053a341c0458d170d361af435f86011a060e2c68d408b853a341c22b8d13077a022a03cc3bd00f2341c22b8d1304fa345c045c08b06fd09f636086bf0d360f1a03cc3730d8612ec18184b10952062c13e8d1722c6158403c427d877a152c9a8808b8f9643543f440798bfa343a002cd2700f230c403c8d271a6a0e1413e87c90bde446c60e8005186a01748da8c47054a306c112845f0b06313c8d68c2300ce456c3e590d50a960e8c8e3808b187a03d422b8c1f0576312a22fc6c30d7e17c2002c2a500f2349c1c2827d0f9217bc2b6845f0a46506c1128c31000a06d2291c0791a4e311c2fc838488bf01e4693838504fa1f242f7911b183a01ac1ce9257188e46d402c8c230a4630f422f910a8a470ee461843d7895212dc21d42bb87462a1a152c27d0f9217bc6938d3500f20e1433e82bb189619fc3428c4f187a0f5c14882a52346308a1ebc6c10d7e0f5c3e98c352486311a13ecd2700f209f461842bb8d821af4291427d9a4e34d403c83850ada152c13e8c4b057650342c98c35073a17e43e28c46857719f433f8c4f0576314a1e3c58908ba19c215dc6c10d7a1afc2fc8c470e1a0b143e9427d80f20e142b68d351a4e1b0435e827d26b2115ca124079870a34d403c876121aa31941c280790bde1f241e383b10bfa1d9c15d804f22e61b0c35e85490f3a0dfc63a8c891b891e761c280790bde1f241e383b1232e19f40278d350bf217f43b382bb22e61e748bd84470d7e2f7c63c86750b060b04a0b85a318e531e636186bd02d231e4644c21722d12f7e36186bf0bce50b46e843c780f217bc3e4876121aa0e1469a83c718ca15246448bdf1abe1a146a84c89a8120f141de8d5098cb1b0435e827d26b21a846b387e98a962f7a3e6c5f91b210f1e03c876705760e141e387cd07860ef46a647cd8fd218046a643c79a6a115c03c876705761d8486a804f070a1b0c35e87cd073a0f1c6a491730bfa00bc64b8c651aee0fbc2b082170bb51f362a487cd17bf0ef48f247cd9a921f142fc8d5a80f3013c1c28079073a0ef41d891b51a921f146ad44578d821af413e86a726b101e61c28d350d821af403c827d26b21a846b3802f08ad01e61c28bdf0f9a0aec3f4804f070a1f3415d87c922b646d488d856d04ee0a442a782251ab6322464991ad197e019ca0d8d4922f6111c88c80790056329a649cd5b0d861afca0c8d6297bf152402791b50ada09dc148854f044a164c33e8bdf06fe324c017929b0e5a43548f24c938d821afc6b187d31ab52f7e35f85ed1b99115e2a586c10d7a09f49ac867d08ae4324a04479f8c023642291c27d26b10e165ef83851a6a077c6938c411a16013c361830105ee1afc6aa802f0a4608e464985f10aca45c2291c0e70a451cce3cf873325352f7e1c28d3503be349c6208d0b009e36c48da8767057635543f4c02f2535148e69a81df1b12148c2fd8db08a4734d40ef83850a46342c36186bf07aa1fa23fac3650cf1))) (q (q (ReplayFast.packedGroup 6 0x97a36ac7ff0306231418b81f520ce0d4436a87ff1242016c23985df0a7a14bc1b9881710a20f7c47580b701be08e40ec81d51ba2174c62648eb8b1e0c5c10f85b309fe4f9c301485181c60c5c0fa8850902f0c5c0fa835112421bc429b852f0b42205c6d880e310a303a44288238918b14f429b85ea8dab419c3ff89210de2016c29e8537118a35ac1a981770bd607d406a80ed0caa08e415887550e2a1b4c36a821e85631184158936c918b14f429b8c230bd607d483383510ffe248420d8d7f1b5a24f435f805b08e6008c2a084f90f6a42444628325060a23ac9ab8dd091d71ffc49e853d0a6e308c2f58921083636b46bf805b08e613e43da9091118a23ac061881326f2200a475d0670d7e14f429b85eb06a20c940fa830503ea008c2a0878911d6097a070c1f5060a008c2a0821f0436038411c81bb033a097a462c53d0a5e174c66b88c51025335e0fa831701da087a611c7ff127a419c49086f10d7e016c24a84ed213e13442104935899a1d9a46ec6fd0dc1214607881d304311ffe611805a8feb001410d46ed86424b0a1b4c37506ee48b42178cd680b7207c29e85370bce05ec617805b022b248437886e9195e1c5202dcc2f12421bc43fa837306ee039c07780ed02e6016c3e284ed11ba119a02dc6bf02b214f429783731dba40ec80c8e651d4e015c04490d920d2016c6d38caf0ba5016e80c802f06e640ec0ac83690046006427686ed026641c47a2805b089e1e643ff811510a11fd61b987f51269374618d86fd06cd356e1ba84d9017e100a495c4d70ba9242626c8d5a91bb30bc49086f106e6008c00c83770f8a11a433781308de31bc4465c173103d23164148819112b0c3463046f18032008c37881311196432446286f9112a2312463c3091b15225627a88a703051bc629e8537004600641a6865f112a09043788133109217aa453c32702d521768468dd12109212616492e69083229c42e88370622200ca0788411091225646390c90df2225442788a79256207c46e830d0622229a46ecdad1082503c48488dc90830dd405a84d90812100c2d9840d188520ce41982491081231e86480230032231c37c908f004600641618cfb026622562448894a11f04c446588c4918f423c1618019004604c446588c6a11f43240118019211e0d3409888cb0f5e2312465c37306ee13b432e8470916b13149f8483b916a232c08d883aa11f008c00c8241026633ec463d0c909ea23148978182918b36b442788c7211e2312463c8e3118e324c49548c5a286425419888c4a19305ec40f50c38e020d1c6c1c3151b0542568a187c3119541e61a3865f058e0adc1748ead8e024a2a74ac30d09ba503a73ec3231add36c61b98db125e20e8c72ec3b11c6936c61b98ff5187a409a484c3311b6224246edc47902364bd26e8c11b123537166e28dcd890213ea6e2c30d27d1370619893e89ad7053c6b54d35821a34d26dfc353048136e691f87b49b6b1ecc27f4db1898a130c4884dad89c2213a6d3c14d09b2427a6c8c48127e1360e16683669aff130c40c4d778c9205a26b7c0b3215d35ae35f90789acb163c3454d6382921d143c283569abf4f1408d912898ef430c3f882dd18ed356e05a84029aa302d46454d49a12a4cba367d32f212a1b3a69ac37709aa4eda693c4d9016a0572691c3091a11331e1998cc69a3f0ddc9a64d1789b603b4689c32702b9343e1a890be9a0f0afc9184d05861a342267fc0b31915329e18a8ca699f7094c1a690d099db0ddc31d8cd789a6110a663c30924de49c2090c2510c96048265fc4d3087932be35e814d09b6427a653c253057e0a2264bc819105214f42978011003e03042ed8807258a170c3f790211d5a1dfc1f984fe99270c346c54c8984a60afc1a082b298f30b3c0ce828a98eb4f6c4364c73867a4a72632c3330f21313e089864108d9311e89684f69863133427586fb0a39133e0a684cf0ecd30be0be881e927b0064633493582b223da437c5bb0b7a21ba486c34322c90566486815906e630bc61883a7126a24f40f19404986324d4617890d02b20dcc627893c985f24341d083b3126a30c22a8c551282524f61b9893d1ff20efc7fa493d875a0e9c802490d927a24d40ac890d03c630ba619c0e31da530be7e3839f1fad307e105827a983b1a343b44a8781d23a5249ec3731fee056449a9025076a311a49ac0ef02b124c61a69156921b243480183a3209124361d4839f202123ae07690a290ef4dc43f7415990ee056245ac119023a21420acc8b502b20dcc7e883a51f8d22d61b98159075e4ffc43bc37302b21a141ce852f0a6e168435587628d0b4e9c1d783c507763fe2288c4ed097d11d61d083ad1c71066e01c819a82b30e7429b837308ea05649d588771cb9056623a815906e60e7429b83a1077221dc723447582b2144429e852f06e61a1447583a108ea2a1c45a890d0ba624f42dd8e4891d72a1c1ce8c1f0a22108245ac377246d1a162978537073a23ac1b993ab1cba168429e8377150e10ec25184d30ba6397c45a868491d7056429e852f06e60ddc1d088eb150e10ec26985d30d0a3922475c52f0a6e0e741b9815907420ee472385a106ee10ec25188b586f2119a0acc537073a38dc1b98e33075a38e40ac8877a4f21d8a342c9090b7624d20acc877073a14bc29b8e3706e638cc1d68e390b42) (ReplayFast.packedGroup 6 0x3ac63d8219041e0dec1e883ef0ea616341e4451f84fa36041cac3a31acd09f613e8da91ace150428f8c530a4615a41ca8cce8ad315a40028cf300724a7a2b4c00519e6155c39690d52471148e28f8c530a8200146798d6704fa36a42918dbd0ca6333c0268f770416372c13e8da91a8a1abc2bf90c68a4718046ce451f8a3e15a46de4389800a33cc29183888a83359c2a08dbd077a314c2b4c765283915060028cf31ace155c01c827d1b5235142bf86af0a3e314c1db8d9d1f06372c60f875b0f260e041fb80ed18f5147e0f18d4484fb09f46ec84b105ee0bf425b84731ace147c667846b089a2b6468d82bd052a2dd41dc83bb1b7a0d84629451f84fa376428f92771b79147e0028cf31ace15a434183b9229a147c3e5427d8b1209f47758c5284fb1f746678d4504fa04fc6d444098d821afc6e1438981d231ea110c5830d821afc3e9867b088e0e241d683791b79083e6b38dcb000a33cc18084bb05de12a463d82210812083c5524513884a121421d44cf868e45b21f0c2f905d60a12056c003014e4e6a051c003015a028a1b9c0030ac24d4a158c00307c20282006c00d2335056e0018669190d056606a818280470c249ee401f8e261eba001c8cb0005006606a834f21d1000e86488e30032056c35f814d2192000c0118541003e20cc1258351105e02cc19181f52582322c9a3401f8032056c26789210de2135435f814d213e13b43e2801f10261e7427f885d0f65007e00c815b099e248437890c902b2210c46c801f11f9056e8648c2f0305007e35f814d099e135484f892109da120400f88f909fe43bc9e2415980321afc86481590a2624840c186f1029a056a00cd0c911c600641b984851242432423984870306007c27f87bf0e5224bc19982b1280e0d5c184830b100e20da158c473003e13fc3df8729102e4cba00fc40d003e0ac240bc30d06120c2c4578807991604340598ced10fd0dce8648159185e24840c18dad1a3e0434427837311e22304480830910262454261932f227a205a1b9c84f219230bc0c189211b5a0064403833f1a3e0434617892102b20dcc41d87810f6621049ea88a89083204c40b84c3252a22aa41dd08d0fe6421462792be80330064427470f898a0c3429bd3e909f5006648d84e5107600644908491091e144c47e9101120100662728023003204cc86484f5030613cc0a684d5195e427c29b8d35108114de864853706e6150438786711b02333c2278dd8907743246178921030613cc68f8caf021a2102414c3332711207e1a78fea903313ac37748178f3a13f2409c41b003d201e86488e290070cfc3e1847925f9143e1a0850e8fff0afc89047f589be30fa3d8c33d28051df61a38dd08ecf0d0c85f4709a10208b47e047038166086236ac1190fd114f6623901e8a5f1bf4597450f857e49aa286c33d0ef9103e39186cc88030c043fa437587520f0c719436981aa433a158c907081e23da139cfd91f8a0e8c7e740e1862a341a02dc20b1d01004685a92d680070044001840d003e207a008c01112421e74001401f86ea2422008c003081a419c00884cb0e124e943b3401180b6123c00188f70822241a001c0030a1e0384833805b00220dd400f8273099e0da415880c1083a472a1b4c4cd126a0bb486b427384e603841b488070496204a1b4c05b04e6419c20080030a1e03841ba836909b202d42044369a58e0534490847309fe1ed484886bf26e60da4270905d09aa427c27680ed19162102200c00301c2419c02d847302f224840b98d6b09a235ac2698c968007143c13980e120ce016c37480030a1a248437884d30e29000e35f80190022007c84f814d08020304001440180320dd4200450f81c2419c35f85b30a1e14bc37486d48a5f038429e852f0baa175c02d8703064e2b7c21c8d268e07038429e852f0baa16cc8338703124200ec49a4703a0ce03842878d6b04e6485236ac03b213d143e29e852f1256175a158c6bf09d6143c29e852f0baa0dd484f840906d20622139c17b20ce038435f805b0a7a14bc00c837504e60ac438186fd0baa05dc36a909f03120da4200cc6708011b56490847309a2201c40188190f6220a21b4c86f10fe16fc48842b184e6419c35f805b05620da426993a525b10ac6070853d0a5e17540bd805b08e60ac426484d1192e2482158c2b103022482158c0e104e6419c35f909f02f6016c239801906ea319c68682b084e7419c27589210dd2128c0bd80e100b611cc13982b18a7a14bc2eb92d9192d09ce29e853720ce13c427589210de2016c2768495073a008c00c81330dd20d1c070852f06e600441ba841b228e343407485d507be0c6c3d78dd124ba06bc0ec800104e63cac798855724721e341e48f1484e713c4276883a82b7135484f84ed09290386158817b01c104561e48753183d0386158811520ce0c8c0a686bf0a7a14dc2a085eb06a207d418280e10166057410c80e7047206ec13940e18646053429e852f09b2136c2e980e0822b419c15884cf022a0c8c02d853d0a6e17ac0ad84a31ade0c8c6ad853d0a5e174c56f843906ef02cc0ae415b8a7a14dc83382b10bd6356c191814d0d7e14bc1bb8caf0ba6056c85742b1a0ce1afc02d853d0a6e008c2a087ff12421bc436a814f1ad60d4c0bb85eb03ea035411c865505621d5438a83250da6086c182819d2442)) (q (ReplayFast.packedGroup 6 0x358239dd1cd05fb0d0c17e90990e761e7405b87330f3a085c145855f0686174c06f85928f3b07d4851473383ea0bf418a83430e6633e48c083048e6707d4399819d210d1e66342938b185a1d9623a8e328e671ccc2ac80e918a11cce1a182fd0b6600ec0fa8315195a010406c80530b4a0dfc06f890c85fb0c5417e8005050e0d0c1b386bd0d7e060431a870a8e3b30640b246f18992437424784b508791bbe2c2841f22111b760fe926c8d6311e427d46a385ee1bca350c66b0cce03aa34ec32709b6042c97d437383ea0dca34dc1f521d20dce11c90af06e6086234ac4ed0ddd1a461988683a252059213bc309265d0856016804f21ee09da108c211042a0c1233dc4eb0bd919e6106809e8a6b18ec86d44098a660b0c12985350a5210222c1c325264218ac86b85c701d50bde2c190d70b4a0bda331c06b221513e62d2858501d5088e274822284eb13849c284f8811f169c04783ec8007000c13a4645800632a2321c003274118ce0018d4e8bb7000c66445b980064df22c4c00326cd15ae0018d188ad3000c60a456780064c2a2a7c003227d151600186dc8a83000c31945278006321a291c00323cd147e0018c5881af000c06b44b180063312065c003019512a60018ce088bf000c641444d800632f2029c00300a5112600186a2881f000c9a94409800631721ebc0030cc50f260019310878f000c982439b800643b21cac00325650e2e00192a08713000c8c1437f800645d2181c00322810bde001871c81d7000c2a240258006009203cc07901d5037626284df081d01e603c858f01ba00140f6807905ee03bc2fc879e85ef0bdc181437ba2264a42181c6c30d7e416a17bc0dd00f2163c002830105ee07b49a180030d821b0c0c681bf0a8a1afc85b42bb81ea47da151c30d18fa35ea13ec7291b1503ae06e8079000a163c0f3407984fa03ac03c82a301d6037435e86c105760a941eb42bb8006001436186c105de0bf49d1938f0a8a16040f242a58d3a4772150c00519aa34e41328ca2836f15642ea407984fa076c07582bb0a3606dc06e82a305420bf417b82b50fba15f4152807911e50a9600186c30d820a942a242bb81d606dc06e82a305420bf417b82b50d260e12152c55b07ad0a8625884b705420a9415d867924ee119c0bb813485770a9435e86bf03021c32152c00300c21b0c36082bb0b2e166c0bc82a50a890aee36186c10d7a1afc00180610b2e166c388854502ee0a960108130836f03ac0db82a38d5250820dbc0dd01d612c417b82fd096e0a8c34982a1036e0acc8d884688547076c07184b1096e11ac06e82f705fa0acc65d830105ee08e469f8c851a5633dc226822b112d0a86349840884fb34bc06ec0dd054a03aa110d0f10582177208ac005022a088467441158416082463740dd822a001406e8ce51b1235542ab827d04060a8462083b71eee162c0278d732362342a150c30105de001414ec0e9043109f608a80dd1aaa3624075829d022a03746aa800519ca155c01c827d01d61b0c36084a90d7a12dc18182a10bb60fbc61087950e420664130843b0d4218fa150c4a9096e4c7206ec27d01d618043e68d4d000a000436186bd0d7e037461c83bd0542080c2ec9325231e0fbc1128d9518421e3486a85ef0f96153c1bf8d990d2a0a8a150c3bd000a000401c86c30d7a1afc15087bb07de1d4c3ad911308be174c2f787930f9608942af854f1b2a2f641bf8d850d5a0a8a06ec0dd000a0c0425d82ef09521af415d40dd81ba0f1a15dc403073509f608a827d0bfa17fc6c442a39b320aec681429d87660c0c6d0427d87163632110c20d18b5045608a80ea841f30042f08b048117022c57a41158d7a1afc35583650e1903ae0758dbd1a8a09f46c0811503c6508a0dbc6c10d7e15f4338411581d636f46a2820f0006351413e8d8101d636f40db82a30d861b0435f82211ba615ec08a8545053a23fa151c6990d5e37642248da8853b111c36086bf0ce250ac47d41158af6001467986c30ab2359c08a8dca844309f47b48d80841f076468d41b781d636f413e8d811a8a001467981d903c6346c629917b005a1cca075d41d04fa36040758da9075a15ac6a286c109621afc25b81b71a36161c10787eb0546075c348867b18a6375c2238c9b236e1f6a107c0030d8609f46c080eb1b5206dc68d8587031a0eb42c784b1096e376423384490d062f6c60a86b0836f0eb40028cf30a9a01740db8dd926a246dc8e341b780ba001467983ad0ad615342c1942d0cfa50240db87c90522456c11040eb84fa36041ca8d4501d61a6c15d8d1b04fa3604a168583283903ae13e8d8101d6314c1d8800519e600b46ec856b0a9a163c1b681870d7a1afc1bd8d1b041e465c14e83c905220e2475b91071b961d848f586470c86444c2938be10b721eea1e4c27d1b020ec40028cf3005a15ac2a686bf0792148c325851f193645740cb4523a20e191c5bd451f8406163c14e867d07620014679802d0ad615341b681870d7a192c3228c9b0f32444c8fc81990b7209844058dca87931af435f8be10c922de21c4c00519e61b0c35e918f0406309c6b3437b84fa360400183b1000a33cc2a6858f0d82083c8cb829d0bf217f46e985671b95083e1d8800519e60144016909c81d735140eb827d1b02346c0028cf30d860c04177851f0bf2374c6b383891b3a) (q (ReplayFast.packedGroup 6 0xa84079886b114a00ac41e8173102100ae461825111ce057c19b84e10232060c8a1874d0e9e1d443a287750f4e0a5c270814b061e061426a834511ca376c23c849b0932051c0a282e526561144015810103e61c7a079c17f059e081416482a101e6016c0c183291072342446484d5068b1094244843a865305fc1678205054224746c58781211a1f64425420586120c2c43340f3840a05fc079818d002e00840c586f91b461d5432a869901c607a2079c05b01e508160bf82cf02e6053c02d8329040a03ce95680f286330f740f183da840b1afc1a990b083e3136c689417fa71e016c0c6818f01e6038c11c823d06a24aa20b7c4e1022b0c4ca0740f381e6218c125888881e7091c124886a80b7016c1a0811501e60b9c16681f102f605ba079c11505960454298938f01e614e40bf41f1822a016c1a082e70322062c1658285021a203a08ac05b06860d0408a831910d105fe04285a0822b05fc362811500b60d0c1a083470a7e14e429885430bd20814339863f03e214fc29886c50baa0d14431889d0b7a35da1a2c18d0e1219241238878840b0d8c0a5817f022a016c1a18341068e0cac15082d1040a4a3c273859f068a091c4338875062230fc262907c868b016c1a1886311362234171c3130b7a10546214205927e22f41ad888082ff016c1a2817f068620c4123882c82ff05fc02d8347068607c64508247110105fe08a805b068605fc43183410686221c44286bb029604640f8874d239d07c61a08343110e0944187832b0eda0b8c38b417f80b60d040bf81f108ae00841a08017068a04c42a183470a7219cc1958205116e192408c83591e49081635d814b04a24cac999887883e305fc35d814b00b60d0419581f1267621ec9af88b883e34cec468417f831a016c27387f706561d340b380c306561b941ae87ba822b016c1a18341068e0d141958205022a21ec4a288b910b223440bf889e822b045402d834306820d1c19586b906c6052c270835f117a220446a88a1062207c412887170e9a450a1afc36306be016c25d83410686221c1a28017004204c408c83591e4d12ee08a836309c212ec61f47bb845e08b475e44bd88fe4fc225dc36300b60d04845845782f6203a1b1c05b068a212a1afc35d00b50d6e18986b911aa2284128854b03e21f7a08ac1150542016c1a18341068e0d141958875127e214c466889b02fe22ca102d33b022905fe128814b0d764cac3a68d8e822b185402d8341068e0d14195817f08ae0454440886710f220b443488750c92407c99687f8822b05fc2a1805b068e0d0429c867306860454123889c822b18541739263068a0d1c1a083430c2a115c08a835b040a091c4504205840a0c661238886840b137c0c58649063234ec1024319848e2212102c649061e4b441028f60822b24fc42988cd11360454459417f80b60d0c1a08347068a1eec18c835f0b660d1c1a08345062612ec25e83630c2e22f427390410fee424436684c5101a05fc3e6436386c622da286c4d10a250d7e2a18347068214e43398343068a200418984bb097a16f40a5816906be22dc4a1889d04a2139c2864801848e227a25ec8cf0c2e228a25dc8570c2e20d21b1c61712450d7e30b88bd0c92228a18cc945128222e442c88d1113e0456187814b09ce07c496840f385964a3a02dc05b02f614c435e853f0baa12ec007801d100a045406080ed1a19016e0c7819100b60c6c182803b0b661f14007801d002e028406084bd18ce4e7a02dc87106be016c0c78017032203cc182405b86c60d7c18c80e90316083402d45f1841a082c73f435f86be200418c8531031a063c2a1819103160c141b382d103d20b2c2f8818b19e2375410587ba90030d949c7431980760c6485847eb9ebe0824743431986be0c641838827010a05dc0c088151002208c20a93fa86bf06340c5835f03c91f3649c88b30c2e24ea3e4c3392662363a150c17d030205e4010800f02222034408880109220c2415082b39a122082150c4c9084a10f2131c26305423bec1db8ef685430e941d58ef884c737bc6f6839f1be108c620c851c844f18b487c416f8f922034010800f0f92044415982a102de20441138d452161089e128818d002e00840c5832b068a0d0c1a3813110022024415814b0232363c35d8ee71e223c243a68263044e1c5a0b7c2a10566063c0c88d45060a05bc4158351049220220b7c309236620041848251031a0d3c1a9816f101220ac118816b104d08c635d832d192635047c88ec304621e02150c021001e1f2408882b3031e064415083050f9a1fac41547cd868e1f323f5d227104212242208489084a0cac00b80210c2a18b43468827087a128c3f5846b10220d1409847eb8622130436587db8fe21ca49ea42a185421a7c85447cd86a61bfc0c147cb89da49ca159c00f002e00840a7814d0f92044415981310f961f3441a811919711f360108017029e0acc098818d031633d46698cb919420a541328d3d1a6e1a346a147cb8566053440742b385ea053c0c680170042064415947c98322062c31a82868f8b053435e832721611eee43c88670c2e21ea159c2b3267a0ad23cfc45f224d1e762bf919e8e7706ec890473382a2054c01287d72625085e18a8733042e0bec95c440f9e3e3bbc09d8e2885fb08fc2078238842f1e743998343062a0d9c17e873b042e) (ReplayFast.packedGroup 6 0x23b4419884d07b6234a426c32d109a4f541ab88bb0616318c43e484d8f0242348a1884e85b320740bd88e105b2138442681731039211e16d8918905b24148a888f48e9320743a4892905bf0b7c412c833123d0b7e16f87a782e621323bcc37106de052c270922e8e93229c37c892c86db137c16c42df89c20b7a066c0d1019a009216fc14b06de0dc435c84c50ef21ed417242db86da207216cc37106de13ec16f87b305b60b64250436d82e60db200bc4c5002e1e2a1b6c36d02362132228c4390aa61b4480c42e18ba2491216fc37106de14dc16f82e1245d0db6412836d06e2137422887a70f6e13ec26284c3103a20b43d58749109e051407f885302e6211a429c3271a4d213e0b9885a8a27134c289482d905a2074425c17b11c1209641988251066213c419882d10951a9e35386ad0db520fe0b9883e90a305cc430484f82e62152425c17b11d121166e485a0901b13a440648438c761192420c6150ffd20b6272882d226a4f1241ec2d720e520e630a86cd0b6631a241bc781004120d604292a4906705f440e48318cde46ba118c4cb046120be27586ff0a3920b61b8836d02361142415c31522ed209e0a28e190d0d085614a82149047035c0b8482189022ee213cd08d0fe609e240dc5c501d5206626686de902f01741d091c723864a62297c4d30a5d14361a3831b09ae143240ac0d50479204e37f8818902308ac02a81b28b4f15f434985a08ad3157c2d380ea801f003c2b44809801e202234dc00f0d351f7e00787de8a1b003c2864513801e144a297c00f0a5d14c600785308a73003c29c479f801e1e7a27cc00f09f11a8600786a085ef003c17b4583801e160a204c00f0811028e00780a2815b003c056415b801e056a001c00f0005190e0078642901f003c64a4589801e16222b5c00f0ad5159e00785668a9f003c2a74545801e15122a0c00f0a81149e00785268a47003c291451f801e147a06bc00f01ad117e007845e8893003c22443d7801e0f5a1e4c00f07910f1e00783c68737003c1cd4395801e0e521c5c00f07150c0e007830281d7003c0754025801e009202cc05923bd182e30586da80630224018480d884a1214235480b834231322b4c569101313541cd90f8834f069c319403f83d600fc0f348079f6e1b447dc42ad855a0a9c18240fd84b203f235ac6350d69201600387529003185c7c686728fff0c9c9da47f98a2a0f4c86f47df82a20e548c047cd89be35723e2c1f50f111a6e1a481f50472071c35e83250d360e540a8920a8d370c9435e834903ea4604892869a8f7713b432e86f906a21bca39dcef1027638aa2a0c2c30a81084600282108a6b134c29a4731829e365a23ac3af08e91c7e1dd8c2c8e130ed461e470385e24882079c4c901e51b9602791b4844f134c1134223890a088a367c3410ffd0aee02082ba8d930b0c67d440189ae4f5a180c2f30601023e1fe808e85df0bbc20046a38b9231fa14fc349053d15061a485408ce70c3c364463f86124ad22f8c25721fd17a62ac873084df001413745438682496229fc3371b2512a6163908886030c04254453989da44ac36e86a08a6313b435086f28a5f13b4289c31b068e143637e86a30a5d12ee37c816a88ef0d1c380824087b71c543c74359885210f2195c3250ba249420c7c7bb1dc608ac7df418b8d7a4c7a007c00f031e062c159881a86530d4418242b386461c0a015c02b265d09e664f822f25ad00c60188c4a840b094499c418d84fe0b4a0bfc5e11ab104062628dda80b70b0439d402b8f0242343f9835c80430c34997401d861a35243c54017a1a611da007c18d031605fc0158615020205cc0be800f059e0b2435286a703d20214074862d123a005c159820506ae1e0c84884570652234200bc021002e04c402d818b10d6230c41e88d7023211fc73b82091e19003e080817d123a003c02d810102e600ac29885430c7e05fc19382d30f8a0cac1a688df040a18541ab87870efe09e442b885f07b6137c07f801d1a4e211213cc05b0202003c01585310a8618fc0bf82d30f8a0d2446f827906b221e213cc05b0202003c01585310a8618fc0bf832705a61f14195834d0692237c10283570f0213843c3877f0fe6185400e82791a4e03fc1edc3570f0a1c940c6818b0902358c969868a84f3244c61f8892803b130c6e6400f80b6237c0bf802b04f2040413f8d27058205f40b98615001e005c010801d07b64e0425d885310ea24ec367912289770acc1ab87810f064234848845710b2234424dc4e12285115e2628d7a87b718ec015436389024c0a1afc47d0c961a1a080c101049620121aecc9f234a4b5a1adce651e8a04ec782402b805605cc40d4359848a2272159c331065a20e2015c02b109503ce27484850a3900ae01580f3124506162de8c4481e700ac0bf805b030a03cc169817d05660404102802b265e1e0c3c390910efe249c0c58345116621d43e69155258a17c405a890a868b138424082e5898a13ea159cadf0f8a0d3438940f3830a0c7c0794191890222d20c2c10102fe016c29f85310322062c0c18185058213241598321277a1ebc14686fb01fe175c0f9850d1192240c49b42b382024e1c68489170543132428941f388fa357a0c2c101040a0084007811100b6060c84982b28203016c46f40f38322062c086828c805705fc02d82cf0592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2462598cba912822bdc2618b0189fa1ecc8468b67228628ca236c48708d92bde2708a3295eb3b641158fb0954b0c2c5014a7382e64e5a49fc173127d251e4a3897e944f0c34501c48127c526ee1859270928f09144b5494584922be24a1c249049629ca4a0c173127224fe124897e927b0c2c6c5493b86a602bc05280df079124e60b989b0926f1ec45de4935937626744db892f890214f626f853c925b16ec564492b8a962fe20ffc3eb03fd24a60d78045008607c2216c42d0a21249e24391ae924b15fc23349238bc231ca3c5c4ed03d611dc3c54919923217aa45fc0eb110222fa10ac5770429182e35e92c709b6182a490c47f09022bda305c60b1101247e1c48218923b16946d7491b9df204ec795491983f233f213ad30f08ce044c2398274817b07d405e81f5217606f4293825d0d5911c627686e708e1245e2408bf483233024605819117211b4e36985c71e2509be1378218922b19bc36745118d7e1442489c425197d24462ac91f0921f128c8de4909a3de242247cc4ed1af1103e088840e8afb23e4987871b03d615f4462446988d22612485c1f7012d242645f85ea920f28244fc92db140d24162768ca503d61e2e6e488c488d3261c3c58974839f073c23448f98ebe23e21e7c3cd079d24068d888f8879f0f3c9d748ff843e23ac2e948fd871e070403940fd824e03f247dd0f5118923e692a88c583d623140f248f78776309a3f1c4ed0fc61d7c9b448f58abe23c2479c529243d12e625c842c8ebb0d0c0fa8317219623ac2c985d282a305443ae48f19e0e0872477c19d19be428a476cefd1c9e04ec79b48eb843e158410c44b78ca2173a222c1c7025e1112216c4b7085a0c12474c4c509862c02473c311137123961e283b91c69238e3a290a491c31094244921c91bf12045e648db89da171c2e684b10d4244aa46cc12f024e1ab234ac6a10d29235e08390e691ab18f48a248d3884a119c03791ae91a30ccc1968a2e919f135c32148cd8a4e14e2465c4ed0df2447a464c4c5137123162ae85a091871be46df48c1874a403a356c6ad0156009245fc1f9043d0ca635f81f5065122f68d88faa917713849bb48b98aee155c10a48b78962014a2d5c5ab26191bd611986f49167283c51d878b1471198609781270049195e10e821f03a245222c1c4db0cc2195c2c148ab84a60af22e7c5cf0b9203aa356c8ab00491a7e34f86ad051122be0028dba904b025c97c83eb104922a697887091cba3fd2346cb31179a4b6c5e746578cae1a344544823869e208a456cfe31e4e04fc71846a3a62a1a8a455c389229522a644087fe914f0b240f248a5a7aa2d82451c71315bd22861c783dc913f086410e85591dbd1926324918b203d22760ce90a3043a1b4466f489b829a15ac67c81f70315168e97485a30ffd225e20c848f07b9224e2ef9326911b0c940b54851838e42ca315c851047111263158448911311249f04887837607a2442c2590049196e37c862b0b064c84293865b27c113be21484ee910317342e380ea8c1f0b243178c5685530aa4307918690ff14b47ae487d89c2294243dc5bb0b7a2aaa42ec419091e31a23d6c333065a2e5a328c6c1224902ee30286510f5a02ea3bdc33110b902ee05d877a8e3302ec38c487983ee153a43ac331065e280a438d14313492116824904b0ab22112437c5171cc921ae28d8517203121a66288cb50582339a433c0d9213604da431c48117f921861658c5090bf0c44a07485d865a289a41cc8390d95216e3ec8b9482c706ec0b1485983760b140b1c9310186058a42bc4c51b720d123bac50f27861b3a38bc74d0e9e1c5c3ba933490ab18ec22048538dc21f3c232485181f62142391c7230f1521460368136909b0b3410b484b8bea4eca277c10521cd04b6337812d09dd211e337850e907f18d48a848338636162236bc4d306061b5a416c635194d096e12d90ea904b198432b80ea903b07ec2a747db857e085a3d3c25b0a4d1de626986db0dae0ba42e585c508be1e7c75a85268e9310ac66c4535884a4c52277cc8d084a13c432a885108d502ee05d882489430c8c1bb43c989de0f240b8449783f207dc78944578fb64cda16cc4d30c5a10ea05dc2d9103902a605480bb00490dc637382f685b7156c2ac87fe85b30dc416d82d9125211e4239862d09aa41fc48c445188360fee253840286e3249424082d886df044c93e42db85b61e9a1b6c30d098a31dc22b436b8c2e0a8a16dc4c50d720dc41b7814b09c212843c0802110950b6640e82d9104a0b6c0bd86bb098a1de4a03883e85b70b6c48c881d02f624a416c8825103a0fec470836d092e10341f7836b08a21054416449785be13fc3df8729252a22b21b6c90509860db21fdc81d064e0b6441286bb07f620741938d27104a125c2618904892f0b641b6882487f70fec69388da87f7130c3bc883e85b30b6441242df821a14d216cc2d9098624144238425103a0b64260874905be20cc0bd83270d7a125c0a68401109a13b425f83e70d421e9c47083e9064e349c1cd80ff016a1094348811308d611c421c806500d61ffc1fd80f090a311c42439256909f1744857484d903a214440e874905be211c16c883302f623bc1938497066202d46938c8b01fe22fc18493d51ac61e043c38075211a1dfc0b384ff0186103407848338986125c4a3890f02f6) (ReplayFast.packedGroup 6 0x23048f641d783a207640eb800120b2396c2a683b10b1509e627f87b521220c5418b846915262b5a0c8c10314da018c0bd817704ea150c27f87b30c3a09e40c8461d898617a69f889768b5f01b4098454389fe1ed484887b3020629b41a0878f24ba150c16280e105d20c5c23485d902ee09d46ab8fed048e24b213acaa512bd018e0318a6d04e91186240847f14821fa45bb427589ea1c2c27684730206248413a86e711a61094237846684eb1094385834711f21f8c13a83650f16103e0718a71045e08b475d42758e160d1c1b28a7880c7040c0bd806283ff13d421041ad81e201cc1ca412f8c7a043c0d64063820605dc081842514da018c097836509ea1c2c27f87b70e8a0d1c565847102264ca4482412f820613d4536870b00c61b9c2d7842509da130c1628acb08e209d4097812715ae0c5c1ca89090a5214cc2c385d306fa087a031c10306ca07fc27a8a6d0e16040c1a384ed0dee16bc210871b08c219ac47c840f00c6038c538822f1d7d15f69f889a2881f23ec00a8009081d07fe27a8a6d0e16040c1a384ed0dee16bc210871b08c219ac47c8315059646ec2be807b01c6020447a80250bb207fc35081a51b56163c55845af8206109427f87b5212213d4536870b068e13b403c8469062a0b2c56585e90dce11c4233861d120a01ec0748dcf21e243cc050801b140e0a24182842f0b5e080230ec2cb062a0d1c48c812f122a094c0e185eb0b5a484c0a9861d014117a608184f514da1c2c1a384ff0f6a424423482cb062a108427688f90dee19ac422846123762b8c2bec57d0bd12b8e03d80e911ea17646998e9a8bd323ec07893c918a217a42d34acb920201ec7dd846f099d2a56188894c9527130c19d92f709fe1ee439393f1048e2a544b38acb15252b6e04080f091eb06741ca8d6d11ea23ba422c4ed209a17d42fc884495af091c4a44ab189fe1ee43938ab115aa180c1178ec095ab16ec2df89f4956313fc3dc872709860cec9f892f715622a562dd85bf152911a6261846894f303bc3c5471b89da23e437b904d14f208b438d8faa959f24842d8833d867a312423f808a83570e54440821f043a07e41c481ab01d509d619d827495971644558c22f0c05073e0e78466954b130c3d8894a94db104c5368103098605ec4ea87b112fd29e6826822f1da529c67d7822b1dad29b62978102944f2fe45fb8a4f09c2226a47ec30b061a2ac2457c07f11f9192619c864888a313442284281850222ba2d1c0430b45112637c8448940f0c7495e482b868220aa153c2a7267d239e18488e691a30cc4468425b8cb2096a02dc34900b510261a484088e3b0cc438e483b89be20ea399c2f50e6525161d5925e928302cc0f84937865e0cc450348e9865e0ccc1988a0a913713146e2488389020cc438748418662138429b48298042274a413c30b0b6f120429b4103820625142db41038826040a2e0c321078e1b6a2dbc1030213104c5d441039282111c0818109104e2104474889b126e138419884fd0f661ed43df908d21221ca48a193d5144e4ecc9bd856f105219f48818ad511062b3c99b8d7b017716dc2e080ba9053040c084882710822504474889b126e289c19884e109fa1efc39493d514da20a456a4a6d89c213f43df8729066233fc4148b19154a29e2535c5bb266d289e47484e109fa1efc3948021163524de4748a0b27de282244dc8e91296138427e87bf0e5200844c34841904e0424420889b126e130c57c493785be0cc427084fd0f7e1ca49ea8ad09137250490a4841904e0424081894113fe282c261833309be13f43df872927aa27e416f894a904f0424574482193c225cc4d6899b1af606741678253063a3db23e5c9730c1e26b2364c3e10c2a03fc413410984920422120ca67144e29a2084c10909862ea2084c103126d03f607e80a28207042442084e10662040c41088e909fa1ecc3df908d0e52059408987d927aa09040108ae50d922b52120c02109ea0f6c5724149898a2fa2081c1491042040c1208afe82070524410810910820cc42408a0309fe0c1c18583090f6629c4567897d211a02cc3ec81f102062b6a0a4c10910820cc427084c309fa1ecc846816502261f2c410884109c2130c27e87b3211a04243ec833102ca044c3df87290292226c337834d06624f541258a6b058249aa44dc24b14d90526410810910820cc427084c309fa1efc39493d50f6642343ec87b70e4a13b40a48d790cde0d34192833109c2130c27e87bf0e524f5448c8ad0829313b435f8ae3159612044bb819d029a02cc0a482b303e20be417986f711363d8c03d940a908325044108a0084831be412082e709752086124810888db07dc0fc83ec82132504084937f08da2b9c4fe84e109fa1ecc846914315ae1e3c2708af109ea1c54a07885f05aa2b340b281130d9111b6084937f12822bdc27e87b3211a11b43c78a33067605945d48113177613d438a885f0d922ca2236c10926fe250457b8b008213042457441498c8219ac333868711022102084c109048e2a6a084cba909ea250459888cb064a2bdc26184fd0f661edc84687451362136c059815d01fe28cc19d816502ce2084089814900ea030c19280b30cde13b46bc890901e216142368420820705341a6866f09da35e435f8253242604240818f630712161c09788aa92330b040ce91210386)) (q (ReplayFast.packedGroup 6 0x92c4f3484d864e136c1a884ed0d7e05340fa80b3215e05bc0eb85c70a5e090421684b903e21b4435083ed2256004c06790f10472074c2538471269203c2120c32303ea02cc47541158826234412093d50229090616f82408a5f07d4159424191a2130c1208a6b0a5d15365128c9314ad045608a8a1e8207025438d8063109a040c2a6836f1196092c41389ec8b87295c4f685c32206115c50a454d909a104c44893e51d39040e42681030a99213642287b52122130c53580950e36018c426868d049627b2426c0b91093092c4fa40b98692053419181f501660acc857878b01720842422c103012a28ca085c10b020a0b1e06780d3004902562708891012a138438d80630f661efc846872922860b1c198824b27aa2a3c27087b3211a450c0fa80b321462c7a405c0d3037a08f2163c4e10f6642348a1810316ce025627080951121059e3468826812b025403187b3211a421408981670cca21220b3c0630e36138404a83310f6642340b380c30f1642140898349029a040c27a82c70d7a0c9c405825322be0c142e087130cde23e411a88aa9017018c38d87b3012a03f42708331211a059c061878b210a044c3df87290986202c337834903761f8e8a48788858f138419887b3211a059c061878b0f6a424426184f50e2a1e3c07e87e2812b1c6c1638103012920ce16481bb010a48f204ac4e1012a22422e0c4db258e16342e0409580c61ecc07e832709b61af40a6842501290a7e27a8713179a237c9638adf0c2a157c34589290b1e16445d381bb264502565de878f11f214442f185ab07da025414f89308d1b0d240a681f50d36062c05cc0b9019e034c44242c78e36040c16384e122061a32413c32303ea02cc85788eb0ba61694960468d9776217c59442c78e36040c03184f50e2a1e3c16387b30f6a424434680631a8e2eec2a58a9a90170cc49ea84e1114a209c54447e38fc616dc44d830b15911f8e60b92c5158d1e2e1a4814d064607d40598e7d0ca223ac17e468d869205345e7868d258a2a8c0fa886505020aca07ec34909aa42343f992a706ba0bac0fd81c7073603f40ae471b8206485231ec2c324910dbe1b788908a9b2bdc44841d786a213b496f85e30a621bcc33385e5064a2204405416f864a0d440fa80d902de12ac01d91810b6602bc84386df00a606a4313852682df0d440fa88db248e421c05781a9116d040e0bd81d70206018c38d84770a9a0d0c31e82f92676138444887b3211a05bc8a189aa8e374cec4ae454da67627820ebc1d712a914be2618a2d0a9a29920ebc10300c6130c38d878b0fc620cc240852f03ad1e2e3c584e1068627843c788910f66423442c4833898626a4418c4130da91f8e4d58d9113b91e2e9e989d48e3713840818063068618f416387b3211a450c38d89a30fe642341ae9207039207f41b288328e3748d44d5458b85961df2163c4e111210456506901f1435040e081806308ee04544af84df0826503c9fe8a95109a252208ac47709c21c6c2c5908d22861e2c1639207022a25ca3c5c11512c91c6e2708477068607d4426863d10be266a31ec4e1254e162e3d9889082df0b1c6ab410380c6162c0b784810c7a1c6c4a4841302051c6e24086bf0686130c1a293f10f6a424496292db12ca258c2dd878f11f2094c15f83150076456231ec63d0dc70b2c10b463d8c3a1ed484892db132105be31e895b02de25ba31ec6bf098607d474e8be709fa1ecc846895b0b76217c8a1803b132e20ac4d4458b89ea1b14385806309862744240858b0f661ed4848863d258a1b8c4a4463da1224b6c31e895f129a4c0c070894e8dc71204261834527e21ecc3da9091258a4b6c4b9896512c60afc903463d83ea0d0c95381d70fb6266a30ec4810b17104c27f454d882624ba2a1d33b272d040e43b854a80c7018c081853d82f62702234c17b1395018e209806288c325bc29e896486df137c52c4063820605ec031810302ee25520c8c95d152a3182031c063020605ec4bf40638986138427e87b3211a018c081833b117605941b784770bda450c0c8813f08c21ec45c84461858e02141178e2e86df040c0c8817b067b12044e842b789da20c213ac4c3056e4b1413a4191820605ec0818a6d00c60644261857c856f4fc45c74275a7e22a3a0c8c19109c2130c27e87b3211a0cec0b28113117619bc287824704ea2a0442f8ab884eb1e3c33788f901860d1c18b836505720adc2c38259121222bc1ca419182f606420ffc48114a9018e031810303fe05dc0bd894a80c7040c03181ff08ee09d40bd898884eb040c0ff833d02f6130c27084fd0f66423413a433d8986138427e87b30fe61b8c320908d239e044c0818a6d03fe143c0bd84e1130e217c4ba42759b1e25da0ffc10300c611dc0ff84c3067a11fc5eb41ff8206018c0ff827502f611dc0bb895e83ff07fc081806308ee05ec26181d704eb130c3d841ff8206018c0ff817708ee05ec13a427994d24a4c50f41ff80c6040c33284c3273a044c28784e114da11dc3d88c0b10be2d3a0ebd3f11359064626187b113a9018e27a810300c605dc261819108e62484567842509da0d1c597878f0fc611841b7925708422bd20c8c103032213b4031834702f61bcc2a184ff0f6a4244536817704f20d9c165846903fe414c22e82472062075c57a8fb101be038c7508e5b0052) (ReplayFast.packedGroup 6 0xc344c3801912b912e667f833306ae0c344ec40bb8132018c05d84b909ee130c23c818d0a8221940b9856f0616258a2b7c4c318e91506261847918ca19340c6899102e6283420987b10d1a27e227bcb470973137c94a83f98f0e0d763bf8890817702642618063017611e443687bf0e524a540c6835d07f205cc50e43f989860b5a1aec4c308f221b43df8729252a2664261847905af0ccc9f540bb88260ccc26f84c326f613f49d9856f0f6a1efc8488729252a22c45aa830d1136324c36680bb0d950a7e00b8af0830b19343d4410383921d9a04cc2d702e6018c16b835d02f64c045e184790986104c27b87b70e8a1ed43d087b30f4a42340c28a3d1bb6046c9f88c3705aa2dc4061940f0f162f3c55184db064e16fc081836301fe057404c83f9093e114c320935482070b5c1ae817b00c64c0451e8bc30986376c16a940f179e0c9c35e818508f24fc45b8841309ee1ecc8468c3701861e2c3db8725029a13d4389829f0b8207f4081436388f249a21aec2d700c60d741b1817309be130c20984b908f2063427b8a211bfa1eca25cca350daa2da21b1c35d05ae018c0b984c306c606345194445838e01ec0f243638826137c2618a35067e4fe444887b11176312432087b315d6030c2ef908d239e044c925435d82f60b5e4ea8063136205dc16b84c3031a255216bc17709be130c4ab841311221ec43d98981211a1fcc8a1835d03762692156d13710cd007e27a801e852f130c41889a484b72eec9628a9a848701f40784227831a138c4a7418d867e376a0c2ca3d15e602545e14115a676060a07ec98513ae256c04ac33b1bb5018e08a836300c60254665842509aa1224291843a812b0634031836302e60454452809501fa0614559830b0859061604a8363114a04540c68185220605ba0c2c09506c622940318173031a045414b80fd830a03f20ebc41509fd061619384db0d7a0d240a68425091218b4113913b04b604142c6931d0bae0c042d2810b0486071c15688090146209207ec17305ae03f45fc8185156503f60b98a4503ae03f44579294885b0b5c5278b8705bf138464e42d786660cc452741d78cca0d240a6831f058610241298f0b0c7a11148af80eb024e1504887918d004a0a1c0fd828081fb05cc5a18a1301fa20da0c6c06306c605cc08a818d0f76332c2f185d2831b018c1b188a5012a075c346818d061202541b1811522062cea0c6c8cb06ae1e04846818d052f2df48d98a4483af07d40598323043e16cc41388cb188a075c18490a31685075e5c28a4d23662fe20b7c30b061229fa08ac36302e622941b182d7012a018c27a8115052e1bb4240816f03ae0c2c18482df14fd075e46583570f02423452284e122862df20c6cb870fb2293a0b7c32709b61af40a681f50166090410f81f10b8e0634276835103ae05bc21686a102a212e41f6912b002604c4238892708dd063605981f10e26228c0c684391fc51bb6461842b061207d405990a3168110ae557830b11850a5e04a88a5022a0b5c03184f5052e1bb4215884491970cb41988a229187292c5c184e1116f0cc464e429789be0ccc45b84c5061a226c14b8c9d170522de5fa8b851206293208ac8a506c6025403181150d1a211208ac8a506c60b5c04a84f50e2a1e3c37684df066622dc47e811511832f9c44d8be8822b025416b88a509ea1c543c781150dd922de4138062915f03f43c041158666137c08a8a031b82292a455d37f27e22d92452c2d7012a2ea2442cba9108b092c5544707a122152a376cbb3149e0cc4513454d8e0e1bb229ec34508c3434c2a54363812a270216bc0950a790a5e52583631445045627e84ff098a245a04ac413052e025403180d5219e05cc4428461118615349c389a3065a362c3c1909105ae04546228ab88a9b035432a811302e6433c1a781f5127608e485181b1134618fc2a68c93133115362618783212229ac5a64461910a0254230824b02e625aa230c095052e018c06a8177219e0d3c27a81f512764aec11c8cef0bc6428c169854d0e2a0c9410c84b908c115362988fdf1222068407781ec88c3074c078854d08410b660d181ec852f104c0318095110a211423080d5219e0a5c452842509120b62452c24b125a2a5c9e88ac8852f0d3c06a90e3022605cc86784c309be4ecc27e85df0f661efc3b88729052e092c4b24297852e06c440a4845869e035442241ab8b0e438c092812b0355221604a887782e61c6e0bb89b088c3025403180d502e605dc867871b10ee104c230487780c602541a780d5219e05dc0b9871b108b43a42ef8413108906ae19290b9035521160b984c32766275238dc4c3082624d216bd2c513a50a5e199829705ae49c22e1c08501e11186261846106161c6c2e189de8e370c2c26184df27d911864b9896f090211822e1ca03065a26b22a6c4d30606121c21d442b8e2a4d142f185d303050dbe21590ea83ff0b2c8ed41158b762ae2081c34922ed025638d84c300c602540818845022a0dbc20984ff03fe332c3dd8a250bc6174c19685c2822b211408180950e36130c03187b5212204542a687bb14d6295a2e9c323016642bc12085d28a9b1efc394854c90cb092c4f2484d833a28722a6c8d127aa440c50a41158f7e1ca43da90910f661fcc4228103012a1c6c03181150a9a213442c82df118e362c18589e490b3))) (q (q (ReplayFast.packedGroup 6 0x4749f88a0f0b4a425c0f8406d89862ed40e884dd08f207d41a884fb0f6a42444ce93f112a2053c06a8655047215bc0369229031507462618bb509ba11e427d87b5212215bc0e882118df222320e8c4c309ba11e427d899d023a1edc39287450f661dc42b58ce705a6051c03a81d1165a192c694868883a304740e8864b136d07463e0833512f1007e07e821102f6007c26184dd08f213ec3d9908d03ea0c5c002806302ee04d414d86fd0efa0a7c209894f023a3cfc07680e704320744486429f986e030c95d85e30bca162214dc1770986137423c81911bb64fc416a940f1355007e031817710fa05ec44887b3211a007a108c17b01fa130c0318005050a11e426e84fb0f6e1c943a287b30ee20c5c1a384f509721bf40bb8135053e104c4a5894f023a0cd47a281471e7e01d499d8135129e0474666895b06be192c83986150536093c24a83d30db206c410881e88973018c14282c302ee0646261847909ba13ec3da909103210b0e261829f88f202542f4428582f627320e6c87d112103f600286bf09ea0a7c12980fd0fb6426c398814d030503f614f8cff01fa0a7c03189b3063a001435f8285039a31b40ce81f704a618ec25c828c839b0014142831d069a018c31d91cd0b9a171c2b3922301d60b04957912124d607348c8428584a60c741a686bf09ea183c0a78c6d033a34c40fb825309720a141618eab0e2a3242307c4c30ad512e608781070a9e033432a42ef9a620b0461583c70cda070c89040fd82f60a7c07e84c308f2137427d87b521220afc12980050efa05dc13c895d0b7634943634279898613746ed809505aa503c4c340fd853e0afc0028063017605ec0bb80fd04f2138417740fd8986018c4c089d7090203f49ce895681fb018c4eb8481000a0d34089926b0c821edc3928253098603f46928686853f0a7c0b3829f00c612e45da84c308f2137427d87b50f66423430780c301aa30dc4a8460fa1221a6c2b744b9853e018c4e68177000a0c5c25c85c18dfa497225cc4c308f2137427d87b521221ecc84681f5062e0d340c88c37018608e43ae81c7072a1f7c12c8328853f001403184b902f62ed4191829f02e6130c30784bb0b81183e50780951599170626184dd08f213ec3da90910b4a025442f8af08b4b4a4c51d429f816605cc26184dd08f213ec3db8745053e07c407f836314650a7e26e847909f61ed484888b3012a2b3414f8aee8973018c25c456f931a4a4c4dc44b98e3612e44e6456b92a202544bc44b992aa130c04a897e85df187452e4279898613ec4318bb501770c5c756409991d24f52002c0bb000a0264261806304f20bbc25c84dd08f213ec3d987bf211a1ca49e2817313ee24f451744b995820c2c3d68b9706ae1e0484687d902e629821fcc4790a6d0bbe67f82ef02e62342177c4c31802137423c8ddb0a6e0c24177427980c6026400280bb04f2130c60084dd08f213ec3d9908d278a05cc1aec24b13ed09e616b8c010986137423c84fb0f6642349e287b521220d74346878b01aa09e21aecc010986137423c84fb0f6642349e287bf0e520bbc9ea817311d10bbe0b98a1e85af02cc160819d21460f840fb856b00f6070495840bb80c6026400280bb049625ca05dc4c30176276c26e847909f61ecc3df908d0ee21ca49e2824912be26244d681f5069e0354196811d0472362c0d892ce8177130c05d82531802137423c84fb0f6642349e282d705de1af44af873113110bbe26184dd08f213ec3d9908d278a0b5c3da909104a6257c4c489e10e620c3436685b305dd0b5e27d87b70e4a1d14129831d0522080c16b86bd12be1f2c1a58c6d033a0b0461586c913bd0b5e27d832f0f6a4244130820313c2208444d89de8177300405d84c309ba11e427d89890f6642349e2895f044f03543e240bb89860cbc4ed84dd08f213ec3df872927aa266a002c099044e001405d82d706ba092c261847918ca19340c6817313cd0d7604c8227098611e443687bf0e5226ec05d8099000a089c16b84c308f23194320818d06ba016c0b989e286bb130c49142d7898611e443687bf0e52319432682d71376259216bc24b04a6130c23c8c650c82063425c82d70d7a0c841ae862f058647544a4896118aa2074636435d898611e4632864712dd0b5e261847910da1efc394938724e1089e002809909be018c11382d707f226ec26f8a9111221ecc0b9908d228627ba16bc4df07f226ec4b642278132018c1ae80bb0132018c1138481049615ba113c2d7044e130c632864100b515be1388abc86bb092c4b64227849629d2002c0bb0132130c031800506ba11e40c68c6510da19343d987f3044e1fd427bc31d02e602cc4fd819d2229089e1ae84c308f23194326886d0f661fcc199929d0bbe12e44bb81f5103e089a25cc4c30add0d7667f84df0986104c44893b30f621ecc2ef8981211a006400fc87112ad001600280bb01320d54307801e85af137c3fa835d0ff5001605d809900c6001419984df098612e423c818d18ca4a7432685df05ae104c3d88a2d00322b9216bc30d281d001605d825301320c742618063097211e40c68c650c82191c27b80b305ae15041618d2d1b6e23c418e8261000a2134636887918a913de261847910da1efc3948333253a177c0c684f70adf11e449144b98972137c1fc454182e6299227bc33306ae) (ReplayFast.packedGroup 6 0x4dfc6918b4289ef05ec20944e38a26010a234c54b153110b652693c51761108e9e2809515cd089e5d793c5149506160bb8a468087001402189cb02e6010c002806317de06145d982271396293c2168d2306162d1467f8ab2844f010c00289cb00c62fbc0c28bb3044e05cc5278d23168a0a7c4e54227976611e426e8bf9061a0b943d987b50f7e42348488729278a24ac6c58249149e2acc5c382271605061600284690087010c002806317c605240028b7c829311e426f83390c9a061424c8790808705240218413084605cc0028ba9053e001459d80051a462912261c173148d108e0318043000a2eac209814904922bec346824b1555104e00289c082c700140318be2808705dc0bd80050552010c2a1816282930524539814902e6018c00281490826127c3da84790846272484884c3135d108e0bb8148882705cc4e14149800a05240028413084611e40c6849f149a1ed4848817b1462130e19993370bea4a72211c00509be018c5f68a47067e108c5d5830d0492092c64e8afb155636cc5bf442382f6104e9cb800500860aa600280631385084619b864b0fa10616271811d030907360bd8baa832312043914163938e44044a94043939606344a9401f862e4a2a002c04302e6018c002801f00860aa40c884c3039a127c3d987b5211a42449e2835f02c621220e6c4c3039a1ed48488a6b06be092c55f4191808605cc02182a9003e0014031841304220642209c7870efe073426e8890832302cc191814d0986064426e847909f61ecc3da908d21224f1412484230652174c29790af0bc64aec2d9841301a6033c99b81a7143a231c516442394d628220c8c0b30646130c43e88910f661ed48469091032213dc2e990af0bc616cc99b842308271afc1a6865f0f16034c20944f794d62c420c8c2250321127e26e86b08847216c52f42a9808605cc00f84c300c6001402182a9093e137423c84fb0f6613dc12584228ad70b0470545618496278a27bc063000a007c02182a9093e130c26e847909f61ecc84693c50f7e1ca43da876d0ee20c9c0a68a550492158417789fb03ea0ca4159824f016613dc0c981f1141a03fc18482668ac3007c021868d0986137423c84fb0f6642349e282491401127e24f824b1569127e43e8327029a02cc44881f10f661efc846872903221a34194877b19f24f5450b87d916410aa6021801f00c60aa40b984c3093e137423c84fb0f661ed48469091278a4b1452b449f8616130c43e8bfd0b6e0b0e1988a5085530aa4021801f00c64f2c0b984c30586137427d87b3084742349e289ec85872afc55e89ef10fa220a154c04302e60aa400f84c308f2137427d87b3211a4f143da909100860d54002806309ea1c5412482c30172174c2f191a127c1104e89584a303ea0c8c059852f019e0574022815100490b0e67f89068553010c00f800500c605cc43e8323029a0d5435f84f50e2a092416181f50ba60ca42f18d0f05524f82161cb1110ea226c58740438086007c14bc24b12d508ce19282c2808708cc0a78063000a007c14b8249064a25fc0fa83290086035406bc3530c561952021c14f064a0ca40fa84f106a6194412c8cef110242bc10d80431046035c38142ef865a20f46c541d186a6053c35f81d08587094c177429780c6007c4e98e951399096e3df87291356231c4cc4233803e0d5490a419184922c120b1c4c314d501b611985eb0b0e1b3a00fc01f000a018c0c8806d02c62ed40b9825b0642130c26e847909f61edc3a287b30f4a12ec31d84d3136e0a5c4ce811d19c6192c07f84530846110a14bd1cd0c760c8435f825318da16a42eb856104f30b0414341638986018c036800502c6064413c912f26de0a5c26e84fb0f6e1d143da87a10f661e94846801f0586104c2b585bf0ade288451c811d19c6192c07f845303e2127c96e456f800a44bc261806326de137427d87b3211a31ac5b3456b93d2159e6358a8a858706440b18279053f094c1608d00852f018c0368bb484f301b490a416380da007c031825b176901b60bb80050322007c14b858b02f601b400240fd8e02360a036c4c308f2137427d87b5212203f4261847909ba13ec3da909104f201b4261847909ba13ec3d9908d068e0afc0b180e0852f064400f80050b16018c0bd887d11221ed4848896d258a27620c8c19102e6001400f819102f60a5c14f835f00c60424161435f864e12ea161ca330986137423c84fb0f6e1d14161811b06be04d41698f1f06c603fc68b435f8986137423c84fb0f66423461b80c30f6e1d143dc8727153616fc1af44b983e20d9e07f836286bf046c23c81bb06c6051c11e80ff00ea177c0f886030b464baa161ca3309860ab604a8ae8853f0a5c00f819102f6096e26184dd08f213ec3da909104b50a6e1ce9288852f018c0c8827582f62ed20c8c71b09ea060c002806303222734261847904ea0c6c2e0419180c6273426e84c30322376c16a940f13a509d62be895481fb2524962895c80db09d44aa401f803e33fc07e801f00da26c20e8c1f501aa0ab432a406d82f605dc3718005068e0c7403682cb06cd01b603684c308f2137427d82c3129e047403181350f6e1d142098365028e3c8478f80750ff23142036c17700c60a5c4ab401f81fa0014031801f00da2ed426184dd08f213ec3db87450f6a4244059817316ce)) (q (ReplayFast.packedGroup 6 0x182c0a89341021643a411c86e90362074c15380f10842249c52d863f1e4a4d745ac424f829a0c94591830906ae136c3c186150eda228c133824f0651104e2098bb6896312fc369923a88272d2425c853f082612ac05981f101fe0c2465993d50f061db45c582050c2a2b7c37c84b104922c5c8d98ae08a7f12e425884ab082602cc0f880ff19664f543c087830f0a1dc43b6874517160464102853f18061a040a244db86120bbc1ab4413976e104c25884b98492260a209c413176e139c93d82491aba0c245694413882612ac19284bb180d104e25c8bb71806273c25580b303e203fc0f98bfb09b6053430184ed0f1e23e433785df17ca109498a85eb0b0a11c4233811308e6121c21c81450ffe1d1c2d9872708262f4a301c249162d17a62ef8d708baf033c98445c396b2240c5ae45c1826a3c9a222c2c9088916de32793b90a4d14be29c86550642323411e87e10a5d150e316842d8926114218dc0e1057e094c18d863b239a329c8ea864f01ea45fc216823c8987135c02d82c10986150c9de45a982f6273a255c4ab139e05ec5db456f8ade1de42e285cb0c4a149c3cf45a58836170a2d1c0df01ce176c26b863b021e46122c8c0d503761e249aa881503fa43022c3c47b08fa2f722a1c32106a218e42a1456f91161de436b86370bca1e7a001c4f10b8a172c26180030eaa149c36892228a7314e42e285cb119a1a8431387488a73135c9de888b119e18e42f285388a8b18dc8a245438c4e0dc429391210dba07241e34537a446149a297c40106a2135c35e86dd047e08f417c82ff037e032c18184270885144e2728bfa86e3135c1b886dd08bd138e1a886f92466138c2a282e90a26149c36e80ea8a271be430f913089c714cc2f28888898717142e5845e8973273c258c17314a512ae1258ab6889b0c9c26d92c912510bc6178844985f2095c17e442b8df210aa0d4c32503ea086c85783510d7e03640d480530bca178c25884ab0c8510b6067802488570d4432d84a325be1bcc2f184488847372413e85a0882710442c8860286ef0d240dd82c907ae4b32113c22707250dbe7bc823c85df4284136418b8c56062a16fc2f106dd0aae22f86f68553146c7ec427d864a17342ad86de82cf059c826425ba00a41241dd8e50844f198c0b14211a14603a465a41cd8da2320444041858bf63fba0b7d3a90d0a1d920b3c71f2011058e2c291b10479051e1f2857f07b9048600480da822b1974409410985561132080c043022a040420984f702120014031812108f21374897817308d2051c0b18c8b016610ac32581670932084422989eb0f560c2c13e4167865a4fc429b830b13d5058e23c8a31053e2eba0a3cb65144634246af830b01fe2504546412196fe2eac0b9832d148e138464e830b191602cc5554101822a042400280630242051c18f817302c6137423c81cd119604043878a4d27e232746af84c111fa03fc1bb4101970a0404511416397da2dfc5d58a470ef60c3416f414782c64e5c090800502ce272424f87bf0e52001464989ae8243048408a90c300850486084800500c604840b78185044e05cc08e8479028e1264262938304222fd2113cb85098a05cc0a3418597da2dfc5f584c509024fc4261416f82f60486002806302422f8c0b39397093e1efc39487b30ee2271c17789ae82cf001408489a0828f127c3d9908d08f213742168227039a0c3446585b6824305dc9cb8063000a04240a38b7f17d612049f88184822b0424021800500c6059c08a817302421be40bb87550c82270c4c789a1135e04744639317214d04860b38043022a05cc2788109000a018c2718be3131e268412889af065a231c3c0825b138d04560b38109008600140318135022a0c9c26d817b02421be40b7847908d23d143538f2682430014084806302de11e42348121163a284c5a0829f842212649f841218242232c69193d51446292c3c0825104b71dc4839412194622d940908bae82df2dfc5238b3d1756046427083090e3904560848063000a13d408a89c312a6263c4d08121138d059e0b38173272e059c08480050552127c3df872902ee26bc12d8c931341059e0b3810900c600140b78479084605ec0e688cb053d11a608e811b1445108e58e8a13116a2d0a14fc47909ba348c18493830a6d07364558a3082df2fb45bf8a47167a0c4408c84e10e3a07320b3c109000a018c9cb89c3028f11e44a993f1134104e62629336821304240b9841282130424209829f09ee0424209814d00861afc00280630272291c5188a4d2706127c3da90910a9609244f5909b13fd04e6084841304e2138427b800500c604e423c8ba906624f1446092fc82732fb45d5888317d504260028a450086104c0b38327021218b409c410980c60014209816709ee2f8c08d847909ba05bc0a3868d021213fa0b7c063000a104c0b384f717c6046c23c84dd08461d3c84687450f6613fc2348109821205bc38e4469816612e2211d3c5271a1f0a0a3c063000a104c0b384f717c61ecc84693c5164e046c3db87250e8a11e41138363028e03fc03a81f1016603b42d1810900020994345858f110d059e209800500c605ec5f1851300c600142098be302f6127c3d987b5211a4244216854b02ce28c44f58249104e27fa0b3c49f0f6a42443d9908d082600149e2842302ce11a2289c4c52706) (q (ReplayFast.packedGroup 6 0x524534410da18601fa054c54b13cd01fe0808479062a02a404a84c500fe0afc23092af0c7635444e9407f8152111c09a8095098a040422384f5237604343d786fd00fe0cec3e187510ff61fd44d6829f13bd04360bd89ab053e2772054c10109ea162c054810d10860802086c0a90b16040422384f5021a080638580e0821b0afc12984d1062a1af48e6863b080216cc2e28ca723aa0a1c0838775021a32248c88013040200ec415410d8382070c01282b107d213cc40740a98b16040423c844709ea04d433a810d01521c2c30184c5124628bc08e864b1ea102a622381352376040427a884300fe02a2086ca2b0292299a054c0a90292253a054c24713ed01fe64580a9021a322c3d791cd0c760d942e283ff0a3e110424a83cf00fd162e30584c5093e1ed4080858b2122183c0808c6312a9183e6a885868c17162c52b4603888e04d4516811d048e27d405b82cb033a428c4778f2108720f822d6ccff030512ae20a8ba488c303fc19d84dd02361a0a142c53f08c20a12002c3ef0009118629f85ad00da05ec23086030c16018c23f84ab0679182e26284e109f61ecc2be834104a60afc6ab89d48c0705ec24989d31086018a249c24712d51186031817b09da118405b91810c06124c262833b25ea044c423857c892711cc21284d10d46109427688d50d42124c267446192d6180c23b833d098a138423084fa8c07018c276850d13a5170e2f08a588b5b14fc25c817b12a9073e3af81ce8b5313144ae45a5898a27622c3c9490a9625721b3c415147d0d16124824713d100462fd85ff00210246262854b082a494a046c4e10e1d01b656884b900da14fc27b8513218628040bd808d08f226040bd84f708fe0242046cb0b098a138427d808d0f660b341a082531aae2622048c83f12f502364a58987116a25da036c4b90a7e2c2427a8a0100da023438580e102f60d12046c4f710861af4240817b239a16cc2e283450682094c15f803b1056024404685a5131225ec6ab84151b690d164bb8903131101b627b8a01090205ec35f85a9098a4fc42c380b723022b741a2806d13010d161a287b70e8a1ed484884c51bb60b54365861506ce329a2d4c58b1615161e29e89608b071034187429f8236120414f454da5fa126a036c06d11f101fe2cc807f07bd14fe25c81011aa24852289c4d70a9912d625a92ec89b706949cc406d80da16b441544b9927e21da255c83f1379124e2f5858508cd034606891d68897418c2fe90688857131424f4423893e27320ebc47f03ad104e09191ba87f307dc8a543d38c6a10a4083869f24490d2e262899886570c2c4b5430fa12220e2153c24b15010a3607f8cc284531374196830d098a0fe207dc14b02321c5c0b0822b04521dca01fc1bb06920b2432f866926aa4b9c972931b0a4e033c06980fb0b3600fc012424f89da1224665865d0bca234c007420784a20c3c3c182070eda4b2a119c3010475081e35c87810f061ddc84882068427124c108d14707ce10148c78450839b07340e9c1d311ca096a0e9c3b3077e0f0471c40c780ce447406341cda79a393a0e2c06f02650486005812082a3020c03e802480bf16a4255805f0ba20c9489d84ab00be054438986e083433f8477a81411c5d0546255805f0ba24734255832500be02dc23285d102a21b8437c821d0ac60cac0fb81f906a649fc0d082d30a9e117c32b41a18956017c2e8927f09e20d4c19581f908ca0c0c6e481f7064a02dc85781a101ce03bc32a81eb0a9e339a0d0c4ab05c2017a0acc587089630320a8c4ab00be1b8423287cf0956017c37086f90956017c05b85d11ada12ac02f85d1016e119419582f303f207dc0a882d30606060c0f8839b00f6071486681eb095e37220a8c4ab00be02dc2e8821d03420cac0fb81f905e60be493f832508ca42bc22f830303860af408980c711b205441248bb682a32b4c5028aed0612144c38e405f89560c9435e815903a6053c02f81f5103e03541a78cad06e608e406c81bd0729017e0e9817700bd03368d48ba080bf12ac0ac83250d7a067402f862f059e31e466f93bb02a20a9a02fc1590f5e12ac0ac81d30466053c192871325e6339c27891cd00be084c656824f0421017e8e6863b09a613c40ce832521460be4146810f020e03341c4805f10d203c46e4842307a60732127cdc9110108ce0a7834b04661c4a0e9c1590f5e12ac0e981590596104c12a824e88270b2c44e819d18564a04313863903f203ac0748f4b25610b7e17981f90a610a9e3d7824fa39a18ec44e8c2b072a095c03d8881038a4ac20e9c18302b233fc25541ab801204420acc5a9176e074c4ca81d30956104c127842b02b2269c0fa8183103e03541a78239036206ac31f811d17f5093e0e9841302b20b4c1278713134e060c25581f5103e03541a790b90fa608e47f981ab0c31093e20981d302b2269c5a4841306a212ac0fa818301aa195411c8113036218fa0acc4ab02b21a6a0e9c41303a612ac05981730d1a0c94857824f169212ac05981f50566064c0f880ff06120944133876d23c5093e2158cb703ea2c8c5148b99061200ac1ab8d23037e1e045c98881254e160c16f41d38956104c0fa82b3032605cc3468cb7016607c407f82d3049e074c451861509b6170c50c41d3895602cc0f881f505661a340b9814d064a1af44b483510652) (ReplayFast.packedGroup 6 0x14e0ea80c8808f1afc1a880d9063a02dc02391810651011e18e81f5016e018c1e7821f11d6014c012401989ea098403f8019008e04042d6831d03ea0d0c10b80b7230209ba048c3330e1d011e0808d51003213d40c1826100fe011c048834301f9024608381090122035c4b98971098a06344b640d78122041c06b89e1098a152c3f7877f093e300206bc0910212041c130807f246a0cfc130807f0686035c262854b0626376c3f382931349035e06b85a5029226aa06bc33f1bb62762048c109012225cc130807f246a011c083863522a225c42628965097a259a048c109008e3c2c130807f01221024332812901d61b0c06b409189c2011c083863522a2024417189bc812302449d889ab08fe10542a64091812211fc4df4109820e006408489490b52043c4ae41298cca094c16683152746122435b410f8a961fbc3bf849f12ad042600c81091292137c0238107003218d48a8836727fa2572084c01912bd041e0808d51008e144c00c9214808f011c080409f8852235a023c0470032098403f84f51aa207fc0c1409d8e72027202dc41b0485011e6a884f50032098403f8183008e027c129836506860c540dd805b0ad624c426d8109014f034c3eb409f89ea098403f80191aa2060c02383430e1606ec02d831b0ad5018e0fd80cf07d2029c04b405381a61122023cd510032098403f84f503060c541a1836500a604d48dd8063008e0f84097809f037a08dc09b40478bae202c0568025021e020402340cb89ba21f2031d1bb070a1c2c8e6863b02da16cc8ea8289050e00ec14081fb004a034c0db807280a713d400c8d5103060d94130807f06860c542688385084a05bc09580cb00a614b409784db013e018c17d81bd0bb60fa428840538256014c2d040cb82560d0c18a81290196038c03d80e90e6608042ed80250be2018a029c12b0a720d0c20d9151090e46643148211021a041c293830100a5024627093f1135602444cf416f870a1c2c8e6863b0b66171401d816d23aa0a24182810703f60094069807b037a499a0b6d1cd0b6600ec20082f90892033c06985a2813f06940f381e50ab6038c04f40cb862a0d440948c5f03d606f439980cb04ae18cc29385d6819704ac1a880cb060a199c11a84ce8257179433584ce81af094c1a183150d9e143c0e481c7024e032c05680a080e701ec0de80728033006408040c5a75205bc34284751875006600c82cf04c201fc00c82bf01aa18d41a784f5018a06fc095865501ae32640b6876919a2149c26d8d69252e44620b6c34f0c6a035406284d102da00942148107088505b694b8cc109b6149c373920882570d3c31a80d5018a06fc09582bf02ee1c440b682f904aa0ffc11c8171037a12bc01280ad012d05b61a7863501aa03140df82bf02da041c145828905d608e411f81d5050905b606a816d252e04da0b6c34f029e457c1448287050207ec012807b02d906fe06a82530826464c09bc137004904ae1a7863501aa03140a786bd06421ebc8e684bb08020744224830503f6009403d8cc1025643ea062c4d1021e04bc06281bf0886109c17e42bf891204340924285a41e1aca0e8c25507a506fe0879133238105b666085e7025706fc2cb81ea824b03541a790e3025604941e48137815a0802094c08105b1032611e82390af60c02062c2f905d6475204fc1db03c20a12031c2f909b60c0202bcd1d0b710066130807f01aa098403f83c700c6111c1a780570caa05c41b9809f0cea1ebc064810109460d3c00c80c48193111c27a8402813f0b04688405784c201fc1e38063088e04a43d780570d7e1da43aa81d10bc6179433b86290202111c33b860d195617540b684f5029e0fbc268809f101e12d407a84b3026e012421d8495073a0afc2ff8e6f0e5e408202bc10100c6111c130807f09ea0f1c09486750f5e057c00c809f089611e41b982251dba41c481d80570aea032439f879b0d2e0e1a225c4d1025219d49ca834f092a02141b983df0346164c28041a38b321674075412983761e2409482c1024607ec0d18024836f3de40db823c88074e4c24a8f452076113c838409f89ea106c24a809e878f0f1c08043e18a4e109c20140d785f2094c06b43c784c201fc06a826100fe13d40bb87150e26130c26b832100c6111c1a7814f0caa0ffc8af83c7277a172c2db852e878f18e431383c70a4e459a0d1c1a323a60f82201cf7d0c26149a1ffc2f90c5507fe18a81fe86e703541a78f79102a06de11c90b9216e1614180409f81aa0d3c0af82250836089c9c9809f0a5614cc2c985a10895006606a834f029e07d418e8019016e32b41b9406382e6018c4e640c5883612bc487840301d2164c0db83de80c7098403f80d5069e018c871812b024a02b410083c900c602b40628ada879f07d418e934a818b03bc0878046813f0fbc20d93931dba40ec02b80ed01de3a9c73280890052031439e8737013e19e4104906922d23e2215fd00f0e5e396a142ccdf047109c60a883dc840307ec8a5410d884a472203fc2850a7e01b425c810d067602543e187510ff61314080807f0a26430c0bd87f513c1043629f84b900da0a1403f810d040204042898479088e20b413887750b521904638895e84030c54756410d820214fc25c806d050a01fc289810d0402131424f87b5212211e4491854b13ee318c4af4201945a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc3da9091015200fc2b040bd86a2136419184a103ea042c11c80bd2575035e080801f00060d7c0b9800f05f903460ab8304817f131426e8309020211e424f8cc3017e1c3c3da80ff05ba1db4848826725aa1b3200fc0030202007c007c65d09da053435f8425222e122423383e707d2234c007839b0b0a4e44693401f82e6007a04ac41b0425007e00f801701a22ed400b84c5093e1ecc3da908d212202542a58003002e27a401f80d6812b131424f87b52122152c4f4809514dd034600f8017176a005c08080b506220c8c262849f0f6a424436685b3215e0ab4519401f80060d7c1454003803e000c4e8401f803e000c0808173064e02d469380d1020a048c12589f28247000c0b980d10612048c74e88b70e3a044c092847317fa0adc5c6412581a20c2499787870efe000c00f817302023a741989375064e349c07f8d6309fe01d414f41239a122952082c30901fe1744232884f0c2a24dc10e93d503260bba068c2f10007007c0828151000604040b980d1081a048c0df84870211048e080824b05c22ad2068c481061205cc0808353029e1b1450184ff065a092c13480d50caa0344096812512ca174493f40d1831625b2001c01f020a054418481730202000c20682e1052d000e0b984b901aa19540898447090204041a9814f09ea280c920832d04961edc0c5874512ca0514068812301fe02b400141bf89e2053c35f8425222e15141f386a1191a48142538585060505460a8810482df005c4d84151802e24e2082c4f5002e04140c14107816a10341b38c1107d205445284105803e0c9c0808d2704d609540df8309020a03fc200869d016a05bc031810b004a041c02d8366820f0c9c2408101140613fc19688590f6e238c083416f802e05ba12ac30901fe1204080846505c218542068a0304aa13fa0dfc1bf04d50a7e080840d016a2262135c26b002e28ca135c01f02020c9c00b8af71a4e03fc20080b509023fc41358105064e100434e814d002e1afc5da84ed084a445c1f383e90d42009446984390ffe2b7c5b388f90cc2488c27c847084d712047f88101002e0d8c08d93650e821d0c3a282d505ba0cec3d2876d0f6e09ac24f92410c2a12640b88453182219042578b6715d214dc89542558f6a0b743b69338837f0c24080801f016a0c9c69380ff09020cc412a8a031ac6030c206852482db30441f48150820f0dc40e390b30f4e05b200fc2e302e606fc083831105c6005c27a829f05b2007c198832d07b628aa00fc101016a0c44262835708ae1e1c2d9877f1d3a007c27e42d9898a040400b84f514720f6c5b6849b02324fc43a687e908e6160a14fc1bf020e0c4417880cb053e1314080849f05ca13f452e8473081a4cbc1878782853f1efc394802114a906fe16c810785c6041c2a08017020e2f2c18484f509c2348c45b829f1825041e1718173062a0a2c18482e30202005c27a81bf07b6041c501840d00c60c82083c331020d06fe0df83091406103408084ed029a1afc88b83e906430a040a8d199090e13bc0a888a1073506fe19881be862b0b8c0b9831486371284085878a862b0a2c17eca571a462ffa171c2e313a10bee0a784ed0d7e445c25390e701fe18541b642f1802e2ee2171c9d305b3120430b92db0fda1fbc392877f0d16180427f429f87b62e6a145c0171775040e90a8017802e04040bb817b053e02dc02388dd020630a4145834b129a265c6c8898a851705ec0bb82cd02020a7c46e828a82070d1c17185e502050a7e16c81010a1a13b40bd89cd002e040427186fd02f605dc2b7895513a20a7c4d142d9803205ec16c847705f60d2c17882fd093e1ed4383896285fb00645a342f185e20bee16c847702f60a2c26283110846131416c8477020205ec00b81770f661ed484690910a961b2c2c38615093613444b284a920f221cc0e39191095a110a16cc01905b205dc50a8a81169a14f400c8b4a85e300645a642e383ea0c5c8659181096d005e00b817b09ee1bf4370849312fd005e03f817b132205ec00b82d908ee273216cc177051605ec166c9d110ae255200fc40d0809005e0bb828b098a127c0bd828b098a005c38084790f6a42442a582cd129625849f8801f12ed0b363da9091012a30a42c34017851605ec00b428b82f6274a00bc4c5002e0a2a108c41b04210afe2c082b8857b0184099426986121ed43df876d0e524f5416e832f128e261c05b8268825f0cbc387400380061014097841b092909a62e8821d04d2119207cc0b70ba20c9485740b181f202c40884293883620d2145c95b012a2612144c9b718ea277a142c285147644045e542859a46331c532418b83ea1a6c0c54281882a2f52137d3450bc614c212ac4e106624dd2008c30d098a1384008884b188506a635f8351042e03640d482c70b661734178803b2131014e2ae805284870d24971423786124b2a039c0d300e5074e23981d2846b14b41bb4217815e0f3a100c06d15a501fe130807e815702ac1fc41ff864613540ae40bd846e02f20f3c2eb254d07462e18a00837f0cbc5044011898a00420dbc327258e17142c441a5876e392a095c12b13a905c620a8b9c82df0d142b0416d869a0af209bc1370a46323209bc523183904be6a990e68257331c4e8412984163f6a087c2510c91042620a89bc820f0cb451640fd90f62afa06bc5671539) (ReplayFast.packedGroup 6 0x640078023000a11e4240847f0092022c05a806309b205cc250810b0736016c5088011166d022e05a808b01962cca045cb350a862d4a036ca83019629f2024cb5701962ce2002c0050046003c00c82a6800b01240028003008602d400b8063001e136400c817309420c6c081810b073616cc0de808b047a13142ef8a1d1b4a2c92024c005001e00640018b63098a01240b9808c8093001401180030086136400b8173063623440364005801e00640b98a15012a005c00c800f0046027418591b3163e137c001804300c602d40f8839b021603fc193840102f6001427a8049038e1c4c89d85c507ae1f344498690813b000c02180f91501025600b8003008603e4011800f0032092c544408d82f600640078a7b0046000c4208a1e8117008c007801910da1ed48488139143a4fc4592406d8046003c00c8003143e02345b14023803205ec594800f8046003c001804300da05cc04584df252a1e1c3bf8095088e032c08384fd09fe131423f8a42812b003c04592950f0e1dfc0368173004629442158a56811705cc011808a80db008c00783550006010c0368173012a111c0658107013a4a543c3877f09fe11fc51f409d80060d7204ac0030086005c03180b503e20e6c08580ff02e6003c011808b00064f1c94a87810fe64afc32087850e8a0c246ae85df002e294423c9227028a289408988508047003c184932f0f02000c0218017012a02740658023091220ec8d8802a8047000c021809d0196003c184932f0f021fcc2708095257e19046ae85df002e0cc49ba80c30e3a044c45b924b171a2dcc240841500450276007830909c222dc6918b890006010c0078309265e1e043f984e1012a4afc3208d5d0bbe0cc400b9375018646ac38e8113069221441cd81e71a4d0256007830909c20cc49ba80c30e3a044c45b8d230006010c00b8095017e2e4424480cb0692199490691b10fc502560018043016a005c270800f06120cc49ba80c323564cbc3c3877f0e3a045c45b8d2306aa001411284f50e2602fc06585b10e1e13fc14081b703e22b7c96385650736185421c81cb0139003e0bd800e803f46649419150801f02a4188801f001e1b1426f80030086035c082847f016a042404a8b9c8213000c02180b5002e018c26c84a10206042c1cd85b300b605c46214105803e02a4007831101ae131426f80030086005c27d80dd0f6a16cc84886cb0c2a02d4216817102064ff454d40d78006010c00b80b501ae03742d985bd1542040e19190ae815305cc08180a91776000c02180b5003e07c407f8105019628cc084847f1739042600f84df1fe22d9a082c4df0006010c51a8b690f923fc45e0847f0c5a10b45cf41038152000c021801702062eec05a8063064e1a7420081f10c5a44ec1cd85c507ae488c0758bb5091219841c8920c820700140018043002e13d438980d71776012605a8063052208940db8adf258e07c42b281c90c2a10e4085839b0092027206bc0030086120423f936f01962e8a04ed0191d4e201c76e8089006602740dc40a9803e000c0218017244e02a45b780f902e6288488080d716d902a60b9801f0006010c26c8019002e02a403180b50636035c51d844d03e211141cd40d78006010c05a880301ae025425540d7816a18b421681708153007c9138479003200140018043002e089427a8713050a2b7c96386e1036e0c9c22686150aca072403180b51a4e0e6c21c80491d4e3e2440390190066155c85640998c2a10ea03fc729252a26c2036c00309ea214a00bc4b9002e01fc4a58017000601fc50584df00da05ec4fe83091aba000c0e8407f80fe005c4aa407f82f601fc00b80990492283a04cc09909be005c00180a902f628ca054c30903a2357204cc0170117000c52c4017802e02a44bf40178152005c03684e10202000c0bd80d70206032c082830901321e1c6ae877f0006075c045410582f62ba2081c17b00da000c5758309041e357206bc06d1a462ba2054c0a9098a005c0c6807f0202035c4c88b470196040a06bc0a9002e13140c681010622035c3fa89cd059a1ec43fb84890b05035e262818d020205ec06b80cb002205c43d840d784922ed200bc003002e2752054c10501ae02a44e9807f000617b43fa89cd132217843fd87fd0efe1ca404c89b12676274424093e50212121c83783651fc1041606b800313a9035e00b824901ad040e59987f508fe10549ec40d782f604040548275019617840b88b9d25ae11fc9ec40a9823605fa00bc17b00fe000c0548017169e040400180990f0e1dfc05f80cb03ae2f5a065c0b5083605b205fc003180102a6001801f1a462d3a00fc17b002f000c5de400f898a137c0c840038032000c4c88003001e040405e82a7002e000c594400f801e000c124806c801f000c00b807f1651000e06b801f0152003c05f89cd0202000c244842505f502fe00f80cb000604dc05480d7098a092c06a8101001e127c11487b5212204e42d9896b017e268a06bc0cb00060404271800f13a5032e25c801e817f02ac32a80b70a9e4704022821c8153003c0b7401f8206003e0b9801f01ae1b1408080b50006003c06580a9017e02f404a8bd108fe0b0c38740bf8196131408080b5061221d49ea870f0f0611cc23f90910d9618542288bd08153000c08080d7001e032c00f84c51a4602fc23c8229093e)) (q (ReplayFast.packedGroup 6 0x25410981412026412c1cf9034811f0c0402f83250d7a024c07885190a06435c36d85b3011e00ec21740938126034c067805f05c20c141808485091e089c0e8827d0b4214cc1f685030fbe0c0402f83250d7a10bc193409380be121424786630602017c192832f0fbe05e435e80db012614642818328865f0c040e8827d00be123c18285a10a660b8419286bd00260fb406f85190a064604194c42f0db50c9e28c86da84b7006c00a80da83db068c0f641a184b617d40d04121815e04820cfc19f0243445409043218302017a18dc32503be068c2e38d8686273bf4774813f1be10c16955805e802f005c1f2809485e33cdc2fd8f4285cb104404a42a985ca0c1415442e58c0217e47ee42c387ea34ca153c2a10da203ca146c2e3030508e67bc919f047106960d2828d1c7a0eac80541a5a05a06947fe428d873e0e9472b4257884a4bb210bc3ab076e3ffa103c3e30f320252102c2b71d060fc474241d187be0a9c04a41658e9605920e6c2f1050e0e9c1d58e2a8353109422d41598666351c89c409582b202520d3c4a527e905d61618f391e560e8c798415982fa26f2081c17905c5004636282610cfa05d40d382e502b204041ed81a701ae07440db81030c2e19f418886c504c2362c15180110f0612743b68207040a0a340e64175820605d40b981a882eb05d40bd81a983960274273831101ae07c46ae41a782f6040a06cc19d04ad01ae03591e8808f0c7435f821706a2011c0fa81a901b20b1c11c8097037a1f7c0d34123861a0c4c092410f821e0c240914237846e4284463414b866e052c3bb81ef111d0c561a885270465058e0b18eea861f07b495b81e485870b0c1da83a91e51047608d811d1449046608c846916fd0c2e18891550d9a185c26381b8860b17ec7f24301899a017a17ec12b1ab2026217dc57319b90bc67e88f1d027e389a177c5cb10350b960b9810285c705cc08342d9829e05f44db42d592a64f144e142879e3e38a409f8fd684af0c7412b8623050d0b3622f82b485570d3415542a7854e22a4384837485873ce4799839f1e590ade7e48fdb07e63a1a08cc4690232291a156c1f313b10a9e45482a7076e0e7c72342a79c720eac7fc422385fe125a04bc1f7014a025c1f588fe822b132427581150cba20bc46986ef04450a7e27582f303ea07e437a928c82d71c140b5410980be0422145c15704920722140c281039a09240924289801e0a1612480dc8503091c12580d68087010c125800e84eb076c064426b88fa2002134c05f0259099e2948f8084b73c8c779813b1c5909566fc8f2102823b9a121cad513d616f4526422980be1c520d3c31d060a176c0d380af041d084e71d8e53073e3922107c2e91b8d056610080d71a46072a001c00302b1033600180cc83e3000c942405f8006017a0f3c00319b5075e0018aac83a7000c65b41d1800632ca0e6c00314ed072e0018a048393000c58a41c78006105a0dfc00317e506e60018bf0836f000c57041b18006269a0c8c003170106360018b6a8317000c55d417f80062efa0bbc003181d05c6001895882df000c524416d800628da0abc003178d05460018bac829f000c5e2414980062a120a2c003167d04e60018b50826f000c595412f80062d6a096c003158504ae00189f0824b000c54f4123800626d208bc0031389043e00189948213000c60241078006273a082c0031715040e00189828203000c58640dd80062c1a06bc00315d903560018b128197000c5a440bf8006298a054c003179102760018b168133000c562409580062f4a048c1f5263242ba046c43d07ba10a40e2408b8ab2486203fc6c10d8603aa036c351251901263f5820b041a39ea021c003156d008e0018a52803315ec1214017839a074c00b825b076e404200bc3c327590046001820116262bf45708b15098e0daa007c003176d001660380038032000c00289908007008c001847f08f200440248473000a003c4de8311098a04040028017083620e43f387f10e524a5403f9151008626c43188621068605dc18092a712a9012600289d280870e342ca40238006008c23c8101000a18b423f807f22a226f2011c0030023001419e4003801e137c01180110202001400b8043000605dc04540038022008c007804309be001400b88e700920ce40a4806d011a0d3c06a90e30226000c4648d5d0bd218fa001c011001e008c021804909be0ce40468017069e052403680d521c6044c087800511ce040400184fb18ea0a243da89b921221344212848901321b2a046c00512ba1c3c4a8406d800a276438789b28093137c00289ab01222672021c06d09be1aec0808005002e012424e8095067209440a4807f00860d3c06a90e3022619240468309252a357431f87810bbe06c48d38776811b26dc212862d0912451203fc0051399012626f800509f601fc3df40238022001401180490119008e007801100464cec00280951206274204ac00513450236002857c811725742d4831101ba13ec2d987b52122161c05b90ca809313144e9401180220124036c17700850126008800f246a005a021c00512a900460218017000a00441b489cc8087005c00180430b220042021c005000604ac00289b08047001490d4011800a4852007c00313aa001600180430032003c002847908fe008c008824b00d9004600b80030086) (q (ReplayFast.packedGroup 6 0x35f42d740f78a7603dc698414b840e146c113814b035606b483142359cb60614818414b9c9a40c481e8517029640ea0dcc2e7240100760a8801d037108be720816b1c99089e7328e67034a39320f7ced503a63b1a0e3ce8b1d32074c74b41bfa01a40bc0c28e588327392c0a68e568023004406a4191801623ca0b9c3650e2905be02c829523f505163d181c6822f0cc44a9401d955206fc00e8191028a33fc08b4145865a0c3435c81450c2e09441ab82a3046e1e0408b849d03261ddc0f782b2803b06fc554811705ae05cc0b7822f028a185c059830d0cfa4f5400e878309821db484884a1061603fc113422f8662040c0b74227a5aa09b20dfcaa9001606fa111c1e7044608bc1158f1884473abc1168eb0843b024c7154219824616f4092818b1a1204aa10bc04d0315071e1ce81c684270e741c34095877602520fdc3bd0129074e1dc809483a3120c04a41cd876e02520e2c3b5012901de03b809483870f0404a41b188f602520d6c3b1012906ae1d78094834b0eb404a41a1875602520cfc3a9012906561d38094830b0e9404a4175874602520b5c3a1012905361cf809482970f1404a414187860252099c3bf012904668828238822b0d34166410f809a0f6a07dc00b0ba503e626981cc81a7015417d40d18a7608d2067c3012779032e19a80fa818b01fc32240af861a0d5c4be8783098e3482047c01503550136026808e81270ecc04a408f812600fc23b808f015e043c084809306a20b8c00780cb03a60d5c0b881b104a21e0435c814a815f024c17180af1996178c276865d091246bc46990fd049d02be04980af0912053466585e306a213b432e86bf0a4646bc212824f09aa1c0c0fd80d1087d02be0498ccb0bc6033c127409381ba092423b800e811f440c23b828d0cba1bfc24682cf0d690136246811480170134077800a810302040a0400b80be013420f809502fa002c049808f0a361ebc3b1910b1bee0054004811101b5024e02f804d0a2e017c274800b009a107c192816b084a48dc0698901012a119c85e80c48017017c0268301064a101c02f804d0a0e024c31d808f00be013420e817d06021af421e80af0b66171c01d84bf07da002c00dc01b022102be180805f009a0c9405740d380be013420e8301064a1af42e6856321ae086c28282228127013402f8301064a024c057c51b21ad024e190804d00be1b4407680af01260e2c14f90a305a502be368888c8127017c026808f0da2039c0bc860911020c8420f80950f5e1094214843305a61a6c0e185ed0126120c23d818f161d024e1ad81c50ec5023e02f8517009902361ca891e809b013402f8301064a1af4074808f0a32140c37086db011a46040f080ae811b023c02683250602017c28c86db0dc2435c2e685c70a0603a48c081790d7a023417b8485091e1894217917d012a0dfc23683ed0432004c00d81dd02660ae4049408d864a0c0402f808f0a321b6c3708503009a03a48c086bd011a02be10c846d085d024e139817508220462046c04d03ba017c04785190119023e02f8c31009a023c04985d101f24fcc2f681dd03c20aa2049c04d01a600f4057863b01d2023c02f85090126038c253890b028301ec01240d390aa02be02680e9011e017c284809302fa0c948f0808108821b4410f807b0711024e8c08301064a1af400d84290961023e02f804d060214742748085012a45f434b408d830a3f7a037cb090bc23022026c05f06020c940478c3102f2005c0578441122610f41ac81a70da2013406f819f01a5013602f8301011e02bc21e8441034e1b441ac8913009a05e4078839502820234037809504c617fc04941418602023c05783591226073400b80db03b20c6c9ef81ac81b7095439d813d027e37aa069c0df242e0b1c10e85ed03be0682057c301011e073402f8305002e09f4026817902fa0c9410186c50282036c05781df03b20c6c04a93df217a3d940698429086606b40d281210aaa044413081950eb21f54290861b0906181410b8e6281a70c04047843b0c76005c02f80af03be05e40be832501a603c40cf911504b60442069c2e10602023c21d801704fa017c18280af039a0c6c2d0853301b64f7c04a83cb064a1af405283ed097e034c28490d681a7023c00b830104fa0c1405781cd063616842bd90bd03b2077c0a0804d04061b4406941cd8c4a3202057c05f011e050406d8301002e09f4182817d064a07440e6853b0a66168445f92ff015e0a620e6c017042610ec3128303034615fc0e680948427109c73681a3061d074618091cd0c76067461585c708760c3c30881ec81b705040268301011e005c13e805f09d203cc1508425054e49f440686250b4e068c18d838f0fbe4c542ff85fb1fd10136180808f002e09f402f80db0282013407982a1101a18942d3831b050d013606d8141011e005c101828703be000402681671c6a07441ce93df0e3d0746613800082cf04fc47b8f2a809b005c72790031e6e01347bb839d074a4f7c812414182820b84180805f064a1af427482a1084a0a9c31d82230576087a0a0c05f02f205f4192800d026a177431d8253033a09e206dc301011e005c13e805f02f20c142208913087a069c36880db011a025493b915302ce098c2fa809281b723b4189813d028237fa069c5fb1ce6408c8418f8f1e9e22e47df409387ba) (ReplayFast.packedGroup 6 0x33ac3738225245640e2013c1e30aba009c70485591c92307c3ad8793007201762a38196804f07640f1855d0ab216742a3816b004e01747028e1f006f00e40d940278f1a00dc03b855d0ab216742cd854701fa009c01c8380804f1e340f18e0f1c1a17d47088f7f0a2e125470a805f08621c541c08471059605ec013405d8aba078c02e85ef183646d41128ceb1c2200e40f185590a8e33ac0d98e68806f07640f1855d0ab2156c2ce8167006e01e412a8e4b1c4639ac2a891790ea617bc60d91b5044a33ac73841679bde37a46f38df300ba00e42a887530bde306c8da822519d637d203cc07903c615742ac8e090326392203cc03703b2078c2ae854701fa0e043c687950bde1c8401a8e0500ba306c8da822519d6384203bc1d903c600742ae85590b3a000412d8079031215443a985ef00ed01e60b38079003a078c329819b123638d20cdc167070601e4239801d0ab21674294819b0436094c09d8f00843700742ae81e304b600040dfc5470365066e0b380790aba00740f180010ab2156c7298e571be2064e105826501fa066a0b3c55d003a078c12d800103b215642ce859b0a5a151c0b381931ca606ce2a8875b0f26065e07e83808327059c0bc80951f56412c2a887530bde1b9482692571da6204461282910aee41448c4824e82cf05e480190071c6a3e542a8820b0ea617bc372900924ae3b1c6128577201a1f740b3417982f2400c71a81ab1fe905e60bc8095030a40920bcce4302d6393a03cc0790aba007400081e304b616742ac81890aa21d4c2f7817883130b0c803417983b2078c00e859d00ef05e42cd859d003a078c0ec8077032e1b940c48ceb044a06d40d985770522064c0df41979f2a06147d041938a5a1b940c48ceb2312089460d903083130a6480441799c6a390c70d81790303306c1128cea80f310dc329855d003a078c12d800103b215642ce859b00f20fbc9ef87bd101a151c0c0820b048506060cb875b0f260e0471a8f951e56085480640798b3a01e40c0855d003a00042ac82ed05fe00ec6a5821b041603f455441818b3a14ac294818080db4f7c22c84550f7a496c0ec806d047a10847bf805f06a21bcc38a82cb02f6023c976406d8a2a08f41ea87bd00d9061e72b8095209d06069ef910928224a1a0bcc1791c86386c9218e5482f3061414c86e51f4103f60c4818703020b2c2ad8559019e167400e859b032616ec5dd817901fa156c2ac80cf17761574488916b016603fc4ee895d05420ab20c4c181031215642ad80cf046e0fbc13940fd854205f407e4189830e0fbc2ce807903c6146c2ac81890a5614a413c8e6f27be442404a801320d20fb428541878b3616740c082cb00f2156c2ac80cf07de00742ae871508420fbc82e8d9b0b76075c14587c7191d06062cd8559003a061c0c0805f07de090c11f81d68487017c0b9905c847f2444059810683030a8c0c0418787de06042ad82a10b3a10820c0c1d903c600742ac855b0b3a166c294818100be480c0c381930a2a0e4c136419383c6394c04a823e830f14a4296855b0ab2017c131867105b6002c1f783f70b7e16d40c38193037e3a7c9e48f668327156c2ac805f04c6480c2948515072642dc2fa906d02d6411a0c3c55b0ab2017c13192030aba14a42fa8243030e000428a8393216e3e1c0b58f70830f15dc02f85290a8e061c13d87530bde016438c8605032614541c990b720d6205c82241939e7a0e640c942438a520e4c85b82a88303060400e85590b3a0adc12181e327be09b428b82c3a0520614729424383020adc2ce817d27be166c0c082d307ee16fc148859d03b2078c00e855d048608dc2df896a8487000413d87530bde090c06f82c3030a3adc70d42c39d9e20447d042439bba061474940fd87de0cac1218d0901f909b61368e4902d6397a15bc1e30b3a166c38a83ef092a1084127418187de00742ce859b02060b1409a8181092a000c0f384211e6d0aa671081851f4d0a8e2ad82a084c71bec90142559ee6061470940af8ab6167429480ae847f095482e4117a3623872057c2a1072500762068559003a154c08385590aba00749f9840d0aa6060414b89b0803b1674172859b053e02bc0a8824b003902be14f859d015e0b9444240af8bfe0a7c11f859d05ca10342ae85590f8e05f448882a30206037c074811704c6092405781d922c90a8e0be89ae853f0604123c17b020d08fe11f8181021108fe084859d05ca15742ac855b047e091c901829e848f08fc2ce82e50aba1564123829f97d24fcc1258ab8848f15642ad859d0a52002c16d88190df60b9c17590b7048e442494b8946848f250c11d81db0bfe0a7a11fc59d05ca10342ac855b17762ea400592031032101454d86fb05ce0bac85b80df047e091c574429f853e05340d08e3a853f3fec0e68e4884e709cc5f485bf15710a660c281cd20550a5616985c084fb09f40a681a11c8109f672681cd2001064e0c9902d1cae061480540fd8b7e03f2131c2631fb509e67379043030a4082139c5bd0b762aa2136c095030a40d2131ce2d039a3f2212dc0010f2e00e471a419383263ff40d08e3c832707340c94205856e0b0c10242558a32412a129d04b20524f3c79d424f849e406482981cd1cc9093e127900f03863902127c093012a396a070c0e1030508e60958d05031508de0768910844f)))) (q (q (ReplayFast.packedGroup 6 0xb8c02f810f0cbe19a415c85cf018e1084078403f848e0a04066802b114e165c2cf824700be0d24068803f00a61c44073828f00b900ae1238079050201e4066824700be00ac0878099025a04440924099848e017c066802b021e08a42c780070132056c160824b177604dc0a7826b02fd02661a4823b03fa1e7a015c0cd069201e4123858f00be001c015809904ce4d6c43f8232813304242de822901da39bc12581090b7a0b8c0b68137029e02a40948673067e139c09f81648057042409182e301320494015812a81db0b8c160856b1fda044c2fa85bd05f901e612382e303060334076818102aa01e2076c24705c6060c06682d7048e017c0768010819b091c1718149019a08a40c1815703ce0a5467f828082af091c06682e3030608a40a4802305020c8c059891105be0acc10f81570b920e5c34a415780be48640ce81df028a0042066c247004601340a482e303ce04d42cf80cd0203040435586af1e89040679386a91e41033606681b1049204020a4c2470046041c0c08173016a15640ab40b585c6008c026813503ce017c0c281d7016a061c3558e79041a05220c3cf271cea1aa41068f210b3e06c40c541859e9a1aac791418180be01e405e8d0f048248620b9c229004605cc003816682e708a401182e303ce04d4793800703be055c7878f4d0432082c134416f8bda07c41688fee80ef0b8c03b416983ce059e1a8826e82930b8c09582c9059e0b440a48023024a348c10b415780be099c43f831482ab3dec96041459fde08b47c8413b8cb24b32094c6171f1a4552088c2e30471042e26a90e902161282011c00f02120c341718022820b07940f5804525c103f60a28212819f033c00e40ed8492003a072c0d3057e168206ac1c3032a024c71940d3800e42f2067c1c3012638f202ec27d00b9032e17780ce815f106426583d90a3a03a425790dc813b09440654023800a003c08291b3004501e60818e7d030501de0db80d5013a240c0e5406d83f20f5c1be404f884a073a01ac22301b900460e480110401005601a9019002a399201bc3090622055a016c02d21c9009e7e28fd7012a38a200ec1872015001e00e80270b3a013c8d881db000e00da027c01d004e001c2ac8fdb0ab2007400380270aba0004105804f0eae1dac3a985ef0a5216740f28eeb00da166c03b840f0bea40ac60d8fae80ef33ac112824d06aa01dc1148f951f4205ac28c8faa80ef306c7e7404f809e3f12036c55d003a009c00080070ab21674294806d03ca3bac82e900f1f6240c402787530bea17bc0c0905e80db0074013859d03b646c402ec235201d013e094827a806f3f147e781851c51009e07780070ab2167401b91b1004e38b47e981851f91009e013855d000e166c027805f1f9a38947ac8715005a15442fa820b06aa1d5c7e5876b19d60894126404f804e167421083ef0a8e013c2ce855d006e46c40038e07030a3d6a027d401183d009e28b859d006e46c428d8035004d00de003859d0b3614a44624035845e06ac04a9000804f21bc4358015830a40ea004c1b923b5001e00380af00f2009c0ec81e30aba15642ce859b24ee03f401b8035004e167493b852922124f7c2ac800700f201dc0ec81e30aba156c2cd852b0a8e387c7da8f171eaa00bc3de845900da04ec6758eed001209840c981988013002400a85590ab6044415082db08163ef201ac59b0b3a156c2ac855d03c6076403b802700f202bc003927701fa00dc2a3804f006a41947a48f8b0f7a05a445c820901da3aa201ac0790a8e16742ac855d03c6009c003927701fa166c0ec80af0a52442401b804f005e0e043c687950bde1c84612857702d21ef47c2803507a206647818ea504c2055404740598aee05ba027ce0f1c02397c01c87bd02d201648e28760806f14b42a380951c1e387c700803907021e342f780d310220164734829102d246247374007815e01e403b81e30aba166c2a38007009e385407e80ed041600c46ef4007806e01e401780e5004e194c057807900ee07642ae859b009e3d5c787822b00ba03b43c68e810112001a01bc0770b36013c0b3807903c615742a380371c29059e03c855d0b3a02547c480e580f200bc0df40af80f201dc013925b0b3a166c057809501ca013c76e40e58b36167403b802701ca02bc0ec865324b615742a3804f0a2e125475c8ebd1d66117410582151dc9039692d8559009e3b82057c07900ee009c92d81e30aba15642a38de1006e379203cc59b00ee009c027925b015e15742ac854720423dac766820b00be03b44888e9103ae0fbc018404f86ca146c1144027804e01dc28d805f004e166c0b940278b3616742ad85590aba01dc013804f03c609e48008e411ed600b42a8875301ce17bc6ba8ecc809f07647cd8f9f03b23e4c0f18e1703563e5c2fa81891f39009e03b81d90ab2156c2ce859b004e061402780791f4a17d47d381891f5101e60b380fd004e013c017859d030a01dc2ae85590ab6166c2a3818901ca01e20c4cf7f0a2a1ba4373842100be0b8c38a82cb058a05ec3fc930f233a177412b4167804e00bc2ce81850aba15640c487610dca40fc0b381938eb61e4c02e4189804e00bc86a805c82cf307c2fa8f7080f33dd460f9042809f16740138185012a07640f1855d0ab2166c1368fa31ede307c02787530bde1b9481b903b1efe) (ReplayFast.packedGroup 6 0x764013404b8012012c45e804b009e071402b91b11f65015e025804f039a484408b40318aae0824018404f809646c47cb404b801202a405e804b03b63e5a025c04b001202f4054814d03b63e8a025c009017a02a40ed8faa802b3b24768814d1da5004e03f927900ed002602d800f00960024009911127be01dc46984250d1e02ca009c0ef009e003c02d80148013002401180ef001e017c02d91b100263d4c2378425013a023c21a81e88027012c027800f00be015c02d80d301aa00ec01b91090726004c055842525de1af425f40d581ae034c06a40d781a641d206ac5f920f5034e2fe85f520ed002602d800f01de0022068c5330a52323415590f0819f003406d40cd9e5e053479f40c7803216042bd823d031e2c12062c07f22150236090808c80630fcc01840b99d1a071475140a9817202a205ec17901aa05e405e8e37029a391205ec179034207347fb40b9817a04cc05c40bd817a06540498ff8817b02f480240bf9f8a3f640e98fd6817b05ac81340bba012401c2f99004817302a40d281d31fe902d60218153215502ae03880aa816701c400c80d3124902be212809c804f009c05781cd043902be71281c31f8d007600e80cf1cc2073480b40ab80be06a201fc0ab015e065401f40af9f8a05ac7e740ab9fa23f5c0a68fc6815302a48018ff7033e4042054c0a9204a05d482440a9829a071481940a5800205347b74003815e000a051c85d000502768ec800281370a9c00140998462000a04bc1a700050246499800281032034001407f81e6000a03dc6f1000501e633d800280ef0a8400140759862000a039d3f7000501c6274800280db12440014069891e000a031c48b0005017e264800280b7107c0014057883a000a029c51d0005013e28d8002809b1424001404b8a0e000a021c4cb000500fe0498fc2806f06442c64035a33e0dba016d1bf22de00b2015c57101f900a600184cb0af60e5c28085ea804705f400140118a32000a007c517000500260018207081a052a002c8970007091c00782890006008c00482e3000a02e40b84005800604241868005004605640044003800600440268009005202ec01a82e300be02fc5dd812f1a4605da001c0090052004405d828d05c6000c0b680b90509000e0048029002202ec14680b30646013402f802b006e00fc19d824902fe4dac26a874d02ba424407f8c6102a2139408d800326c6050c0d8807508364a8a01fc0090052004405d828d01660c8c1a6805f01ba042c05e8090805700440268009005202ec01a81371a0a04e2008c10702f600a402f810f001202cc191803509aa02e40ae801101fe092417182d902da4d840bf4029806a00241018003007e091c1698229051a3f9c26a8323016618040ae8e891fbe03bc0738e3100563b0c014804b0736022404d87350e6e17bc396911b21ca3e440d680711fa900fe0048c29001200fc0fa804d06a20464171813500e61f7c0c18351001200d419180b3017a03ec07b81fe807f0a1402f828b0d7200d4171816d01ae063409b8037013900d60048cff051a00d4004831d0006067443082cb010235f48dd4035801207dc05290a28057002402f80ab012d0026083817b0085000e123802b0006001c2c08023006a006401f800909da121c027403f806a08a401f802b05c6079c14a40358056008c00181db03b20b8c2cf804d15b2079c09a80351e3900fe01580030b02001c03f82e300be091c011803f0306014c14081bd06a202d42ec85d500c607f402b405380060754171802b03b2091c0c1831f044e00fc011800704523c9c0b48280807f000c2c0802b048e008c02390f500d20c740ea81d9000e0b8c02f8d9f030602cc159820f113e016c17980c501b2168201acdf903560402015c0030376091c14080030382075402f8107064602cc159889f03ee0e6c6934019800e1682004c04d0452059a001c2e30056078c001800900a6013409a80771852165c07180e903060604191890900690026001802b03c2078c00380770012091c011400985c601b41598183062e0a72001c02b03c202140f1800700ee0b8c02f85a101a615ec001870b001200641be82b301c20044071818e8007001c01580850b4215ec29980d303c60b8c0518495000601e404c803f022901e617181e7026a03bc178407780560b8c02f807900f6001c0f180850b42034c299857b04ce002405181e7026a12540018f410bea3d0a004c05f0e16008c0718009031e01da051c695099e08a204cc00703c60214072407b80f201ec00cc02b000e078c04285a101a6006203dc247050101e603c807b013249741a082e906f24c6a04cc07b01320d2414040998056078c03d800702760a04071827480a7197c1a6804d00a60ae203dc0790056078c171809900f6008a04cc0790056078c17180e3001205bc03dc04d03ce170203cc10702f6165c003805f0e220a0418a835100f21a4c904407985c600ac0f18693020e01e402f8711009a04d40f3807b0b2e001c04c80a3015221fc0c38f228153322c12f409985f20ba412e8315050101e6171805f057205ec388834d009a014e15a803f84b20af2015c24705c6060c01580cd000e0b2401f8323016601b410f805303020552029c03f048e0b8c0c180b3064603340158007059201b410f85970b3e017c0298711123a0a140a280d680a7)) (q (ReplayFast.packedGroup 6 0x1524235811321e2177409382bb010601140788211018602341838038803b00540008069000e002403d90e7088203a421386d1054a005a00dc00100d2008c004808f25fe02140004015800201a402180230012000c018803d011e4bfa007c00f002a0cc400385b30086008c000800900d2006c4c993d50f0642448b086150882451405883fa803700040348331000e16cc011800900e2012c0578077084a18542a4916108d61f9c08985dd057642340b080831131005618680070b66008c081800112ae253403b861522c21fb43f8876f0e52007c16e93d4801f1b1400385b30076010c14f802302060004004800f00d2027c4ab8071009601dc08688e1084a1c342af86290d7e144401280b504e1003e00385b3004600843c1909122c2185403b89cc800f00040348006801b008c0818954800f00240008bdf01d2005c33f80430a02008c05190e7034618a430382bb011e020497f40018002001c00080110019001e0088003810a000c00780070091003e0018007002a078c00740158012403c0018015000f01840034015801240c40ba905903c63f7a007cfd5029a3f32001c003001a0194003c0090189000e000806d001200340018019003a040c071800703c6039408e80c6801b0004007800d0036163c00a807f0725006e006801b03f60504807401b8b1e00542c28e5b0bee39ca006c01b1cb609f400d800d1ccd006e00d802920b1006e00d8029801a017200dc1cd007d000e00180091e7d000e0018f2e801b01fc9ef4003881a014c00683ef006e000c701802f00360f3479a8051005600b48728f4f1e1e1cac0ea85ef1e36306c1128028806f014c20681cd006e4844701402b80a200ac006403d80d2025c873400d801a00f40428000807b00342068055007a484401b405587b2014a006ce03039a00bc2ff8f4d00360034029c6011e8d00361e68f35128a3d3c006808a8037380c01781cd081a005c45681df1e1e1bac2ab8e7901be3acc14d872d21aa006a027c06d000202142cf8009002d012e038806301310126004801c8083017c05683fd23e5007600e80a880734cbc1988d1480570fbc015402780d201d200dccb1007200bc70a4019801201fa006c04f0af60064034800d03b2001c2bd8301001201d400d80710bce42e42f6853505ea029c064401b8012013c005800d0af6078c00c831925fe01ac07880232791003600681e1004d0036004857b009e0064006806300ea01c4180801b07ba179c1c782b10a69006e020857b009e0064004800d00c6040c03a800b03ca006c15780f08037018c011801b01b647449e4919d23ea04c2020c00b23fe4732006c00b23fe47342bd804f0032002c0348103001a07842ae81d5035e0414067400d80460032013c009001647fc0748026801b15ec027801900d2010404280090206002c06d800d026a012402580f080930c0435e85ab01be019c90b80a10852079425f81bb00f1010600591ff0012006c013c049004d006e020801b0181013e036859f0001012e06093c9223900fe7208141203900f679f81c51e8d00de0668f34804b0f9c1f480eb07220092019c06900e500c6038806300a50076008801d002200c40a681c520790076048801d20b1005601b8015006606847334037a0b240c40d68e5a8067067c00a4031812240040cf901c804f0814554401d82ea40c200ad03d02823932009c32b1a110006013801d0002002400980e324220052013c027006e007490880270002002405e80e31d9e05ac7634027803a000400480930386009c05e92651bc5009e0ca8093003a000407192111d8900760008009002e007401380930266038c7654027803a002400b800101c607ba00ec009002e00046198009002e00040718edb038a3b22000c0130012009c0548065003a000402580310172022408f846f20c2071480a403181d2004a013c0132422004c000804b004e3fdc2bc924f1869009e004801303c20074000814d014a00c4543401d80260004004801d03c63f5a00ec0090002004c0548eeb001241242c285f92099004e0048017017a15fc0098009002e4f7c05e40018096000401b8093038606c40048017017a15fc00c867d006637ec01386990d4a38fc00e860500b100de0048017017a15fc00c8033050e1aac3528072806715fc0098398800300fc019804f001202a402b813d017e0774000803d03a600dc3ee8f38807b012c0049005223603a43b0837b038d00de004804f017e0774000804b045601540e990570aee03a40da81c70ec2444c1e84033809e074402580c3001200f401f80a900ca00cc3ee80f5004a021c01b81d320ae15dc3f2815f23fa3bac0b1846f00e2034482a802300de177411086b6806f00f400480a900ca03d4012808700963534802856d0fca057c8fe8eeb08de01c423180bb016a00da019c009009e00fc0258033200a446c05f876101d2077488981c725220002019c009009e00fc025822b03a63ce405f80e903ba071c0008089006620141e8404f809e00fe908800903c600fa027c1330126012c00480a900ca03a47478089023e11bc80d404b8012012c027805b013a024c09981951f3202547c9409d8012016c7ca81d302d63eb47d080958afe004c1b0405b80b63e5404a8e1a80b7024c0e18e16809f002402781db236202a202bcef903a63bfa027c009002e) (q (ReplayFast.packedGroup 4 0x9dc1248999008e261a001c005000e0004004806901f20bbc0a3800301d21b442284005801e00442238001000e008c002824b1a46005400980b70b9201ec07f81f3002e2d7c042819d0c5209fc0f640178526000200ac00100d2010c011800907f602dc4b54005800201a40038043001200541fd80e9002e156400240158002001c2af8085000b00040348007020600240028147002e1e7407880b713ea43141228035141100460008069088e001c2d980230206002400880150c2a45843f687f10e4a1ca41248c931296253c419808512b6005c23e8d64802b000403480070086008c081800907f603a405b8005028e005c4b5935b048a00d44a54011800201a400385b300464f14125874d12d6424405b91610c2a1142007c00f002a006c00e8011009a000414f809f003e18d4314870d0d7e009403e808301c603a43568210804b001c00480010b6600ec0a38569222e2ffa00fc02300ee276200ec01b0022005400380430002002436880f907f6032c0748146803700540218009000200c40018033007a0014141827f1ef2079200ac00f000e16cc01d80430046040c0008009003601a400a801d009a023c00f8a5f0d7a1b4402083fa803f001c08180090136295a00dc0070046040c000800900d20054026801d011e006c04d8077084a) (ReplayFast.packedGroup 3 0x8c003804f000a000c0004005853e001400086c50e1a0062000c0230002092c4b5800b002500060028781001e0044000806300e2003414f802300121c344f08097154d00460058023052d003e0068781211a4f1401189d900160a5a002c00d00460044007801513b234249e2832b211a1e0400240158022000e0018023020600543c08783211a424444a82d48023008c004800100c601d4008824b12d6001400ac0210019004e006802310510046004800100c601d400180230f0642444e988951381003e0008009004d001e14f89b08007008c14f800313610016081802312ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33459 : (runProg 6 (evenMask 217) (s33459,get4 s33459 0) p33459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h84 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u14 14),(R (R Z7740 u64 64) u98 98),(R u1 Z3 1)⟩,⟨Z1091,(R (R Z5227 u39 39) u103 103),Z1091,Z1091⟩,⟨(R Z1971 u98 98),(R (R Z5827 u39 39) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6774,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4366,Z7849,(R u84 (R u72 Z179 72) 84)⟩,⟨Z1350,(R (R Z5435 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u12 Z2261 12),Z6114,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3055,(R Z6958 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R u12 Z462 12),Z4588,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6418,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3297,Z7267,Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5109 u14 14),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1737 u42 42),Z5675,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2605 113),(R Z6600 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7544,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u14 14),(R (R Z7762 u64 64) u98 98),(R u65 Z31 65)⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨(R (R Z2077 u103 103) u120 120),Z5966,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u106 Z2975 106),Z6814,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4418,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1394,Z5461,Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z6190 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3091,(R Z7015 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z531,(R (R Z4632 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1533 93),Z5592,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z6498 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z7346 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z922 84),(R Z5129 u14 14),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨(R Z2675 u120 120),Z6632,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3672,Z7597,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,Z7789,(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z5274,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6008,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2999,(R (R Z6847 u64 64) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z298,Z4468,Z298,Z298⟩,⟨(R u84 Z1441 84),Z5498,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7123 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z580 12),Z4722,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5622,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,Z7378,Z3432,Z3432⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5157 u14 14) u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1836,Z5740,Z1836,Z1836⟩,⟨Z2751,Z6676,Z2751,Z2751⟩,⟨Z3765,Z7630,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4251,Z7819,(R u65 Z116 65)⟩,⟨Z1307,Z5302,Z1307,Z1307⟩,⟨Z2225,(R Z6062 u98 98),Z2225,Z2225⟩,⟨Z3033,Z6866,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4523 u39 39) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1476 29),Z5527,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6374,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,(R Z7166 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z745 u16 16),(R Z5088 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1645,Z5651,Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R Z6562 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z7520 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z1031 84),(R Z5192 u14 14),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1868 u98 98),Z5788,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2796 56),Z6734,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3861,(R Z7714 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4134 u14 14),(R Z7744 u98 98),(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),Z5233,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1975 u98 98),(R (R Z5836 u39 39) u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2927 113),Z6797,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z5442,Z1356,Z1356⟩,⟨(R u106 Z2271 106),(R Z6132 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6991 u28 28) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z502,Z4600,Z502,Z502⟩,⟨(R u29 Z1501 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2471 80),Z6426,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3306,(R Z7309 u28 28),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5114 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R (R Z5681 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6608,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3619,(R Z7551 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4184 u14 14),Z7771,(R u1 Z36 1)⟩,⟨(R u24 Z1151 24),Z5253,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5980,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2982 106),(R Z6831 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z282,Z4432,Z282,Z282⟩,⟨Z1401,(R (R Z5473 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6202,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3095,Z7028,Z3095,Z3095⟩⟩,⟨⟨Z555,(R (R Z4643 u39 39) u103 103),Z555,Z555⟩,⟨Z1552,(R (R Z5600 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R Z6506 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z7353 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z927,(R Z5135 u14 14),Z927,Z927⟩,⟨Z1824,(R (R Z5717 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6652 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3722,(R Z7604 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4220,Z7797,Z88⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5280,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2197,Z6018,Z2197,Z2197⟩,⟨Z3006,Z6851,Z3006,Z3006⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4490,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u84 Z1448 84),Z5508,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6274,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3180 u64 64),(R Z7130 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5058 u14 14),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6536 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7389,Z3439,Z3439⟩⟩,⟨⟨Z980,(R Z5163 u14 14),Z980,Z980⟩,⟨Z1850,Z5746,Z1850,Z1850⟩,⟨Z2770,Z6684,Z2770,Z2770⟩,⟨Z3793,(R (R Z7692 u28 28) u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R Z7826 u64 64),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),Z5312,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2237,Z6074,Z2237,Z2237⟩,⟨Z3038,Z6874,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4535,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3245,Z7180,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z755 80),(R Z5093 u14 14),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u49 Z2577 49),Z6570,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,(R Z7524 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5211,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5794 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u120 120),Z6751,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3874,(R Z7723 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4146 u14 14),(R Z7748 u98 98),(R u65 Z23 65)⟩,⟨Z1128,Z5237,Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z5856,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2939 113),Z6802,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4384,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u106 Z2280 106),Z6146,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3082,(R (R Z7000 u64 64) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R Z506 u76 76),Z4616,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z5575,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6434,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3314 u120 120),(R Z7321 u28 28),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5119 u14 14) u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z5686 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u56 Z2645 56),Z6616,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3635,(R (R Z7587 u28 28) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R Z7775 u64 64),(R u1 Z41 1)⟩,⟨Z1160,Z5259,Z1160,Z1160⟩,⟨(R u106 Z2166 106),(R Z5992 u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2986 106),(R (R Z6838 u28 28) u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z286 72),Z4445,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1406,Z5479,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6214,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3099,Z7064,Z3099,Z3099⟩⟩,⟨⟨(R Z559 u76 76),Z4676,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1556 29),Z5607,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6514 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩,⟨⟨Z936,(R (R (R Z5140 u14 14) u39 39) u103 103),Z936,Z936⟩,⟨Z1828,Z5723,Z1828,Z1828⟩,⟨Z2731,Z6660,Z2731,Z2731⟩,⟨Z3756,(R Z7611 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,Z7801,(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,(R Z6026 u64 64),Z2211,Z2211⟩,⟨Z3023,Z6857,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z331 72),Z4506,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 Z1457 84),(R (R Z5513 u39 39) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6350,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3195,Z7138,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5062 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5638,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z6544 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z7397 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5169 u14 14) u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1854,(R (R Z5762 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2780,Z6696,Z2780,Z2780⟩,⟨Z3823,(R Z7698 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4338 u39 39) u103 103),(R Z7832 u64 64),(R u65 Z130 65)⟩,⟨Z1336,Z5422,Z1336,Z1336⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨Z3046,Z6878,Z3046,Z3046⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4552,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1489 93),Z5540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z6398 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R Z7241 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z776,(R Z5100 u14 14),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,Z7535,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5808,Z1936,Z1936⟩,⟨(R Z2839 u103 103),Z6756,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3879,(R (R Z7731 u28 28) u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u14 14),(R (R Z7753 u64 64) u98 98),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z5242,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2067,Z5954,Z2067,Z2067⟩,⟨(R Z2969 u42 42),Z6809,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z247,(R (R Z4392 u39 39) u103 103),Z247,Z247⟩,⟨(R Z1383 u28 28),Z5455,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3087,Z7010,Z3087,Z3087⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4627 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1529 93),Z5584,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2480 80),(R Z6446 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3318,Z7328,Z3318,Z3318⟩⟩,⟨⟨(R Z907 u20 20),(R Z5125 u14 14),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨(R u84 Z2664 84),Z6624,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3644,(R Z7591 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,Z7780,(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z5265,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2178 106),Z6000,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2990,(R Z6842 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z290,Z4462,Z290,Z290⟩,⟨Z1410,(R (R Z5486 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2324 109),(R Z6250 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7094 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),Z4698,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1566 29),Z5616,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z6524 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,Z7371,Z3375,Z3375⟩⟩,⟨⟨Z962,(R Z5146 u14 14),Z962,Z962⟩,⟨Z1832,(R (R Z5729 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2743,Z6668,Z2743,Z2743⟩,⟨Z3761,(R Z7617 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4246,(R Z7807 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨Z3029,Z6861,Z3029,Z3029⟩⟩,⟨⟨Z343,Z4516,Z343,Z343⟩,⟨(R u29 Z1471 29),Z5522,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,(R Z7151 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z710 80),(R Z5068 u14 14),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1638 80),Z5644,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2549 113),(R Z6554 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R (R Z7512 u28 28) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5181 u14 14),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1864,Z5774,Z1864,Z1864⟩,⟨(R Z2784 u120 120),(R Z6712 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3854,(R Z7706 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4358,Z7844,(R (R Z164 u8 8) u20 20)⟩,⟨Z1346,Z5429,Z1346,Z1346⟩,⟨(R u12 Z2249 12),Z6096,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3050,(R Z6931 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R Z6410 u98 98),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3291,(R Z7249 u98 98),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5104 u14 14),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1733 u42 42),Z5670,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),Z6586,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,Z7540,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1077 93),Z5222,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5816,Z1948,Z1948⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6768 u28 28),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3883,(R Z7735 u98 98),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4124 u14 14),(R Z7741 u98 98),(R u1 Z8 1)⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R Z1972 u98 98),(R (R Z5829 u39 39) u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6778 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z180 72),Z4369,(R Z7851 u64 64),(R u72 Z180 72)⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨(R u12 Z2262 12),Z6118,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3060,(R (R Z6982 u28 28) u98 98),Z3060,Z3060⟩⟩,⟨⟨Z491,(R (R Z4590 u39 39) u103 103),Z491,Z491⟩,⟨(R u93 Z1498 93),Z5558,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2468 80),Z6420,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3300,Z7273,Z3300,Z3300⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5110 u14 14),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1765,Z5677,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6602,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R Z7545 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u14 14),(R (R Z7765 u64 64) u98 98),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z5249,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z2976,Z6815,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z275 72),Z4422,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1395,Z5463,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R Z6192 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3092,Z7016,Z3092,Z3092⟩⟩,⟨⟨Z550,(R (R Z4638 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1534 93),Z5593,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),(R Z6500 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3331,(R Z7348 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5130 u14 14) u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,Z5714,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6634,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3689,Z7598,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R Z7790 u64 64),(R u65 Z67 65)⟩,⟨Z1200,Z5275,Z1200,Z1200⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6010,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3002,Z6848,Z3002,Z3002⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1443,Z5501,Z1443,Z1443⟩,⟨(R u45 Z2331 45),Z6262,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7127 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4726,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),Z5623,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,Z7379,Z3433,Z3433⟩⟩,⟨⟨(R u84 Z971 84),(R Z5159 u14 14),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1837,Z5742,Z1837,Z1837⟩,⟨Z2754,Z6678,Z2754,Z2754⟩,⟨Z3767,(R (R Z7688 u28 28) u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R Z7822 u64 64),(R u65 Z117 65)⟩,⟨Z1324,Z5305,Z1324,Z1324⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨Z3034,Z6867,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4524 u39 39) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1477 29),Z5529,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6378,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R Z7169 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5089 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1648 80),Z5652,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2557 113),(R Z6564 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R (R Z7521 u28 28) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z1035 84),Z5208,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1869,(R (R Z5790 u39 39) u103 103),Z1869,Z1869⟩,⟨Z2828,(R Z6738 u98 98),Z2828,Z2828⟩,⟨Z3866,(R (R Z7717 u28 28) u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4136 u14 14),(R Z7745 u98 98),(R u65 Z20 65)⟩,⟨(R u24 Z1108 24),Z5234,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1976 u98 98),(R (R Z5837 u39 39) u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2928 113),Z6798,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4381,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨Z2273,Z6134,Z2273,Z2273⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6993 u98 98),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),Z4602,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1502 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2472,Z6428,Z2472,Z2472⟩,⟨(R Z3311 u120 120),Z7312,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5115 u14 14),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5682 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,Z7558,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4186 u14 14),Z7772,(R u1 Z37 1)⟩,⟨(R u24 Z1154 24),Z5255,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R Z5986 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z6832 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z283,Z4436,Z283,Z283⟩,⟨Z1402,Z5475,Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z6206,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3096,Z7029,Z3096,Z3096⟩⟩,⟨⟨Z556,(R (R Z4644 u39 39) u103 103),Z556,Z556⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6508 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z7354 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z928,(R Z5136 u14 14),Z928,Z928⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z6654,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,Z7605,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4222 u39 39) u103 103),Z7798,(R u1 Z89 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5282,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨Z3009,Z6853,Z3009,Z3009⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4492,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u84 Z1450 84),Z5509,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),Z6278,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R Z7131 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5059 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6538 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩,⟨⟨Z981,(R Z5164 u14 14),Z981,Z981⟩,⟨Z1851,Z5750,Z1851,Z1851⟩,⟨Z2777,(R Z6688 u64 64),Z2777,Z2777⟩,⟨Z3794,(R (R Z7693 u28 28) u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,Z7827,(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),Z5418,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2238,Z6078,Z2238,Z2238⟩,⟨Z3042,Z6875,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z392 72),Z4536,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1486 93),Z5536,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3246,Z7207,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5094 u14 14) u39 39) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6572,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,(R (R Z7530 u64 64) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5213,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1917 109),Z5804,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6753 u28 28),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3875,(R Z7725 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u14 14),(R Z7749 u98 98),(R u65 Z24 65)⟩,⟨Z1131,Z5238,Z1131,Z1131⟩,⟨(R u56 Z2044 56),Z5860,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2942,Z6803,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z233 65),Z4386,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z5451,Z1376,Z1376⟩,⟨(R u106 Z2282 106),Z6148,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3083,Z7001,Z3083,Z3083⟩⟩,⟨⟨Z512,Z4618,Z512,Z512⟩,⟨(R u29 Z1509 29),Z5578,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2477 80),Z6440,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3315 u120 120),Z7323,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z883,(R Z5121 u14 14),Z883,Z883⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2652 u20 20),Z6618,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3639,(R Z7588 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,Z7776,(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5260 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u106 Z2172 106),Z5994,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2987,(R Z6839 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z287 72),Z4450,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1407,Z5480,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3100,(R Z7067 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z560 u76 76),Z4684,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6518 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7364,Z3359,Z3359⟩⟩,⟨⟨(R Z957 u20 20),(R Z5142 u14 14),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,Z5724,Z1829,Z1829⟩,⟨Z2734,Z6662,Z2734,Z2734⟩,⟨Z3758,Z7612,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4234,(R Z7802 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z6028 u64 64),Z2212,Z2212⟩,⟨Z3025,Z6858,Z3025,Z3025⟩⟩,⟨⟨(R u72 Z332 72),Z4507,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1462 u76 76),Z5516,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6358 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3198,Z7145,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5064 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5640,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z6546 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7493,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5170 u14 14) u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1861,(R (R Z5763 u39 39) u103 103),Z1861,Z1861⟩,⟨(R Z2781 u120 120),(R Z6700 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3829,(R Z7700 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4340 u39 39) u103 103),Z7835,Z139⟩,⟨Z1341,(R (R Z5423 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨Z3047,(R Z6880 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4558 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5541,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2433 u103 103),(R Z6400 u64 64),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3260,(R Z7243 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5101 u14 14),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7536,Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1050 29),Z5219,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u56 Z2841 56),Z6759,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3880,(R (R Z7732 u28 28) u64 64),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4158 u14 14) u39 39) u103 103),(R Z7755 u98 98),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),Z5244,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2069 72),Z5958,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2971 u42 42),Z6810,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4402,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1384 u28 28),(R (R Z5456 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),Z6162,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3088,Z7011,Z3088,Z3088⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4628 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1530 93),Z5586,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2481 80),(R Z6448 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,(R Z7331 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z908,(R Z5126 u14 14),Z908,Z908⟩,⟨(R Z1817 u103 103),Z5705,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2669 84),(R Z6626 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3645,(R Z7592 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,(R Z7781 u64 64),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z5266,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6002,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z2991 106),(R Z6843 u98 98),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z291,Z4463,Z291,Z291⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z6252 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7099,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4702,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6525 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z7372,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z967 84),(R Z5147 u14 14),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1833,(R (R Z5730 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u56 Z2748 56),(R Z6670 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3762,Z7625,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4247,Z7810,(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5298,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,Z6048,Z2222,Z2222⟩,⟨Z3030,(R Z6862 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R Z352 u103 103),Z4519,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1472 29),Z5523,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2365 109),Z6368,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,Z7152,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z712 80),(R Z5070 u14 14),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R Z6556 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7513 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1025 84),(R Z5182 u14 14),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u98 98),Z5776,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2785,(R Z6721 u98 98),Z2785,Z2785⟩,⟨Z3855,(R Z7707 u28 28),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4362,(R Z7845 u64 64),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1347,Z5432,Z1347,Z1347⟩,⟨(R u12 Z2251 12),(R Z6100 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3051,(R Z6948 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),Z4578,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5553,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6412 u98 98),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,Z7257,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5105 u14 14),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1734 u42 42),Z5671,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),Z6590,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z7541,Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1082 93),Z5223,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,(R (R Z5823 u39 39) u103 103),Z1953,Z1953⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6769 u98 98),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3885,(R Z7736 u98 98),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4130 u14 14),(R Z7742 u98 98),(R u1 Z11 1)⟩,⟨(R u24 Z1096 24),Z5230,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1973 u98 98),(R (R Z5830 u39 39) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4370,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨(R u106 Z2269 106),(R Z6128 u28 28),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3066,(R Z6984 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4591 u39 39) u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1499 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,Z6422,Z2469,Z2469⟩,⟨Z3302,(R Z7277 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z830,(R Z5112 u14 14),Z830,Z830⟩,⟨(R Z1787 u39 39),Z5678,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),Z6604,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4171 u14 14),Z7769,(R u65 Z34 65)⟩,⟨Z1148,(R (R Z5250 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5974,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2978 106),(R (R Z6829 u28 28) u98 98),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z276 72),Z4426,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1396,Z5464,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z6194 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,Z7017,Z3093,Z3093⟩⟩,⟨⟨Z551,(R (R Z4639 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1535 93),Z5596,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R Z6502 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,(R Z7351 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z924 84),(R Z5132 u14 14),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3716,Z7600,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,Z7791,(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),(R (R Z5277 u39 39) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6014,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3003,Z6849,Z3003,Z3003⟩⟩,⟨⟨(R Z321 u8 8),Z4472,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1444 84),Z5502,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2332 45),Z6270,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7128 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4730,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),Z5624,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(R Z7382 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z972 84),(R Z5160 u14 14),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1838,Z5744,Z1838,Z1838⟩,⟨Z2768,Z6680,Z2768,Z2768⟩,⟨Z3771,(R (R Z7689 u28 28) u98 98),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4316,Z7824,(R u65 Z118 65)⟩,⟨Z1327,Z5310,Z1327,Z1327⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨Z3035,(R Z6868 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u72 Z386 72),Z4530,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1483 29),Z5530,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6380,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),(R Z7172 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5090 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1651 80),Z5654,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,(R (R Z6566 u64 64) u98 98),Z2575,Z2575⟩,⟨Z3503,(R Z7522 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5209,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1870 u98 98),(R (R Z5791 u39 39) u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2831,Z6743,Z2831,Z2831⟩,⟨Z3868,(R Z7719 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u14 14),(R Z7746 u98 98),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z5235,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6799,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4382,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨Z2274,Z6138,Z2274,Z2274⟩,⟨Z3079,(R Z6994 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z504 106),Z4604,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1504 29),Z5572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z6430,Z2473,Z2473⟩,⟨(R Z3312 u120 120),Z7313,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5116 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R (R Z5684 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6612,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3632,Z7559,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,Z7773,(R u1 Z38 1)⟩,⟨(R u24 Z1155 24),Z5256,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),(R Z5988 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2984 106),(R Z6834 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4439 u39 39) u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1403,Z5476,Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z6210,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3097,(R Z7030 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z557,(R (R Z4647 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1554 29),Z5605,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z6510 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z7356 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z929,(R Z5137 u14 14),Z929,Z929⟩,⟨Z1826,Z5720,Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6656,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,Z7606,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4223 u39 39) u103 103),Z7799,(R u1 Z90 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5283,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2199,Z6022,Z2199,Z2199⟩,⟨Z3018,(R Z6855 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z328 72),Z4494,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1452,Z5510,Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z6290 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R (R Z7136 u64 64) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5060 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6540 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R Z7391 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z982,(R (R (R Z5166 u14 14) u39 39) u103 103),Z982,Z982⟩,⟨Z1852,Z5751,Z1852,Z1852⟩,⟨Z2778,Z6692,Z2778,Z2778⟩,⟨Z3799,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4332,Z7828,(R u65 Z128 65)⟩,⟨(R Z1333 u28 28),Z5419,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2239,Z6082,Z2239,Z2239⟩,⟨Z3043,Z6876,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4547,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6390,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3254,Z7222,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z757 80),(R Z5096 u14 14),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,Z7531,Z3564,Z3564⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5214 u39 39) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6754 u98 98),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3876,(R (R Z7726 u28 28) u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u14 14),(R Z7750 u98 98),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z5239 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u56 Z2047 56),Z5867,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),Z4388,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,Z5452,Z1380,Z1380⟩,⟨(R Z2293 u76 76),Z6150,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3085,Z7002,Z3085,Z3085⟩⟩,⟨⟨(R u12 Z513 12),Z4620,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6442,Z2478,Z2478⟩,⟨(R Z3316 u120 120),Z7324,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z905 u20 20),(R Z5122 u14 14),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1813 u103 103),Z5696,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z6620,Z2662,Z2662⟩,⟨Z3641,(R Z7589 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,Z7777,(R u1 Z43 1)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨(R u106 Z2174 106),Z5996,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2988 106),(R Z6840 u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z288 72),Z4452,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1408,(R (R Z5482 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z6226,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3101,Z7082,Z3101,Z3101⟩⟩,⟨⟨(R Z561 u76 76),Z4688,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1564 29),Z5611,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6520 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z7369 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z959 u20 20),(R Z5143 u14 14),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,(R (R Z5726 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u56 Z2737 56),Z6664,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3759,Z7613,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4235,Z7804,(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨Z3026,Z6859,Z3026,Z3026⟩⟩,⟨⟨(R u72 Z334 72),Z4510,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1468 29),Z5519,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6360 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3200,Z7146,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5065 u14 14) u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6548 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5171 u14 14) u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,(R (R Z5766 u39 39) u103 103),Z1862,Z1862⟩,⟨(R Z2782 u120 120),(R Z6706 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3847,(R (R Z7704 u28 28) u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z141,Z4350,(R Z7836 u64 64),Z141⟩,⟨Z1344,Z5425,Z1344,Z1344⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨Z3048,(R Z6921 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4559 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z6406 u28 28),Z2435,Z2435⟩,⟨Z3261,(R Z7244 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z806 80),(R Z5102 u14 14),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5666,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6582,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7538 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),Z5220,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5814,Z1940,Z1940⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6760,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3881,(R Z7733 u98 98),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4159 u14 14) u39 39) u103 103),(R (R Z7758 u64 64) u98 98),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z5245,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2071 72),Z5960,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2972 u42 42),Z6811,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4410,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1385 u28 28),Z5458,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),Z6178,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3089,Z7012,Z3089,Z3089⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4630 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2482,(R (R Z6494 u28 28) u98 98),Z2482,Z2482⟩,⟨Z3320,(R Z7344 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z920 84),(R Z5127 u14 14),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,(R (R Z5709 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u84 Z2670 84),(R Z6628 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3649,(R Z7593 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R Z7786 u64 64),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z5267,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6004,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z2992 106),(R Z6845 u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z292,Z4466,Z292,Z292⟩,⟨Z1412,Z5496,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R Z6254 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4704,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1568 29),Z5619,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6526 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,Z7374,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R Z5149 u14 14) u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1834,(R (R Z5731 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2749 56),(R Z6672 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3763,(R Z7626 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4248,(R Z7811 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z5300,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨Z3031,Z6863,Z3031,Z3031⟩⟩,⟨⟨(R u72 Z380 72),Z4520,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1473 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6370,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3208,(R Z7157 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z722,(R Z5071 u14 14),Z722,Z722⟩,⟨(R u80 Z1642 80),Z5646,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),(R Z6558 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R Z7514 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1029 84),(R Z5190 u14 14),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1866 u98 98),Z5780,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2786 u120 120),Z6723,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3857,(R Z7708 u28 28),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4363,Z7846,(R u72 Z174 72)⟩,⟨Z1348,Z5433,Z1348,Z1348⟩,⟨(R u12 Z2252 12),Z6102,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3052,Z6951,Z3052,Z3052⟩⟩,⟨⟨Z455,Z4580,Z455,Z455⟩,⟨(R u93 Z1495 93),Z5554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6414,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,Z7265,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5106 u14 14),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1735,(R (R Z5672 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7542,Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z5825 u39 39) u103 103),Z1960,Z1960⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6770,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3886,(R Z7738 u98 98),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u14 14),(R Z7743 u98 98),(R u1 Z18 1)⟩,⟨Z1102,Z5232,Z1102,Z1102⟩,⟨Z1974,(R (R Z5831 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z6795 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u106 Z2270 106),(R Z6130 u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6987 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4592 u39 39) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,(R (R Z5561 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u80 Z2470 80),Z6424,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3303,Z7285,Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5113 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),Z5679,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6606,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,Z7548,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z4182 u14 14),Z7770,Z35⟩,⟨(R u24 Z1149 24),Z5252,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5978,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2979,(R Z6830 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z277 72),Z4428,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1400,(R (R Z5465 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z6196 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3094,(R Z7021 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z554,(R (R Z4642 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1536 93),Z5599,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z6504 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z7352 u28 28) u64 64),Z3335,Z3335⟩⟩,⟨⟨Z926,(R Z5133 u14 14),Z926,Z926⟩,⟨Z1823,Z5716,Z1823,Z1823⟩,⟨(R u113 Z2713 113),(R Z6650 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,Z7601,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4219,Z7792,(R Z87 u98 98)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5279,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨Z3005,Z6850,Z3005,Z3005⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4484 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1446,Z5507,Z1446,Z1446⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z7129 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4731,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z6534 u98 98),Z2522,Z2522⟩,⟨Z3436,(R Z7387 u64 64),Z3436,Z3436⟩⟩,⟨⟨Z979,(R Z5162 u14 14),Z979,Z979⟩,⟨Z1849,Z5745,Z1849,Z1849⟩,⟨Z2769,Z6682,Z2769,Z2769⟩,⟨Z3774,(R (R Z7690 u28 28) u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,Z7825,(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),Z5311,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2236,Z6070,Z2236,Z2236⟩,⟨Z3037,(R Z6873 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4534,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1484 93),Z5533,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z6382,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3242,(R Z7177 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R Z748 u16 16),(R Z5092 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z5655 u39 39) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z6568 u64 64) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,(R Z7523 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5210,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5793 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6750,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3873,(R (R Z7722 u28 28) u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u14 14),(R (R Z7747 u64 64) u98 98),(R u65 Z22 65)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6801,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4383,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,(R (R Z5446 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u106 Z2279 106),Z6142,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3080,(R Z6995 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z505 106),Z4615,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1505 29),Z5574,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),Z6432,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3313,(R Z7319 u64 64),Z3313,Z3313⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5118 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R (R Z5685 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2628,Z6614,Z2628,Z2628⟩,⟨Z3633,(R Z7563 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4196,Z7774,(R u1 Z39 1)⟩,⟨(R u24 Z1158 24),Z5257,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 Z2165 106),(R Z5990 u98 98),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2985,(R Z6835 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4440 u39 39) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1404,Z5478,Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z6212,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3098,Z7055,Z3098,Z3098⟩⟩,⟨⟨Z558,(R (R Z4648 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1555 29),Z5606,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6512 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,(R (R Z7361 u64 64) u98 98),Z3353,Z3353⟩⟩,⟨⟨Z934,(R Z5139 u14 14),Z934,Z934⟩,⟨Z1827,Z5722,Z1827,Z1827⟩,⟨(R u113 Z2726 113),Z6658,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4224 u39 39) u103 103),Z7800,(R u1 Z91 1)⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨Z3020,Z6856,Z3020,Z3020⟩⟩,⟨⟨(R u72 Z329 72),Z4502,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u84 Z1454 84),Z5512,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2359 109),(R Z6292 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,Z7137,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5061 u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R Z6542 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7394 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z988,(R (R (R Z5167 u14 14) u39 39) u103 103),Z988,Z988⟩,⟨Z1853,Z5752,Z1853,Z1853⟩,⟨Z2779,Z6694,Z2779,Z2779⟩,⟨Z3800,(R Z7697 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4336,(R Z7829 u64 64),(R u65 Z129 65)⟩,⟨Z1335,Z5420,Z1335,Z1335⟩,⟨Z2240,Z6084,Z2240,Z2240⟩,⟨Z3044,(R Z6877 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4551,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1488 93),Z5539,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3258,(R Z7240 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z758 80),(R Z5099 u14 14),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6576,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩,⟨⟨Z1042,Z5216,Z1042,Z1042⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),Z6755,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3878,(R (R Z7729 u28 28) u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u14 14),(R Z7751 u98 98),(R u65 Z26 65)⟩,⟨Z1140,Z5241,Z1140,Z1140⟩,⟨(R (R Z2052 u8 8) u39 39),Z5872,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2959,(R Z6808 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z244,(R (R Z4390 u39 39) u103 103),Z244,Z244⟩,⟨(R Z1381 u28 28),Z5453,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3086,Z7009,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4626 u39 39) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2479 80),Z6444,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3317,Z7327,Z3317,Z3317⟩⟩,⟨⟨(R Z906 u20 20),(R Z5124 u14 14),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1814 u103 103),Z5697,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u84 Z2663 84),Z6622,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3642,(R Z7590 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4204,Z7778,(R u1 Z44 1)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨(R u106 Z2175 106),Z5998,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2989 106),(R Z6841 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z289 72),Z4458,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1409,(R (R Z5483 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,Z7087,Z3102,Z3102⟩⟩,⟨⟨(R Z562 u76 76),Z4690,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1565 29),Z5615,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z6522 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,Z7370,Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),(R Z5145 u14 14),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,(R (R Z5727 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2742,Z6666,Z2742,Z2742⟩,⟨Z3760,Z7615,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4242,Z7806,(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨Z3028,Z6860,Z3028,Z3028⟩⟩,⟨⟨Z340,Z4514,Z340,Z340⟩,⟨(R u29 Z1469 29),Z5521,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),(R Z6362 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,Z7148,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z709 80),(R Z5067 u14 14),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5642,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6550 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z7500 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z1023 84),(R Z5180 u14 14),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1863,(R (R Z5767 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2783 u120 120),(R Z6708 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3850,(R Z7705 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4352,(R Z7839 u64 64),(R u12 Z150 12)⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨Z3049,Z6925,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4560 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z5548,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R Z6408 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,(R Z7248 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5103 u14 14),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5669,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,Z7539,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1076 93),Z5221,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5815,Z1943,Z1943⟩,⟨(R u56 Z2846 56),Z6766,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3882,(R Z7734 u98 98),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4160 u14 14) u39 39) u103 103),(R Z7761 u98 98),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z5246,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2074 72),Z5964,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2973,Z6813,Z2973,Z2973⟩⟩,⟨⟨(R Z270 u8 8),Z4414,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R u45 Z2306 45),Z6182,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3090,Z7014,Z3090,Z3090⟩⟩,⟨⟨Z524,(R (R Z4631 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1532 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z6496 u28 28) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,(R Z7345 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z921 84),(R Z5128 u14 14),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,⟨(R u84 Z2674 84),Z6630,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3651,(R (R Z7596 u64 64) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,Z7787,(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R (R Z5269 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2185 106),Z6006,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2994,(R Z6846 u98 98),Z2994,Z2994⟩⟩,⟨⟨Z293,Z4467,Z293,Z293⟩,⟨Z1440,Z5497,Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R Z6256 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7120 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4706,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1569 29),Z5620,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z6528 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R Z7376 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z969 84),(R Z5155 u14 14),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1835,Z5738,Z1835,Z1835⟩,⟨(R u56 Z2750 56),Z6674,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3764,(R Z7629 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R Z7814 u64 64),(R u65 Z115 65)⟩,⟨Z1304,Z5301,Z1304,Z1304⟩,⟨Z2224,(R Z6058 u28 28),Z2224,Z2224⟩,⟨Z3032,Z6864,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4522 u39 39) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1475 29),Z5526,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6372,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7165,Z3209,Z3209⟩⟩,⟨⟨Z724,(R Z5072 u14 14),Z724,Z724⟩,⟨(R u80 Z1644 80),Z5650,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2553 113),(R Z6560 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7517 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1030 84),(R Z5191 u14 14),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1867 u98 98),Z5787,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2787,(R Z6730 u64 64),Z2787,Z2787⟩,⟨Z3860,(R (R Z7711 u28 28) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4364,(R Z7848 u64 64),(R u84 Z177 84)⟩,⟨Z1349,Z5434,Z1349,Z1349⟩,⟨(R u12 Z2260 12),Z6106,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3054,Z6956,Z3054,Z3054⟩⟩,⟨⟨Z459,Z4586,Z459,Z459⟩,⟨(R u93 Z1496 93),Z5556,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6416,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3296,Z7266,Z3296,Z3296⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1736 u42 42),Z5674,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2604 113),(R Z6598 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7543,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1088 93),Z5226,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,(R (R Z5826 u39 39) u103 103),Z1966,Z1966⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6771,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3950,(R Z7739 u98 98),Z3950,Z3950⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33459 ok33459)
