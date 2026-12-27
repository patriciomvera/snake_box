import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s23691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814494413422636) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 15369576581) (lf 135252279214136) (lf 15369576581) (lf 15369576581)) (lf 128108474212521)) (node (node (lf 79791760605869319544422404) (lf 7527046280379342618640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 140747891343368) (lf 2751782949) (lf 2751782949)) (lf 15906513101) (lf 7986815033)) (node (node (lf 87420906365067) (lf 138548666662936) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468943) (lf 891803996086911014) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215151126) (lf 3440925)) (node (node (lf 1237015) (lf 9298059819944828796958) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 129751768203276) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12986944728738600517712) (lf 3309929))) (node (node (node (lf 1089541) (lf 1008906378532118582) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 9298059832039456702516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852103) (lf 135254426697816) (lf 48933703852103) (lf 48933703852103)) (lf 130307900154029)) (node (node (lf 110512261177481) (lf 109960827043856) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541129) (lf 140747891376140) (lf 3825541129) (lf 3825541129)) (lf 16040681615) (lf 141304224719085)) (node (node (lf 6420178585566483398790) (lf 94568469331996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369119578441187344) (lf 1107994370387132486) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 53332287348761) (lf 3227943)) (node (node (lf 118207768879239) (lf 9297942731852075089960) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 8707836058382994440206) (lf 12416622761) (lf 12416622761)) (lf 1990885) (lf 3219847))) (node (node (node (lf 1351813) (lf 6198790635077291409424) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 9298122883533751631926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 1153012775078117412) (lf 114912455614601) (lf 114912455614601)) (lf 16040911023)) (node (node (lf 42333143932939) (lf 7895918115857467949080) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 936833944576983060) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15101206729) (lf 3195139)) (node (node (lf 79724123619464) (lf 7896125283639350624284) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 8707529810309797806088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761939) (lf 3359035)) (node (node (lf 31337759301653) (lf 6641611587432091074604) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 114359276273686) (lf 4094074925) (lf 4094074925)) (lf 1908965) (lf 774702703288090648))) (node (node (node (lf 10134610055) (lf 9297861653864642740240) (lf 10134610055) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 9298167937122211463254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679563) (lf 8707836089169320017990) (lf 1679563) (lf 1679563)) (lf 139104664461493)) (node (node (lf 112711552868493) (lf 98966247473176) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 14496784472) (lf 59926403915789) (lf 59926403915789)) (lf 1810649) (lf 3195149)) (node (node (lf 29139004497941) (lf 7527046288075924013086) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 8707610875103090622472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241755165) (lf 3424599)) (node (node (lf 119307280507017) (lf 9298059827641410191404) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 129753378816036) (lf 4228309039) (lf 4228309039)) (lf 7986798663) (lf 10940022812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543273516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 112161863598126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 129755660517446) (lf 1630279) (lf 1630279)) (lf 1049465172316979368)) (node (node (lf 92918464454791) (lf 7379481334988652527632) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825541159) (lf 10403020812) (lf 3825541159) (lf 3825541159)) (lf 15906611405) (lf 7852466233)) (node (node (lf 96216999387271) (lf 8264852999531353325596) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 1071947981182058534) (lf 131403384971431) (lf 131403384971431)) (lf 119311441649815) (lf 3359007)) (node (node (lf 47832447000599) (lf 117658348077086) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9002749775282748817420) (lf 3825655861) (lf 3825655861)) (lf 1585320401457315920) (lf 3244399))) (node (node (node (lf 1409392645) (lf 1135017065582231619) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8265105214304626065460) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 17181769832) (lf 48933166964745) (lf 48933166964745)) (lf 139104127393965)) (node (node (lf 7379454313395251101828) (lf 117657408552976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 738675560569667598) (lf 101716168335525) (lf 101716168335525)) (lf 130855844003982) (lf 1139544861982818492)) (node (node (lf 44531361898509) (lf 95667980976156) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 1071971070926241872) (lf 12282405043) (lf 12282405043)) (lf 6510288969) (lf 3178801)) (node (node (lf 118209782145171) (lf 7896026211044618059816) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 101165002326036) (lf 516157) (lf 516157)) (lf 1990891) (lf 3441021))) (node (node (node (lf 2617319431) (lf 6715299469142098378768) (lf 2617319431) (lf 2617319431)) (node (lf 125905692598437) (lf 112163608428616) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564335817) (lf 9003056033251550101540) (lf 14564335817) (lf 14564335817)) (lf 16577896691)) (node (node (lf 42334217805837) (lf 7379454317788934766616) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 747682760361295894) (lf 3154485291) (lf 3154485291)) (lf 123709085556881) (lf 3350935)) (node (node (lf 114358941237384) (lf 8265105201110486532124) (lf 114358941237384) (lf 114358941237384)) (node (lf 101716973625493) (lf 101164197019656) (lf 101716973625493) (lf 101716973625493)) (lf 1810643) (lf 3350935)) (node (node (lf 31337759285257) (lf 7896017206044386557996) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 17181098006) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 918817891968114712))) (node (node (node (lf 13355901063) (lf 6641539514444890226704) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 698136016694919176) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 8781623070961850581072) (lf 1663115) (lf 1663115)) (lf 2023543)) (node (node (lf 112711552966797) (lf 9297978751853001097240) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 16510050422) (lf 130303739076749) (lf 130303739076749)) (lf 1777813) (lf 3211535)) (node (node (lf 99516071190675) (lf 8264925058224903012382) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 8707800026287440527368) (lf 135802102669491) (lf 135802102669491)) (lf 16980386013) (lf 3539291)) (node (node (lf 119309428007049) (lf 8265105209906579554348) (lf 119309428007049) (lf 119309428007049)) (node (lf 1540280) (lf 101166210285606) (lf 1540280) (lf 1540280)) (lf 16577798375) (lf 10603749406)))) (node (node (node (node (lf 1335429) (lf 918829986595848227) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 123156980039726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 129756331606096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040960235)) (node (node (lf 110512261111943) (lf 7379508356586416799760) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 891797947766325260) (lf 57728185999399) (lf 57728185999399)) (lf 14027415751) (lf 1693418338057388088)) (node (node (lf 11745239183) (lf 8264898035527627112476) (lf 11745239183) (lf 11745239183)) (node (lf 130853629149350) (lf 1071957876786708536) (lf 130853629149350) (lf 130853629149350)) (lf 1108004270019068102) (lf 3178789)) (node (node (lf 84023517546404981246148614) (lf 138549069316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 118756785979406) (lf 31339638497305) (lf 31339638497305)) (lf 123709823844560) (lf 3482023))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 138550545711156) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 135255903092846) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930401964)) (node (node (lf 1006739467) (lf 6715317487938654404632) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 972862741193359374) (lf 128105521160359) (lf 128105521160359)) (lf 53331750395977) (lf 2097390)) (node (node (lf 1140957193) (lf 8264952078723155656732) (lf 1140957193) (lf 1140957193)) (node (lf 16308920467) (lf 1099005862830047336) (lf 16308920467) (lf 16308920467)) (lf 14564384969) (lf 3375413)) (node (node (lf 118209782145159) (lf 109962437656616) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 134150351650836) (lf 1548467) (lf 1548467)) (lf 1876069) (lf 3383707))) (node (node (node (lf 4764852231) (lf 9297843639466133225488) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 123158724870216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564270217) (lf 7969930279830390702118) (lf 14564270217) (lf 14564270217)) (lf 1108019665060905138)) (node (node (lf 95117487743115) (lf 8264916047727113371672) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 1044920335768289302) (lf 15772000427) (lf 15772000427)) (lf 1728659) (lf 3547567)) (node (node (lf 12013707411) (lf 9298167905236374257692) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 127552476479496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3227975)) (node (node (lf 10330428896601853558792) (lf 7527091331768779194412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548445) (lf 7969822184643240591382) (lf 1548445) (lf 1548445)) (lf 1892455) (lf 10201096216))) (node (node (node (lf 40133852209159) (lf 9297870661063897497616) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059360903) (lf 747682759421771784) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052440094493458444) (lf 9003074071839315427408) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16577880279)) (node (node (lf 7527046286980976582794) (lf 7896125281440327368728) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763674252) (lf 972867689868099620) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2007189) (lf 3277077)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 1153049057083326472) (lf 100617327796375) (lf 100617327796375)) (lf 16980353229) (lf 3440993)) (node (node (lf 7969822186296669536392) (lf 138550008840236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2097336) (lf 129753513033766) (lf 2097336) (lf 2097336)) (lf 16040911047) (lf 11275624488)))) (node (node (node (node (lf 1204363) (lf 12080930868) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 9297978767246163886132) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 17181573200) (lf 15503909063) (lf 15503909063)) (lf 1071986469458493610)) (node (node (lf 110511187370117) (lf 7527091316375616405520) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766629) (lf 1062934733606715404) (lf 7046766629) (lf 7046766629)) (lf 14027382927) (lf 14020088513050675347516)) (node (node (lf 96217938911367) (lf 6715389547731715719196) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485265) (lf 972886381565771846) (lf 3154485265) (lf 3154485265)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 87421443301511) (lf 6715398561528040243240) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 17181032462) (lf 12416639157) (lf 12416639157)) (lf 843843) (lf 3424633))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 6789149506826970382372) (lf 15638012103) (lf 15638012103)) (lf 201218077835366)) (node (node (lf 13624270987) (lf 6198817661073102192664) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 1107970730014720014) (lf 128104447385737) (lf 128104447385737)) (lf 1513254010118275088) (lf 2105569)) (node (node (lf 79724190736521) (lf 8264961085922410414108) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 76974940848136) (lf 64325255864357) (lf 64325255864357)) (lf 15101272217) (lf 3359031)) (node (node (lf 7896026202252887867526) (lf 117659019165736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 8707908119275567382548) (lf 1466523) (lf 1466523)) (lf 7315693605) (lf 1008885487811190800))) (node (node (node (lf 9597689991) (lf 6641530507245635469328) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 8707908129171172032550) (lf 128107132035209) (lf 128107132035209)) (lf 16980549875)) (node (node (lf 95117487743109) (lf 8264925054926368129048) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 11141341222) (lf 59926403964941) (lf 59926403964941)) (lf 14564352149) (lf 3227913)) (node (node (lf 1220629) (lf 7527028273677414498334) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8707601867903835865096) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3457357)) (node (node (lf 10330573028832560971784) (lf 7527172396562072010796) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091061) (lf 101166076067876) (lf 16980091061) (lf 16980091061)) (lf 7047274535) (lf 774708756574732316))) (node (node (node (lf 40134926082057) (lf 7895963147455695224848) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 972862740790706184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 8781713156148537688168) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243495) (lf 1098968479434702884) (lf 4228243495) (lf 4228243495)) (lf 48934106488855) (lf 3424537)) (node (node (lf 10537312389) (lf 100066161770526) (lf 10537312389) (lf 10537312389)) (node (lf 828762948696850582) (lf 78074720927756) (lf 828762948696850582) (lf 828762948696850582)) (lf 6510338079) (lf 3162467)) (node (node (lf 253979) (lf 9297969756748374245422) (lf 253979) (lf 253979)) (node (lf 1679561) (lf 114361557975096) (lf 1679561) (lf 1679561)) (lf 15503777959) (lf 783720897659125804))))) (node (node (node (node (node (lf 90117) (lf 918828892922937388) (lf 90117) (lf 90117)) (node (lf 1286173) (lf 9297978763947629002798) (lf 1286173) (lf 1286173)) (node (lf 1876173) (lf 114362497499206) (lf 1876173) (lf 1876173)) (lf 128108541542600)) (node (node (lf 79791760605869320014209030) (lf 94567664025616) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 698136016963354636) (lf 31338833174565) (lf 31338833174565)) (lf 14027432077) (lf 7986683961)) (node (node (lf 96216999387275) (lf 6346391615862070296604) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 936839992360697894) (lf 25841409253391) (lf 25841409253391)) (lf 103367511432038939215052822) (lf 3473693)) (node (node (lf 17044108140563) (lf 7896125284738862252062) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 135249326424076) (lf 1515577) (lf 1515577)) (lf 12986944728738600517712) (lf 3342697))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 87421510402190) (lf 7896125296833490157620) (lf 87421510402190) (lf 87421510402190)) (node (lf 57729796874311) (lf 17181638744) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590605)) (node (node (lf 110512261243017) (lf 9298059812248247402512) (lf 110512261243017) (lf 110512261243017)) (node (lf 7046897705) (lf 698139315632504846) (lf 7046897705) (lf 7046897705)) (lf 16040648847) (lf 1153060609204256988)) (node (node (lf 1187857) (lf 9297933718055750565916) (lf 1187857) (lf 1187857)) (node (lf 167128854757392) (lf 140750777180230) (lf 167128854757392) (lf 167128854757392)) (lf 5973401673) (lf 3260711)) (node (node (lf 118209782161559) (lf 8264952085320225423400) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 1153040261392826382) (lf 12416622745) (lf 12416622745)) (lf 1876131) (lf 3375485))) (node (node (node (lf 1105927) (lf 6346364587667236257808) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 123157516910646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 8560118002699601379364) (lf 128107668906183) (lf 128107668906183)) (lf 16040911023)) (node (node (lf 24740957921293) (lf 86871619387416) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 1044920335634071572) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14027399313) (lf 3219847)) (node (node (lf 936828446616682632) (lf 8265060165114212745244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 82472499068936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1007709) (lf 3391803)) (node (node (lf 48929945346069) (lf 8264925065921484406828) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 118757322850326) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 810731500307120152))) (node (node (node (lf 11208351879) (lf 6198817656675055681552) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 8707908146763358076998) (lf 15772262603) (lf 15772262603)) (lf 16980549813)) (node (node (lf 95118293049477) (lf 7379517368183718068248) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 15570526312) (lf 95119232770189) (lf 95119232770189)) (lf 16443482329) (lf 3244301)) (node (node (lf 29139004465157) (lf 8264916051025648255006) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 9002758780282980319240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369885) (lf 3359067)) (node (node (lf 101715094446217) (lf 8265060173910305767468) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 134151425392676) (lf 4228309023) (lf 4228309023)) (lf 7986798631) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 9298077843139431333934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664485213765386246) (lf 135253218738246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 128108541313192)) (node (node (lf 110510650499207) (lf 7895990169053459496976) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782921) (lf 738675560435449868) (lf 2751782921) (lf 2751782921)) (lf 14832738445) (lf 7047159865)) (node (node (lf 9731956871) (lf 86871887822876) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 1098969578946330662) (lf 131403384971407) (lf 131403384971407)) (lf 135804250415255) (lf 3408159)) (node (node (lf 30238650327059) (lf 9298122870339612098590) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772715033) (lf 8707836057283482812428) (lf 31339772715033) (lf 31339772715033)) (lf 1585320401323098192) (lf 3285391))) (node (node (node (lf 2483134469) (lf 13690830915) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 117659824472116) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 134156257230956) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598604)) (node (node (lf 7379454317793297612932) (lf 123154966773776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 747682759824424974) (lf 92919941079177) (lf 92919941079177)) (lf 130855843971214) (lf 17249001711)) (node (node (lf 1140973577) (lf 9297942725255005323292) (lf 1140973577) (lf 1140973577)) (node (lf 12148170899) (lf 1044953871208480856) (lf 12148170899) (lf 12148170899)) (lf 6510288921) (lf 3211569)) (node (node (lf 100615985488007) (lf 8264961092519480180776) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 114359142055956) (lf 499763) (lf 499763)) (lf 1925283) (lf 3473789))) (node (node (node (lf 4764803079) (lf 7379382255796850196496) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 9298077857433082495048) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077641) (lf 1153049058962374692) (lf 15638077641) (lf 15638077641)) (lf 16577880275)) (node (node (lf 80999653353768227677749252) (lf 8264898033328603856920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7181033515) (lf 891797948437413910) (lf 7181033515) (lf 7181033515)) (lf 1008921229187940496) (lf 3416479)) (node (node (lf 114358941221000) (lf 117658213859356) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702591025317) (lf 108860778528776) (lf 134702591025317) (lf 134702591025317)) (lf 1810635) (lf 3547567)) (node (node (lf 48929945329673) (lf 8264952087519248678956) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107741) (lf 6789149499130388987926) (lf 8389107741) (lf 8389107741)) (lf 2007269) (lf 963853888912908312))) (node (node (node (lf 13356032135) (lf 7379409277394614468624) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 698139315229851656) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1153040265822011472) (lf 1679437) (lf 1679437)) (lf 7986896951)) (node (node (lf 6346382602072256233604) (lf 7896107267041817853976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 747687708499165220) (lf 846771849111306380) (lf 846771849111306380)) (lf 2007261) (lf 3244303)) (node (node (lf 10268876947) (lf 95668115193886) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 8707836055084459556872) (lf 101717107859607) (lf 101717107859607)) (lf 1810637) (lf 3318163)) (node (node (lf 828746454143238280) (lf 117659287601196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17181409464) (lf 114360350015526) (lf 17181409464) (lf 17181409464)) (lf 15638257863) (lf 774711505823563816)))) (node (node (node (node (lf 1138823) (lf 918829986596020270) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 138550143057966) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430052551) (lf 130855843250256) (lf 14430052551) (lf 14430052551)) (lf 15906726091)) (node (node (lf 84122371432581) (lf 7527082309176361648144) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 936833944040112140) (lf 57727112241161) (lf 57727112241161)) (lf 16040730827) (lf 1693417238545760312)) (node (node (lf 96217938911371) (lf 92369446043676) (lf 96217938911371) (lf 96217938911371)) (node (lf 130853629149326) (lf 1098979474550980664) (lf 130853629149326) (lf 130853629149326)) (lf 972895731106496662) (lf 3195173)) (node (node (lf 87421443301523) (lf 6420241649148895789096) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639465) (lf 129751902421006) (lf 3825639465) (lf 3825639465)) (lf 140752589652184) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1135024762163740739) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 135256305746036) (lf 57730333745161) (lf 57730333745161)) (lf 9298226494919463764140)) (node (node (lf 9597722763) (lf 7526974227183351070744) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402121) (lf 1044920335231418382) (lf 128104447402121) (lf 128104447402121)) (lf 44535388905489) (lf 2015470)) (node (node (lf 44531361882121) (lf 98966515908636) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 1108013062084804712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14564384921) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 112161460944936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 135249863294996) (lf 1548459) (lf 1548459)) (lf 7315726437) (lf 774708755769425936))) (node (node (node (lf 2617434119) (lf 5829873768000938803216) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012041) (lf 8707800042780114944038) (lf 15638012041) (lf 15638012041)) (lf 2007157)) (node (node (lf 112709673787531) (lf 94568200896536) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 1071941933532561430) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 3383707)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 129751499767816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1663131) (lf 3293511)) (node (node (lf 10330573011789929414664) (lf 7896026213243641315372) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2072765) (lf 8560117995003019984918) (lf 2072765) (lf 2072765)) (lf 7449944167) (lf 1134996726496591896))) (node (node (node (lf 13745036271621) (lf 6346436645261274316816) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875364007) (lf 828747552714588168) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 8707908156658962727000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880247)) (node (node (lf 7527046286980775231620) (lf 112160387203096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1044925283906158628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1098999269854691476) (lf 3162391)) (node (node (lf 10537345173) (lf 9297969747952281223198) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 8781713103371979554824) (lf 135801968418983) (lf 135801968418983)) (lf 14832738461) (lf 3490145)) (node (node (lf 972878684850667656) (lf 7527082325669036064814) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 130853024677926) (lf 581699) (lf 581699)) (lf 16040911015) (lf 1134999476013858856)))) (node (node (node (node (lf 1335435) (lf 1135006073083625524) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 7527172400960118521908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14430036103) (lf 127557845188696) (lf 14430036103) (lf 14430036103)) (lf 1941613)) (node (node (lf 110512261111941) (lf 100065222246416) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833158153) (lf 1071941932861472780) (lf 31338833158153) (lf 31338833158153)) (lf 16040730767) (lf 14020088513050675216444)) (node (node (lf 10671480967) (lf 7379472334386467536924) (lf 10671480967) (lf 10671480967)) (node (lf 3154452497) (lf 1044943975603830854) (lf 3154452497) (lf 3154452497)) (lf 1777753) (lf 3326245)) (node (node (lf 100615985504407) (lf 7379481348182792060968) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 7969930266636251168782) (lf 101717107974297) (lf 101717107974297)) (lf 106994141370981130044981282) (lf 3449251))) (node (node (node (lf 1155205) (lf 16912449603) (lf 1155205) (lf 1155205)) (node (lf 29140078370853) (lf 9298077847537477845046) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 8560036937906308562980) (lf 13490512009) (lf 13490512009)) (lf 1648378493627318318)) (node (node (lf 7453250302387237781643) (lf 6420178589958019465240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 698140415546802196) (lf 128105521160329) (lf 128105521160329)) (lf 14027432137) (lf 17249050849)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 78074452492296) (lf 64324987297813) (lf 64324987297813)) (lf 14564270233) (lf 3408183)) (node (node (lf 7896026205551489900678) (lf 123156577386536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 1153055654958497812) (lf 1400987) (lf 1400987)) (lf 7852564517) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 6715317483540607893520) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 9298167931624653324364) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906121) (lf 1153049059096592422) (lf 128107668906121) (lf 128107668906121)) (lf 139104664576181)) (node (node (lf 112709673787525) (lf 95667712540696) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020201997) (lf 12349300792) (lf 3020201997) (lf 3020201997)) (lf 2007251) (lf 3293449)) (node (node (lf 15944596496403) (lf 8264898036627138740254) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 9002749773083725561864) (lf 31339772698647) (lf 31339772698647)) (lf 8389402717) (lf 3178833)) (node (node (lf 84122774184073) (lf 7896107278036934131756) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 114360215797796) (lf 12684992669) (lf 12684992669)) (lf 7986864231) (lf 783715955829489692))) (node (node (node (lf 79790579942186610048679940) (lf 92368640737296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 1044920334828765192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480331) (lf 9003074085033454960744) (lf 15906480331) (lf 15906480331)) (lf 1112522164304265398)) (node (node (lf 81604190059559036492267526) (lf 9298122867041077215256) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154436111) (lf 1107975678689460260) (lf 3154436111) (lf 3154436111)) (lf 65426915254295) (lf 3490073)) (node (node (lf 12147990677) (lf 7527172388865490616350) (lf 12147990677) (lf 12147990677)) (node (lf 1107986675685277862) (lf 90169349013516) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6376054815) (lf 3342691)) (node (node (lf 1286299) (lf 7379517380278345973806) (lf 1286299) (lf 1286299)) (node (lf 13758963845) (lf 118759604551736) (lf 13758963845) (lf 13758963845)) (lf 1908841) (lf 810742501865848876))))) (node (node (node (node (node (lf 90119) (lf 963864884028997667) (lf 90119) (lf 90119)) (node (lf 10478020865789331144716) (lf 109962840309806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1679493) (lf 118760544075846) (lf 1679493) (lf 1679493)) (lf 128108541542568)) (node (node (lf 79791760605869320014209028) (lf 9297933711458680799248) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 698139315498287116) (lf 22542605918217) (lf 22542605918217)) (lf 130306960662733) (lf 7852597337)) (node (node (lf 9731956875) (lf 7526983236581629083676) (lf 9731956875) (lf 9731956875)) (node (lf 61026049777679) (lf 972868789379727398) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748167) (lf 3490077)) (node (node (lf 30238650343447) (lf 112160789856286) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 17181016076) (lf 31339772813353) (lf 31339772813353)) (lf 1585320401457348696) (lf 3244397))) (node (node (node (lf 1409359877) (lf 1135007169977540662) (lf 1409359877) (lf 1409359877)) (node (lf 10671571094) (lf 112162266251316) (lf 10671571094) (lf 10671571094)) (node (lf 44535120453641) (lf 129757942218856) (lf 44535120453641) (lf 44535120453641)) (lf 139104127590573)) (node (node (lf 6198790635083801870468) (lf 112159850332176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 698140415144149006) (lf 7046766601) (lf 7046766601)) (lf 130855844004038) (lf 1153060609204125884)) (node (node (lf 9346855575561) (lf 6641611578635998052380) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 972891879123910736) (lf 1466419) (lf 1466419)) (lf 48934106505241) (lf 3309863)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416524441) (lf 8707908115977032499214) (lf 12416524441) (lf 12416524441)) (lf 1925351) (lf 3391869))) (node (node (node (lf 1006706695) (lf 6420151563962208682000) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 9298167919530025418806) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 8707836070477622345764) (lf 119310502125705) (lf 119310502125705)) (lf 1958063)) (node (node (lf 42333143965709) (lf 9297870665461944008728) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936279962452104) (lf 10403102742) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15101206673) (lf 3260675)) (node (node (lf 936828446616682632) (lf 112160655638556) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 90169080578056) (lf 101716973740197) (lf 101716973740197)) (lf 778315) (lf 3440955)) (node (node (lf 31337759301641) (lf 95669054717996) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 129752439291926) (lf 8389107765) (lf 8389107765)) (lf 16443613413) (lf 819738698689306648))) (node (node (node (lf 13355835527) (lf 6346391609265000529936) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 138553498501216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 1153051260267364422) (lf 13758980235) (lf 13758980235)) (lf 16443547829)) (node (node (lf 112710479093893) (lf 8264961083723387158552) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 15838961772) (lf 130303739125925) (lf 130303739125925)) (lf 14832836757) (lf 3293453)) (node (node (lf 10182836929063844724740) (lf 94568603549726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 1153012773199069192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1843421) (lf 3391835)) (node (node (lf 119307280490633) (lf 112161729380396) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228243487) (lf 135250937036836) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 774708756708950046)))) (node (node (node (node (lf 1138821) (lf 810743601377476654) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 117659421818926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736542807803314182) (lf 118761215164496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 128108407095464)) (node (node (lf 92919001325703) (lf 95667175669776) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766631) (lf 747682759690207244) (lf 7046766631) (lf 7046766631)) (lf 15906480269) (lf 1693418338862825528)) (node (node (lf 96217938927759) (lf 9297870667660967264284) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 891813891691561016) (lf 131403384938639) (lf 131403384938639)) (lf 135804116164807) (lf 3440927)) (node (node (lf 30238650327047) (lf 123155906297886) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655849) (lf 91268994875406) (lf 3825655849) (lf 3825655849)) (lf 141302345441489) (lf 3309935))) (node (node (node (lf 2483200005) (lf 1135019264605519939) (lf 2483200005) (lf 2483200005)) (node (lf 352291) (lf 9298122882434240004148) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 135255768875116) (lf 57730333810761) (lf 57730333810761)) (lf 1135037413930598572)) (node (node (lf 7379454317793767399558) (lf 138548129792016) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 891797947900542990) (lf 128104447402149) (lf 128104447402149)) (lf 130855441318030) (lf 17181884654)) (node (node (lf 44531361898505) (lf 7527082315773431414812) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388627) (lf 1071975468972752984) (lf 12282388627) (lf 12282388627)) (lf 5973286937) (lf 3244337)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 118757188632596) (lf 516147) (lf 516147)) (lf 1990819) (lf 3506557))) (node (node (node (lf 1543626759) (lf 7526956208386795044880) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 1153055656032239652) (lf 14027399305) (lf 14027399305)) (lf 16577880243)) (node (node (lf 81000834017446539126980612) (lf 92369177608216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 936833944711200790) (lf 11745468587) (lf 11745468587)) (lf 1761491) (lf 3449251)) (node (node (lf 1543675923) (lf 9298122869240100470812) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 114358336749576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810587) (lf 3162439)) (node (node (lf 48932092846101) (lf 98967589650476) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548469) (lf 1153012774138593302) (lf 1548469) (lf 1548469)) (lf 16443547813) (lf 1008889885857701912))) (node (node (node (lf 7305658333200028598407) (lf 7526983229984559317008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 10402988040) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 8707908152260916215888) (lf 59928820162573) (lf 59928820162573)) (lf 7986798647)) (node (node (lf 7526974222789667537028) (lf 109961363914776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763674276) (lf 828752501791981604) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810581) (lf 3293455)) (node (node (lf 10537312403) (lf 7379508364282998194206) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1153040260990173192) (lf 135802102669479) (lf 135802102669479)) (lf 2072797) (lf 3375457)) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181409464) (lf 118758396592166) (lf 17181409464) (lf 17181409464)) (lf 15638257831) (lf 783718705078321192)))) (node (node (node (node (lf 1204359) (lf 918833285130903604) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 7527091336166825705524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13490512007) (lf 134154378182736) (lf 13490512007) (lf 13490512007)) (lf 15906726059)) (node (node (lf 92918464454789) (lf 98965710602256) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825541157) (lf 972862741059141644) (lf 3825541157) (lf 3825541157)) (lf 14027415695) (lf 1024123)) (node (node (lf 10671480971) (lf 6420241642551826022428) (lf 10671480971) (lf 10671480971)) (node (lf 130853629116558) (lf 140749837656120) (lf 130853629116558) (lf 130853629116558)) (lf 1108004270019068054) (lf 3227941)) (node (node (lf 100615582834835) (lf 8264916056523206393896) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 130851414065166) (lf 3825639449) (lf 3825639449)) (lf 140752589652176) (lf 3375481))) (node (node (node (lf 1122437) (lf 15033172035) (lf 1122437) (lf 1122437)) (node (lf 1400995) (lf 7896125297933001785398) (lf 1400995) (lf 1400995)) (node (lf 14027399367) (lf 17181868148) (lf 14027399367) (lf 14027399367)) (lf 1135037413527748780)) (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (node (lf 101716168319113) (lf 1071941932995690510) (lf 101716168319113) (lf 101716168319113)) (lf 53331750395921) (lf 17249050849)) (node (node (lf 5435957261) (lf 9297969746852769595420) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1099009161364930670) (lf 1482805) (lf 1482805)) (lf 119311441666201) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 9298077839840896450600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 17181081620) (lf 1548443) (lf 1548443)) (lf 7852597349) (lf 774698305241579536))) (node (node (node (lf 4764917767) (lf 6346382602065745772560) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 117661435084876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668971721) (lf 1153035864956862502) (lf 128107668971721) (lf 128107668971721)) (lf 8389566565)) (node (node (lf 95118293049483) (lf 7379481339386699038744) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 140747891458070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1777875) (lf 3178761)) (node (node (lf 14161207443) (lf 6420223629252828135454) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 135249057988616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 120960373571738) (lf 3342663)) (node (node (lf 10330573028832560988180) (lf 8264961094718503436332) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058221) (lf 8707800033984021921814) (lf 12685058221) (lf 12685058221)) (lf 7986815079) (lf 1134990677303123992))) (node (node (node (lf 22541666230281) (lf 6420223621556246741008) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 891797947497889800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601153036) (lf 8781713147352444665944) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577781975)) (node (node (lf 7527046286980976582788) (lf 9298077831044803428376) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877763625100) (lf 1062939682415673380) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1761367) (lf 3375385)) (node (node (lf 10268876933) (lf 7527091324072197799966) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418967) (lf 9003074032256896827400) (lf 135801968418967) (lf 135801968418967)) (lf 16980353181) (lf 3514795)) (node (node (lf 972878684850651272) (lf 8264952088618760306734) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 134151559610406) (lf 614467) (lf 614467)) (lf 16577781959) (lf 783720896249823267)))) (node (node (node (node (lf 1335443) (lf 1135006070465912884) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 7896107282434980642868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575462789254) (lf 129756868477016) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68726792233005)) (node (node (lf 92919001391241) (lf 9297978747454954586128) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 1098963530625744908) (lf 57728185999397) (lf 57728185999397)) (lf 16040681671) (lf 14020088513050138345532)) (node (node (lf 11745222791) (lf 7527046286976412385308) (lf 11745222791) (lf 11745222791)) (node (lf 3020234769) (lf 1071965573368102982) (lf 3020234769) (lf 3020234769)) (lf 53332287348809) (lf 3162407)) (node (node (lf 118208171548823) (lf 8264925063722461151272) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 8707800029585975410702) (lf 12416639145) (lf 12416639145)) (lf 1892581) (lf 3539321))) (node (node (node (lf 11074183301) (lf 5756068777307456864272) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 8265105215404137693238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311039013063) (lf 8707610890496253411364) (lf 119311039013063) (lf 119311039013063)) (lf 1958123)) (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 738675560972320788) (lf 828755251310133384) (lf 828755251310133384)) (lf 15101206733) (lf 3162371)) (node (node (lf 114908697059465) (lf 9297978754052024352796) (lf 114908697059465) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 8707502788712033533960) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1008925627905540248) (lf 3424567)) (node (node (lf 1253401) (lf 9298167911833444024360) (lf 1253401) (lf 1253401)) (node (lf 103366039781530) (lf 91269531746326) (lf 103366039781530) (lf 103366039781530)) (lf 15906709733) (lf 711652308504789016))) (node (node (node (lf 11208302727) (lf 7526974222785304559632) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 138552156323916) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560262142083443769480) (lf 1153055656166457382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443662517)) (node (node (lf 95118293082253) (lf 9297942723055982067736) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234853) (lf 13288824902) (lf 7315234853) (lf 7315234853)) (lf 1728661) (lf 3326217)) (node (node (lf 29139004465171) (lf 92369580261406) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 1153011673687425032) (lf 65424633159703) (lf 65424633159703)) (lf 6510321693) (lf 3244369)) (node (node (lf 101715094462613) (lf 8265042159511796252716) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 118758262374436) (lf 16980091053) (lf 16980091053)) (lf 7449927751) (lf 810737553593761820))) (node (node (node (lf 79791760533807327459983364) (lf 6420241635954756255760) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1071941932593037320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 1153051262549065832) (lf 13758980237) (lf 13758980237)) (lf 7986913385)) (node (node (lf 9961376916589078724614) (lf 123155503644696) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7449468967) (lf 140748495478820) (lf 7449468967) (lf 7449468967)) (lf 65426780905495) (lf 3375389)) (node (node (lf 12147925125) (lf 7896107270340352737310) (lf 12147925125) (lf 12147925125)) (node (lf 1107986675685277846) (lf 114358605185036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1843297) (lf 3178857)) (node (node (lf 1302683) (lf 7527091332868290822190) (lf 1302683) (lf 1302683)) (node (lf 1876169) (lf 127555697705016) (lf 1876169) (lf 1876169)) (lf 7047028777) (lf 810742495423397932))))) (node (node (node (node (node (lf 155659) (lf 11544059948) (lf 155659) (lf 155659)) (node (lf 10478164980977407000588) (lf 9298059828740921819182) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125358017413252) (lf 127556637229126) (lf 125358017413252) (lf 125358017413252)) (lf 1049465172316979368)) (node (node (lf 84122371432583) (lf 6641611572038928285712) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 698140415009931276) (lf 57727112241189) (lf 57727112241189)) (lf 130306155323533) (lf 7852597305)) (node (node (lf 87420906365063) (lf 7895918118056491204636) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 1044926383417786406) (lf 96218744414351) (lf 96218744414351)) (lf 135804250415303) (lf 3522845)) (node (node (lf 47830836387863) (lf 9298077834343338311710) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 7674584201973245181964) (lf 31339772813337) (lf 31339772813337)) (lf 1585320401457348688) (lf 3162479))) (node (node (node (lf 2483101701) (lf 1008916274136809539) (lf 2483101701) (lf 2483101701)) (node (lf 10671571086) (lf 9298077846437966217268) (lf 10671571086) (lf 10671571086)) (node (lf 57730333745223) (lf 135255500439656) (lf 57730333745223) (lf 57730333745223)) (lf 130307497500845)) (node (node (lf 7379382255801213173892) (lf 9298077826646756917264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 10403037198) (lf 57728185999369) (lf 57728185999369)) (lf 114362766901390) (lf 1153060608667254972)) (node (node (lf 1140973581) (lf 8264925057125391384604) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 1044949473161969744) (lf 3691421747) (lf 3691421747)) (lf 5973401625) (lf 3326247)) (node (node (lf 118208171532435) (lf 7527091329569755938856) (lf 118208171532435) (lf 118208171532435)) (node (lf 833265998702641304) (lf 82473304375316) (lf 833265998702641304) (lf 833265998702641304)) (lf 1892515) (lf 3416479))) (node (node (node (lf 1543577607) (lf 6641512492847125954576) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 138550679928886) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 8707908128071660404772) (lf 128106595147913) (lf 128106595147913)) (lf 1990771)) (node (node (lf 42334217707533) (lf 6420223625954293252120) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 738675561106538518) (lf 1400875) (lf 1400875)) (lf 123709085556937) (lf 3293443)) (node (node (lf 114358941237388) (lf 9298077833243826683932) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916265447589) (lf 91268592222216) (lf 103916265447589) (lf 103916265447589)) (lf 104576584825608356753915930) (lf 3522875)) (node (node (lf 48929945346057) (lf 7379508371979579588652) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 135249997512726) (lf 4094009373) (lf 4094009373)) (lf 1941733) (lf 900803493190197272))) (node (node (node (lf 11208417415) (lf 6420178585559972954128) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 698134917183275016) (lf 100617059377319) (lf 100617059377319)) (node (lf 1925323) (lf 8707836094666878156880) (lf 1925323) (lf 1925323)) (lf 1135041812513980596)) (node (node (lf 112711552835717) (lf 100065759117336) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 15973179502) (lf 130304812884133) (lf 130304812884133)) (lf 2007257) (lf 3162383)) (node (node (lf 86321931657363) (lf 7379481342685233922078) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 8707754990291166740488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101305037) (lf 3490139)) (node (node (lf 119309428007061) (lf 9298077842039919706156) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248526521) (lf 17181212708) (lf 17248526521) (lf 17248526521)) (lf 16040927463) (lf 1008893184392585246)))) (node (node (node (node (lf 1204357) (lf 900815593925050414) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 9298122879135705120814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 127557308317776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449976939)) (node (node (lf 110511187370119) (lf 9297942718657935556624) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 828747552983023628) (lf 31338833174537) (lf 31338833174537)) (lf 8707854109071898132620) (lf 1693418338862694456)) (node (node (lf 10671497359) (lf 7527028272577902870556) (lf 10671497359) (lf 10671497359)) (node (lf 96218677297294) (lf 1044936279022436408) (lf 96218677297294) (lf 96218677297294)) (lf 135804116066455) (lf 3522847)) (node (node (lf 47832447049751) (lf 9298167906335885885470) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 114358739402766) (lf 3825655833) (lf 3825655833)) (lf 1153045214430691536) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1008923970718318659) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 123157382692916) (lf 417827) (lf 417827)) (node (lf 48933703852041) (lf 17181802604) (lf 48933703852041) (lf 48933703852041)) (lf 1067481769849749676)) (node (node (lf 7379454317793767399556) (lf 5829873772398985314328) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 936833944174329870) (lf 101716168335497) (lf 101716168335497)) (lf 1712209) (lf 2097398)) (node (node (lf 5435957263) (lf 7896017197248293535772) (lf 5435957263) (lf 5435957263)) (node (lf 16308953267) (lf 1071984265065775208) (lf 16308953267) (lf 16308953267)) (lf 15101272279) (lf 3309873)) (node (node (lf 118209782210711) (lf 7896107275837910876200) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 129752305074196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1089999768121016482) (lf 3539325))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 9298122893429356281928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 8560118003799113007142) (lf 15638143177) (lf 15638143177)) (lf 16309182643)) (node (node (lf 86321394720907) (lf 7379472332187444281368) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 972862741730230294) (lf 11611234443) (lf 11611234443)) (lf 1990867) (lf 3514795)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 118756383326216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728715) (lf 3211591)) (node (node (lf 48932092846089) (lf 9297969755648862617644) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548461) (lf 7674674279463350894614) (lf 1548461) (lf 1548461)) (lf 1876133) (lf 10939990040))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 738675560167014408) (lf 127004935774343) (lf 127004935774343)) (node (lf 59929625468941) (lf 8781713142954398154832) (lf 59929625468941) (lf 59929625468941)) (lf 7986667575)) (node (node (lf 7527046280383705464964) (lf 9298059816646293913624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 891802896575283236) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16443482261) (lf 3195157)) (node (node (lf 86321931657349) (lf 7527082316872943042590) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 8707908112678497615880) (lf 135802102669463) (lf 135802102669463)) (lf 1810589) (lf 3408225)) (node (node (lf 972878684850667668) (lf 9298167914032467279916) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2097340) (lf 127554489745446) (lf 2097340) (lf 2097340)) (lf 16577847527) (lf 810740302842593320)))) (node (node (node (node (lf 1335431) (lf 1008905279020490804) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 135253889826896) (lf 118210990497927) (lf 118210990497927)) (lf 16040943787)) (node (node (lf 110510650499205) (lf 7379517363785671557136) (lf 110510650499205) (lf 110510650499205)) (node (lf 2751766537) (lf 1044920335097200652) (lf 2751766537) (lf 2751766537)) (lf 16040730823) (lf 2072701)) (node (node (lf 11745222795) (lf 6641602571436743295004) (lf 11745222795) (lf 11745222795)) (node (lf 3154485289) (lf 936857584546742342) (lf 3154485289) (lf 3154485289)) (lf 1108004270018969750) (lf 3260709)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 135249460641806) (lf 3825541145) (lf 3825541145)) (lf 843877) (lf 3408249))) (node (node (node (lf 10000375941) (lf 1135030259721961539) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 8265060179407863906358) (lf 1466531) (lf 1466531)) (node (lf 14564270279) (lf 17181884534) (lf 14564270279) (lf 14564270279)) (lf 1957999)) (node (node (lf 11476787339) (lf 9297861658262689251352) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160357) (lf 1098963530759962638) (lf 128105521160357) (lf 128105521160357)) (lf 53331750363153) (lf 2105597)) (node (node (lf 5435957257) (lf 7527091322972686172188) (lf 5435957257) (lf 5435957257)) (node (lf 31339638464533) (lf 1108016360619688046) (lf 31339638464533) (lf 31339638464533)) (lf 15101272265) (lf 3506485)) (node (node (lf 7896026205551489900690) (lf 8265105207707556298792) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 8707800032884510294036) (lf 1466539) (lf 1466539)) (lf 7047258149) (lf 783715955024183312))) (node (node (node (lf 4765048839) (lf 6420169578360718196752) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 9298122895628379537484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 8707836071577133973542) (lf 119311039013001) (lf 119311039013001)) (lf 8389566517)) (node (node (lf 86321394720901) (lf 7895990173451506008088) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 11007123492) (lf 1417261) (lf 1417261)) (lf 16443449555) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 7379454321087469649950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 17180983304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810525) (lf 3391821)) (node (node (lf 10330573028832560988168) (lf 100067101294636) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685058205) (lf 91270471270436) (lf 12685058205) (lf 12685058205)) (lf 7047274567) (lf 756694358065217564))) (node (node (node (lf 40133852274697) (lf 7379454313390888255504) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 936833943771676680) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027432139) (lf 9003074076237361938520) (lf 14027432139) (lf 14027432139)) (lf 16577781943)) (node (node (lf 1171471) (lf 8265105198911463276568) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1071946881670430756) (lf 1433647) (lf 1433647)) (lf 65426915254343) (lf 3408153)) (node (node (lf 12147957909) (lf 8264961087021922041886) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 1153051256106614792) (lf 135801968320663) (lf 135801968320663)) (lf 6510338135) (lf 3539297)) (node (node (lf 237595) (lf 98967723868206) (lf 237595) (lf 237595)) (node (lf 680003) (lf 135251071254566) (lf 680003) (lf 680003)) (lf 16577781927) (lf 783720904101576748)))) (node (node (node (node (lf 729663413244969092) (lf 918834384642531382) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10551960982613777399830) (lf 109963242962996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 130856380121176) (lf 1646665) (lf 1646665)) (lf 13429720636300764741676)) (node (node (lf 110511187435657) (lf 7896107262643771342864) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 1107970729880502284) (lf 57727112224777) (lf 57727112224777)) (lf 13624729743) (lf 114852565098911132447113276)) (node (node (lf 11745353871) (lf 8264916049926136627228) (lf 11745353871) (lf 11745353871)) (node (lf 167128854790184) (lf 1098987171132375110) (lf 167128854790184) (lf 167128854790184)) (lf 6510288983) (lf 3211559)) (node (node (lf 100615582834823) (lf 95668786282536) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 1153035863346249742) (lf 12416639129) (lf 12416639129)) (lf 1925349) (lf 3187075))) (node (node (node (lf 1220741) (lf 5829855753602429288464) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044227608610) (lf 117659958689846) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035271) (lf 9002758795676143108132) (lf 128107132035271) (lf 128107132035271)) (lf 1958119)) (node (node (lf 24740957888523) (lf 7379409281792660979736) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 891797948303196180) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14027432081) (lf 3187075)) (node (node (lf 114908697043081) (lf 109961632350236) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 81372987424776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 778333) (lf 3522871)) (node (node (lf 13745439023113) (lf 138549740404776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 108861718052886) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 774708756306296856))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 8707800060372300988486) (lf 1663051) (lf 1663051)) (lf 16980549861)) (node (node (lf 112710479126669) (lf 7379508360984463310872) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315234829) (lf 13959913552) (lf 7315234829) (lf 7315234829)) (lf 16443400341) (lf 3178765)) (node (node (lf 15944596496389) (lf 7379472335485979164702) (lf 15944596496389) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 7969741112153366380552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8389369933) (lf 3359063)) (node (node (lf 101715094462601) (lf 109962706092076) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 127554355527716) (lf 16980091037) (lf 16980091037)) (lf 7449927719) (lf 1008892084880957468))) (node (node (node (lf 79791760605864921497911300) (lf 6715389541134645952528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 1098963530357309448) (lf 1384489) (lf 1384489)) (lf 14832771277) (lf 7986815065)) (node (node (lf 9961448974183116652550) (lf 9298167903037351002136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7449600047) (lf 828753601303609382) (lf 7449600047) (lf 7449600047)) (lf 103366625961301253300994070) (lf 3391773)) (node (node (lf 6641530511650192507012) (lf 109961766567966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986675685179542) (lf 118756651761676) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 53332555800657) (lf 3211625)) (node (node (lf 1269907) (lf 8264961095818015064110) (lf 1269907) (lf 1269907)) (node (lf 1646725) (lf 129754720993336) (lf 1646725) (lf 1646725)) (lf 13282128667113555558440) (lf 819749701120606252))))))
set_option maxRecDepth 524288 in
private def p23691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37362de80849b971b743a4875508170fcc2054dc9846633520edc1db0155371e1e782ea9b8b10346e1c0ff0dd61d42394c5e90c090c8e13183230e3b1ca438e4dc186f20ec41f44dbf8bda0acc6d9c4531b651bce3cf86f29b7b153c288448b8076122a6d1cda30101362e32683bc832305340c844438bd6110c6c54dbb87e60d7427e8da71b3f367c3a94db98b7a00ec21c848b891a101a23ec48b08fa15526d8c5c11b6136de2ee840c86e70dcc1de4db58b2e34ea13dc23304f536ce2e08608810b18443174083810600040424db18872180a6d7c36d04f536b62f28d3a9b5704440a44da98dfe1c2a6d3c22b0bca0992683c5ed1a0d352e11581c506b6352c0414da585f6098a6d1c6dd0e921d546ab4da1899a14626cfc76b0e493676698877c9b370bf41314d998a66340a6cbc6490b9616ba6cac35d1b092e1e0138023170d13f62f084fd081d1b6e3b586da9b27078402d80aa9b2317d402f841c9b1f00bc09c8d6e9b1b16fc3044d1f8452347a6c2c22b1b091bae3c986ea9b17142420e4d89801e002c0d94d87801606d26c2c5d900a609921abc2bb08b602b21a9c35707620d4a6c1c4130a2133560358cd49b0305cc2b784f2898f131c3184bfb88962ea62e08602837706ec5d481cb17f506ee0e481cf175906de0dd8015036d30d661a8be706762ed26bfc2310072093a31ac461094d18c62b285370b21167e31a859f0c6135f625584a50172048212bc5cf04ad08462b7821089bb13742aa4d7b816603aa6bcc6490ccd35de32485cb0ccd35d608a801e998318dc252414f829e06d210ac1fb0429250e06389428f071d243c142e18b8e3302120c22900560b8412042158ade08526b9c17b06a135c605981209adf02cc077415583fa05542aa4d6d82da358a6b5c23304fb17dc13e4d698a9612926b3c5650b2135961d983ee8e8f0ebc3a587468e7b1e6c39e4d638ade162a6b0c2ed05ea0b3c0764d5f83f608526aec0b301d9356e10081fb01d9356611a82cf003d34ee0258d3a8e9b32141d2817e8d7f1b5435f874d0819355e2f2840d87e610326aac03f09e5354e1f98057081d354619483bc9a9f0ed41dd82ea9a9b08cc2f985ae9a9709946a4cc910da9351e22986029a8b0abc2f9805d04f1350e02c8d1c9a8301fc389c7130f421b5a396c7930e5934fe2ff826319221df2394c79f0e5134f626a85549a770fcc206807f1a731d343cf86d49a6f0b341874d358b5e192c2aa447b8b8a1a84315847b0c591e96227860288f712342e283cf0d5611ec1dd84e707d20bac3d282310082095415b8d229a43179c30247a5879e3482365c7a50d9634ce3b785848f331ea434786cd8d9a1e62698c79f0e9934be6978bef05022f7a697c299051a2f5a696c229048134ae02d80a689af135c2aa4d2980b2017c25346998d2a0f1434c4d278bce180a692c2fb1119348e5748ae10cfe2b8a244c6e30e2911ee23d848909b61552690c34b05d5347e19b85b7005a090a68ec2cd016e048268dcd1b026a049c5c74d1b96f204bc5be40f58cc61a92078c0f1001a03d268cc6790d5d345e0fc83e3030a087a68ac65f0cb216ba689c3c90c3a1a72112c1fd0449344635386110d85343e35c86b09a1b14043b0870c9a1715c435346c38d4a1a9c32485c50b5d02be11880330b9a0d2c15a8254815b02bc00580ac8d83002436186c088f302d423c80ee9a1307643b886f98f361be2683c23306d60ac413d4d058b6e0902681c4cd0a29340626d84eb0aa90c1e05b8307024133fe19783bc99fb15ac2474cfb8bd6107267cc32906f533de1188041003d33d6266855499e715ac2aa46ef8f421bba3c3c79f0f0d2ad655a855499e3173c0208406999f1e84389471b8a1210f420e46c98d921c6a05dc20101751c26667870899df17c42fc83108eef126424b83128da31c3c2c386d10eed339e673870899db09f42f985f70d6533ae119827c99d3054c0d94ce78f621db2672c17902da007a671c2cd0625084e2b7821299c333442c34cdf874a32c2113c1fd023e089a666c1fb1999337632286b099b708cc2fc827c99b30f441f746e38f261b8a66bc3d307dd332e35c8a588f1707ec66546f18f161bc23c2c7930f0933562fc827a8ebf1ec43af4cd38dfe1dba668cc890edd333e3d887a28ec31b343b04cc583f63312666c57319970f4410a4cc9879e32a2382c5730e09331e39a879b0e0133162ba83df0429330e32b83c50d353306308862c997f1cd43cd87a8997b0b341884cbb8bd2180a306c2cd0c4e0924176460b8c1616743064cb985d60ef411c8325067d32de36787ac996b02f430d8ca8996732246524cb1879e0fa2652c3c3194932be1d283e8995b0e8c64140e581ca0852655c235046e0ef2654c2cd05e1329e2328554992f1a5464b4ca58d2a158c32b869a8dff1e9c37f4ca3848a0f54175415582aa0892399c7a70e653286202801e993f056432984f2993b0ca416683d50779326e0fb856304111b4e369875f0a0132661938362992f158c34d4c9583fa066c1124c938e2232463cf871c8ef31afc3bc859a991f053c00f4c8d83fa089a645c4cd09e532263d387a4990f1ec43844c858742320e1e683e88e0b07ec07483db04291b3e367870499030f7c2ba821383f605cc109458b83f6084a051c0a303e916262c5853f0b1131fe30c83bb0aa9) (q (ReplayFast.packedGroup 6 0x18744a94eaf83120d8a381c70308e13ab60868c8c9d5714e4754c5650b253a9e1d283f09d4b1ae466c4ea38a5e164a381c7590e053a863a589cc9d3f1ea4366869288e71eac3ac84729d3b03746af4e9b8dfe1bda74cc5c71d2f0bac74ac2d10c55341601f8d049d270e646414e9192ca03244854e8f84ce0c3a69cc5c304a1103e02484290bca020469c840e9b4b111c6d24e8d808a04ac03d4c8f80c2323a745c5e504c53a2671c81311a813a1e031830c9d0b009c0988d411cd93a0e09880829d03176473fc5b70bfd39f62e186049cf7173c2248df68f4b018c3d24e798072094a73bc337047939d614b85bb067601ec739c7130485395601e8e549ce3173c0208c9c9cdf019c1b5827a9cdb16dc71c4e6b8bae10ac01385b71cc539a60118d3a9ccf0b541de46178c2e0b52718c5b70ba638c471c4377804601141bb4cd585523352732c509086e1e7a731c78300fd1c5e38b8242860b0c147104e61892a155272fc5c1089637da714c0411c5137de01d8df69cbb16ec71c4e29855a38a272dc5c11c85396624f85549b37177c6cd4e5789721d7436c4e55856e170c1a482549ca716fc3014e518bba008c0998d3a88c7118c30c472386520df2378c6f10e45393e2e0844f0c1139362f584391b19392e6a482629c9311543054e478bda1822722c0671c51390e21c84069c8317e413c4e3f8bba012c0118133081a34e403e4e3d884617fa71dc1e11a5538e601582db1a5938de19b82429c6b173412a4e33832e055a718cccf0efe17fa717cd970e2138b670085fe8647013c17d85d9064538ae26881568e2f1c5c37881649c5317b42e18c9d84f609e412a8c9d04a5389e2e782548307060c35e489f913e212c0c3886a9c4b173c129424f8066093a711c03508a602a24d4c38306fe0d6c4d444e586d6336c2728dc89c43176414982628f63179402b82fd0f610c361868e1f8be633aa3d2c30d0f4913b600f81a502411396133811f036d136627284d880ab01542764e1d873e0fa270dc46b0c5538662c287430edd370e0288db70602370a70bc329069938562fb827885a70b4c2d74e13879a0d3a708c553094d383e20484aa9c1b14ac28f88f89c17179c7034e098ae6376a703c5bd0c091a8e2b486a29c0b1d8c37e4e038d5612aa6f5cdeb081938063be8d979a62347a4d7c6111b2d255e46489af030e255a6ffc2fb04c537f601a8dfb8b82101a6fcc329069d37ce2f486089bb70f442c54c39816a03b244bc897031e227a3d3c7a718860a3461c4dbb8b8e37c26d2c05f19f5119623280ba9aaf2bbc2aa48eb8a3e14ac4754d4b809e0bec2ec82629a7f17c420e4d139b3e355a61dc05118751ec63d88d1e9a0b171c2034ced8a9e129a661c0cf003d30ee68f85e505f61ec63aa872704c51e9e151828918751e962f982788f4315942ca40098de200223cfc5f90839136e21d84da8f370a3c6a547938bb234fa3c8c5b31be511ee308847a8ef708cc6764775808a376a3b9c0491b491dae02b8dba89fb0fcc27e4769845234123b3c6951a251d962e087a4841307dc104421b83f2086a110c1f9044103962b980e48d3f1a5434f423f845208fa11ec2290479090e1148242841707dc105420d83ee0832102c1f70409081e0fb8206843f07e410f421d83f20872130c22b04c1103e1f9840e84c708ac131474b8d2a330a34dc6950d3510461f984108d3b1a5434e473f8e961cfa387c74b0e1d1c1e3a587068e8b1dd43a247498eea1dca37dc7750df51b763a486dc8d8f1dac36347538ed61d4a376c76b0dd91b963b586e48eb31e443ac47358f361cd23a1c7a70e851b163d386c48eaf1e9c3ab47638f621d8a39cc7b10e711d763c9875c8dc31e8437046bd8f3e1af22cdc77b0b35151e3b485468ec71d8c2a347458ece151a3a1c7650a8d0ebe3a283ae8d8b1d0c1d740098d8a002235ec6bd00111b1e3638008842307ec1084db780a236da6d3c52f1acd0d5e0f483569aaf015c6d342578462095a6a2c2331a8909062dc82409a3f015c6ab429d853a347a38dc0690e350c1e031830682af07fc0ab42d5846a0b5213cc23304f109de1198276841f07ec107421783f6085a12ac23104a90946118825084a708c41294275846609d2199c2370665093e118824e844707f41114c978796325a287c5f50a1d341e0338d0699b701ac66d4df78906101a275c4cd0a210bd6234855485df0bbc1d982f489b700d42e5840709d6136c6e84d3f851a34fa6fac54b094d122e2e3848a8e4f1d243934df3854617fa6f8c461091d34fe11582fd1a7d37be01a84511b2537b62f786110b5d37ae6ce85fe9bd3153c28c4de784660db42fb82769bcb11842524daf846636ba6eec33502c913b61f98ddc89bb13b426e4de384560c141314265845609921bbc12500fd09f6033823306ee09f26f0c5d7081933561198cd49bbf00940e58080822f045c00f4ddd89f2103a6cdc22b1b3533561b58cd49bb717646d24daf8bee36ba3c1c6dd0f0617fa6ecc7830db9375e32286b29b9f078c6e74dd59a9201ea221c0690885136626c85548a1f01a4287841c9ba7183c31d4dd188c21552373c79f0dcd1e263c987888e3b1c74190478f8bca015c11582fd0f1d0c8e11583229b9f00c4055478f8c1e098c31d87270e921e3a3a0c7b10e820eba6d8c5eb1b613696115828b1b49) (ReplayFast.packedGroup 6 0x125c09882df16360a9412886d70e3e1cac19082f7007e2afc24d8aad1a963a3458081bf039217cc6758acb06d62c32128c55303fe15342a88201199e090467b8d568183001409882df00de01c457a8021076a0eec17885530a9a123c128861f08da2c9c58b8041054a2f6c1148e6d0e221c6436d84a3028a2abc02280c11d19187e2a9854d091e04c416f806f076a0eec178861e8c8f10c42518b1a8c771c6436d8e8284a3154c2a6848f000a04c416f806f15ea0ed41dd82f104a2187e0a5888084a3012c098846d164e01041528e6b17b5030601081fb110221543da846d018200fc35e815b15810016128807115ea00142f387650a9a15446aa4005852e16e471c87150dc604c416f80210c3e03340028e89083e16fc693461f804200fc23682970b7238e438c86db09ce11bc5608b2503963a0c7468429155e128c58b425180e207fc1008cf705be0ed41dd82f10aa61534128846f091e2792237c5e717f509462f3846d17f62f6a038caf500220ed41dd82f10aa615341dc855118fe01c4188846f04fe187c14b82a5054218ec57b8b2f1622170c2f68daf04a118ee2a6855315ea154463f83bb00e20c44237827f0c3e0a5c15282a10c7509462d782510ca118ee00883b90aa2010401f8a8b15e62bb455e85ed0b8236bc17f85af0ca23634726841f08962bbc71f8bda8c3f11bc13f83bb00e20c442a685530aa231fc57a801107723d0c3238299052a29ec53985ed0b8236bc2d786511b1a393422584a488df01c417b8af5004211bc363864705ba16e469687110f0e187c17b860f0c76177401a83bb14ce29d409a877714ed1b1e363803514cd1bce667872a8d8f0b7c190872b199e0904323c041006a29ba30fc03514f911be1dd807106220c4c17b8af500423cfc54c846f0b7234b438887150f0e1cb419083bb05ee04dc0988a9315361ddc307863b0bba2a42237c0210aa615342a88a99151604c4190872b0e5e1b8436d803f157a0bfc03d8005009603346ab846d09322f6a17fc1ff03fa06f40e481bf15da2b1c1b581b280e33cfc0388ad6832300fc55e40719e863cfc038827f14e20a5c14c82790bda29ea038cf4314da064479f8ae70c1e2a642dc82410e2a1e1430f846f08da1cb47a087191e8604c419082ff05fa2b64098822915322bd401083b507760bc42a981fb007e191c56084a519b624840608071083e10e47188b2680e320240fd89210db6277c3cf86f311a6056c03886c68de706f40d1807b008e2b32323c3b507760bc4441814103fa25942618499098a2b744ef89ed0852176e2bc8f2283233d0c1da83bb05e22bd479f8ae7153215342a9855118fe00845458a670b720a5c696871119223d140c88a8d0092366a0c8c60f151616e401082971a5a333c3bf87110de6064454b85ed056233ac5478a8b045200441da83b9007e1704542834d0b5e0cdc32387fd0ef2176c3398a9e8323174c2ff841f085610cc5488a95007e39943cf8cdb150a2a1c27a8359008e06fc0c84f45876a0eec17889969e8700d457a4f418602049c1904f338bda09e257ac1ff040233dc1da83bb05e22a640ff82011e812a6657a8f3315312bd616d82df15e92ad655a830105f62c2255ac5530a9a154455582fd15693cf60ff82011e793d06403801e9e7f07fc1008cf69e7b08c400f480383fe0804401801e9e773ce42298a719e760a0414b8a709e772bac1458a6e9e733ce414c828d15d53ce65798281160d3cde2eb8d3a9e6b07fc10087f7003d3cce16e8a8a8adb0204746804b1506126454843d9830e087207ac56d07b203d2738c5f900d639c2128c34b04a13cc6064820a9e5f08d4119830e9e5b15bc05c85548cc3157475c41ad834e06b400f465b8cb619842d741af835e08920cdc19b044506760ce82249e57157478f4f298aba3c7c66985849e4f157478f8cd30b0d3c962a785149e470884790cce70b0937a66f484ac9e3f0f1c061820a9e3b042c20d84aa9e3702240a44f1987be1a92779c5751de530f65ac8c47052630f278bc17304213c161eb8f0486ff099c1bf4f0b8cf23c2a35ac5690d6a1652781c5691e053c562fb82769e27156c3a54f11897a1642787c5390b251a9e1e986a684270f441094f0d80c609d2760c5691d813c2e0d1837c9e131cd419f4f078d6e0fb205dc46901753c160b8820e9d8705647614f038d761a9a134c26904e20e9a780c5690d763b0277fc3cd07d93bf635c8ebe9df71e6464b4ef58d721652106cef5196e0832751c5651d45358e1e88d6288f311e426c4ef9897e051a77bc3b30762099c18886ab06f533361938389067d037e06f8ccc9deb18742af869e9de70f7c35347678abe1d9a778c269003d3b962348ee49ddf0e741f44eed87b60374107816702de021c04e8d591d9d3b9e06c8ee69dd70b34088864506253ba62f686029dcf034400f4ee5820a02ea771c24505793b8619483509dbf1ad42c94edd830207b276dc3271d953b6612c83609d970f147654ed78e7a1c3276ac27719b618fc2554ed38be609da768c06306253b3e06e820f05e20bac0b78ecd8b920952765c3410e6a1ea434d4ec9879e1adc1f74ec7879e0fba762c4cd0a25331606e8cc49d87194c1a84ec1898a165275fc4c50f413af628f85889d7702f411c82ea9d7305841044eb799121d2a75ac6b907dd3ace0bd858a9d63))) (q (ReplayFast.packedGroup 6 0x154c2a685511aae2bb402589c10562341c6d78ac709fa2bea408c75b0daa34c416d82d7045200140ad871b10aa16f415088111ca23cfc57b8dcd07f70fec4e0cd1f15d50fee2f381ff040208cc00f83fb0c0521ce6e684a490230b6c0ff820119ee2bba3adc2db04522c4c0ad871b10aa1d6c0258049008e2c045778acb1e7a341c01e8b0d157e0a840e480828eb70b6c01182291626056c38d885500fe01f414582a10eb62c045778b0d1a0e395456581bf157d1d6e150828b05b608a4589815b0e36215400281ff040212e43ad8d31081a177467b8aeb15ee20445764855952e29ec5938b1b1626012c212802303fe080467b8af3052e204e6da8e888e37056c38d8ae290230ac470547f98cf20df23facdf30a291c6e002871b087216f42fc86028f6b01fc6a48d9a8e5701246ea8d9a8e371c6c2f5800508721cba38dc22902b60eec0ff83b504022a5c53d8b0702620a2c38d8b2f19ee0bac57982c105b629cc439471b80920a2c09881ff04020bf46cd87210e5a0c8416d8cf715e51b060a0887483cf07fc0fd803d0692079c0bf463b85422c3a114c15b04522b8a317ca8d16122c0454c8aaa845308040ff83b5077608a467b82ea891317b42444229845200122eac5dd1a7512261588604887b08040fe84c3024108a62de84810c5e16945fd41b5891203320c1c02700462a2a0aec2ad0c09056e00283bb03fe0ed4100815d02b633dc175808482b700140ae861102b6107c1dd81ff076a0ee42a882010b8e33dc175818314ce29bc53b82db00560a647368423085a04d438a8a7514f21b8c2f884a31a7e29a40a2850700e21ecc23585af0c6619643284183876a0eec10081ff02b633dc175815d083e07f421982a5086210ac5898b2515262e1c5ed8b1704520b6c73684a31a7e1c4438c8145155e142436d87b510ca02c40228acd03063a320aec1ff040233dc0ae815b040207f40da8a6714fa29bc53b82db053239b409a87150e5a3d041908a6905ee052c09041b583fe080421982a5086210ac5898b2515262e1c5948bdb162e0b6c73687150e321cb436d832105fa2c0c1198e65003e2b3401f80c1158105760ad841f000a0eec1da8f3f05d610f4219842b02ba2a545458a91004e12046828499150a139c57a8a83153a011473a81bd037e2c520aec56d15ce1264152815d15e206d4558415d89320a941da83b90892120401f84e706aa057455e8aa3036b0b6c73686f31e8105761dd8499062604c401182a503f6175416d8aa9016201141808929019227cc0ae816103690576064815d1022204c36045d58262008c15285d50dc2333c33f8aa90162011418080cb0fea1fe44e0815d0d81175609880230dae1cac0608f4106422a947328ab48adb04c401182a50aa615342a88d57163a2c6416d8e6d089200fc38a8719157e139c39686db163e0c84060867d05ee0bf45658b2104fa2c0221ec3b507763cfc175815b000a0ee45338a7d14de0b6c14c8e6d0e2a1cb47a08a69093229d42138a79089200fc53584e714fe0d5419d89cc861b032443e41b58dae01ea0adcf3f02b502162e3808482b7056c53682a50c7606d401181310ada0c3421e885515e110f61da83bb05d607ec24b843d0e3624fc4ef80c9097e29222b6c5d700962bf403f8af10db61e042ff85b509ce2be20dac2a5152a2a2c2db8027036a2a442eb804b1bd506d6152849715361c6c2e981230bfe37642b6415b94da0a9431d8b1302b6175454a415b840207fc67b8a6d162618ec0ad830d15ae06d442a430d854a17ec2a9854d0aa2355c7428e31009201140238b1d16022ab456587a5061a2b4e1b582c490ab0a947428e31008a2cb42518ab0836b0a947368e851c621c6402280470db63a0c0de81b515a6128c55245d596223cfc54585b7004e15b436d87810bfe174c2ea8437153621542838d3e8adb15b403f81bd008e2c560da8a86962307fc1008cf716212c4e09b81311525056e011815a96232a2c5488afd809639aa38dc499087a0eec1dc831315ea21dc4448ab50bf233ac3cf871b0a0e0e741be4af5825604c45414abb8aa61292550c0570f252a6605881271b8529ce2518144910301446e2467f853239b231dc005077607fc1da82010c76299c2e38cf705d629bc14c8e3114fa18443428a7f15021a843164085890202122b6c56d110118ee1528005077607fc1da82010d161a1433f8cf705d6215431d8a9d16262be47428e310092011459a8b0b156e0db41864855854a2a7c57d8e851c62012c0228b371642128c55c463b840207fc67b82a509e2215458a8aa115fa29cc31d8e6c90ab1a8442a4a7383fe07f40de81c703962aec1b781b29103020c7418137152521562e381ff040218b42cf85ab1941202659086ab16451ff63088d4c8f0b130c0a547838b8e1de20dac1ff03fa14240da44498b8e11243bcc481080d1dde025829b039e02023b2c5530bce17ac252472f8b7a180a363c5c1089e391a128c71300f5056e1528f36800b001457240c1808e06fc03d40718162049c066400595ea001401a8a6c800b2a240388af5004204c400280c104a2056c30f849b1565187e02585b3054a10ac2eb8e6282b7012c1f9813105be0084058861f008200fc5798ac304520a5c12087110e2a1c6435e86e30db6032c0ad807a8c3f16cc152842b0bae1e0c1bb42518042) (q (ReplayFast.packedGroup 6 0x2ccc4d78b30810b353c002800b010a10ac1adc35b084a2c9a042cb1b152210c42198b17010a15b21adc42b085211245954349955236dc57b4145817e0254037814110f503ee04a800500de02fc035806501f60b041a4814510f50d26002800b15ca10d43c140fb95ca03ec0f3c435082903ee037800500d60d24161806500d2010c04a835b01f62acc2188aae81f702fc0f3843108662b345498b03164a008c05882fb09d203ec56086d50181079e54b8ad1160e1edc5938023016210bc07d8b2b0daa079c0608ac286b70194034806b008602fc3248a9715a22acc58387b706b5192603285530c9212a2130caaf159a2a4c581863b004602c417d82608c93005c57286110b9217c42d7806500d201ac02180bf0d822aac5528a830bb2008c03f86d50db632443c08d950bfe2ae42da8649156d1b0603580bf0c761b546488d4b15b118ee1bb8a88882b12046784349800a0194035809500de02fc1a487b7156a18ec0328415092e051443b463b956a10c424b845996060bec5574349800a01941dd806b061e025403786c0817f2b9413f80bf10fa1de422c8251000a01ac13f80bf10fa116412880050ef2018c43e8553095a184405f827f077215443bc85f30c7639bc152829716362acc5688af3009604ac2e48251000a2a5c00580230162353412a825306920d2c16b8ac30ca206fc6f382f701fe1ba437586e10db201c403e846b083e33c231dc2a50c7502fe13f855314ea17ac2f380bf1c92129205fca750bda299c13f85bd04a200140058255017e29b438e834b1caa15442a684f28e3b0a2c38e4a7584fe381a128c03904a1299e05f8a7104fe299a539c3bb1bce3b446d74a6b95e22706278868515f1050e01b814290fb02fc536445995ae0a7c57142518b920ba412940bf90fa2b6402e845904a202fa43ec45905122b6a22cc27f10fa07a453584591b5e299c69147f5890e356a22cc87d03be07a413f855108b21e442de84470fea369222cc79114d629bc534827f08b22702534c139000927064e080a888b309fc22c8a6894df1bb47084a6b84fe016402e805f0f22154c70584ac90fb21f44ecc00b138300bc002499380b2384243ec87d0dda09fc4c980ab0f6608cc79d49938aa634a243ec6ed04fe154c2e4825305d234a400247178b760cec38b435b80460ddc058826181f61b520e2c28b05f607141ad8e8d1a920982439cc931a59215601d84831ab51af61dd83b503f6080407680f100720bb22ccc13f005e02a2131c1ff040208cc035801e8457350469640fb84561b9c648826304c203ec2cc818b0d79191e2128646902716cc14985fe902304cc54448018ac60f2c34e47f780d63902292c525030e2b3a3c8cae3051a2b623bcc28b054a2c1a3b2c67f0de71bcc190475b9bb21e4238ec2a115fd103e17e871d1b350026004816482b7071c27c840e812b0014544812702622a9c02c8a6c800b00140ad80950ddb171c01a844d0ef102560ad809504661eca128c0331e7902fe56b829515b502560ad800507760ed410081fd1e7e0bac05f875b04a20c4455d8121012a09fc79c85bd0eca111c30440958246025442a8a88812b025479a4251817e056c79f83b507760bac12886ec8fb7154c2a6855115220b6c6ab475b817e09441da83bb1e7e0bac0ad86ed15b20bf457346ed8aa615342a884a315221f6c6ab40bf876a0eec79f82eb02b61d6c05f86ed0fb70b6c40387b28f6f2acc17d8b068ddb2bac17d8aa8817f2b7c3ad813507760c3c12883b51e7e0bac0fd87b70fee1f6c16d80bf15de2bac554804f01fe1bb43928db115d63ce46a58af28f6f1ecc0ad409590fa02544c947b383fe08043d9475b82b607fc100875b0f6700d400f475b95be0eec1878a8d150604bc17d81470f6d09461da83bb1e7e0bac56f815b000a1d6c4088f39026a07fc1008035003e204c4008ad705b6094405087b29003200442ac2db15ad204e1da83b9084610845798b2b09ce13a416d8b3115860d5419d87fa902300140ad85bd0eca351a3adc4090aa62a34545875b152e114c1fd84a48eb70a04211871b9c023a0236ec3bb040207f409084a3062109460ff82010fd6007a114c409157506461288e7682b708a40c88a770e362c5c02586dd16262a4c0ad88550aa61294253881110062c0c3d2875b04fe204c5ed481184521c6c0ad8855000a107c1fd4803851636b236ec1ff040233dc0c14191832211ac0ad82290e3621540028553077607fc1da820119ee0bac439419183fe08040c886dd19ee29ba3adc2ad0f491b7638d82290aa612941da83bb04720bac002815b04521c6c42a85bd0bce37341fc860287f716f46934191800a056c114871b10aa16f40c8841f084a0fec6938b1c87f7154c660419184522c4c002815b0e3621542de819115220fec13f828b10222a321fdc1ff04020fec67b8a8a87f7012c01382ff9cae01fa0c8c75b03220ed41dd823905d60bfc40183ff13b10bfe1da83bb04720bac1148b1303fe0804202801f02961eca0c8c02304522c4c0ad871b10aa00142a983bb03fe0ed42a6855104023cfc1758d5700960fec1508a71138208cc3aa86dd00fa0bfc0c8801e87f7012c0118b130b7a394403f8af70daa373469883fa94d3154c70584a494cf16f4408c5ed0c091d6e114815b0e36215416d875b0daa34c44088f3f1383) (ReplayFast.packedGroup 6 0x29ba042c41f0109022602a89d9028a02fc0ff82010112023400f8aa704663cbc40782fb15b102364ec81ff0402028400f82331e5e1fb456c82fb154d02261dd855103fa017c045805d00b60224043830f0a26266c4ab826e80ab2764572805502ba001202ac05513b2051405f8ae50aa2017c02e8091011e016402d8513011a02540aec48d1ab502361dd830f03fa21d4420886310f2061c1374055817e05141368005012a01741dd8059061e057402a805f0aa2016c2898ae503fa1edc0c1826f10ee023444f426f95920bec55241838dda1164211842d1631057602f855100b6144c0fe888910ea222c433808d0a4a211202ac26d000a2b941fd805f00a905160ae818300be11140a2426d89162b92130c185158908a605380a903d20afa0c1c02114da060c572808513261bb4572418388a205760108a6c828b2b94042c48b000901562a98059095900865728021010a107c1fd805515762b940a2826d004103f603286dc80ab021420f8ae500aa0082042cae5004216f40ae80850bd603f20aec15d010b021456e415d82ba00846dc8ae482bb08a405f8145010a001404a818302ba010c00b8ae5004216f4548802300fe1b546488e1100c62c046cd8b1d0c22179c315826f0b5d08a605f8145010a001404a818302ba2b9401085bd1c85060e0218b1704c601a4032826082bb11ac0108db1000a010c04a8085017e2a4401182fe810b0084042815d0046009454284e9152a060c72a8a8f09e21a2454e408582ba009c56b8ae5028a07ec100808482bb05140108ae504da08a40ae8ae5004216f43088277091a18aa13bc14502ba2b9413b804b017e048c03f86d7199e07ec1008d3b0b2e0d2424680f286932b9405f82d705d234b456b427783f60804076862901d509be308856c82bb0014572802108120d6c0ae826f00c2018c02580bf012a01fc36a8d310096200c2058ac909f2113c582426f800a005c2de85e70c2216bc2a984a7097618ec315415d809602fc04a807f0daa34c46488ae5004216f413782770bda34ec2cb85dd15363a240ae834886b72b9401083fb009602fc04a807f0daa32442de826f1dd209de204862f156a3a2a137c04b012a01fc36a8c91000a018c5738d9b15b109b62258782828b002c01d800481fb10fc30140558bd61cba010cae500aa008420f848a8043008457140fb825601fa010c05500760154572848d01fa098c0108055017e07ec10080f31ab60b5c09180fb0ed21c6436d807f00922b6207dcd5b02462b9410081fb01e60ba416b8263017e2bac024840f00fe2bdc36a8c910eea03ea010c0fd00aa2b940fd82010042009c012848d091603cc21b82e915e2270455e40fb894603ea07ec05500de2b9407e8021004e00940a284af091a07ec10080f305d22af424584e908b9051657281fb0402123407982e917b62af42248a6a81fb2b940fd8201007603f4091848d01d903f60a2803b01fa02fc57281fb04022c5c24387f5027603cc55682d705d20114577807f0e261da20a2c03b017e04dc0a286d700fe012c56e4145999e04dc257806f017e2b942a981fb0a9a1544100848d091603cc22e84e705ae0ba43b48d5715f2012c2eb85b500fe376471e40fd817e3cda07dc1fb04022aa4042c48d05d203ca02ac0bf15ca001404a800b008603ec07e806300c20514042826d04de2a345808ac91612008c2eb8e5100fe2c0c36a8d3100aa1124582426f817e001407e8063028a2b9407d808504da09bc011802515222a6c5428aa10b6a13c454e426f800a010c04a80bf00fe1b546488e2105fa02fc2ec80951a762c72136c0050086025454b8b07165e008c3da4085800a002c042826d06b62c6a136c42b09f9051607e849b000a03f403180fb012a09b40a28b1b152e2c1c0118802828b03ec07e826d000a01840218095017e051439286db0ea601fc011802515222a1c54284e90bae015454a4145817e03ec07e826d15ca1844002806100c6010c00b8095076a153413785d71a76103401187510b8e2a4c0a2875d0bde1aac3618e1b097109be05f80fb01fa0014030806316022b2c6ca880884db191c593842b162d051654b8a87151a2a7c215876a81fb03ec0028043012a02fc57281450b9210d458d8aad152202c401184fd06ee1b5c36a86e119221b9c6a58b0100ce2b2c07e80ff05ee0c0458e86110be6353413b826d0c22010c2a98551094e18ec137862b0a3212fc25d88968c77184400b856d876a15342b686ab0d8515b61dc85510ca21a84357427795ca172400286111a9a17cc00b800b012a0ee42a8825504a609dc16b80cd08d619cc315865b0ca113f62188b17083e105221ac0050086025405f84350856175c73485d7085602fc54186bf0c7510d600280430016025405f8ae5152e2acc011835b00fe1b54648843515a2019c58385e50ee510d65728ab3152e0014005835b15322cbc3088095008602fc011807f0daa1b9c69880b1028a172407d801700de0ed42a6818109fa01b459985f31a9a1aac361826f8c22154c31584a7097619cc33884bf112e03f20a2c0fb000a010c04a80bf15ca060c042807f0dae333c0a28b1b0fb61da45774145828a025405f818315ca03ec0428f37000a01bc160826f00ce025402180bf03062b9407d808500fe1b54698801715e62a5c5598ad11d122a6427e85bb165e)))) (q (q (ReplayFast.packedGroup 6 0xb3455e484187c621025fec65715ed2af64ab8abc97af0d6c65a869c947b022451e4b998082389a5c3c7010e6a0cf25b8c18f0af60d8c76b821e966f16fc3334b35998e0d02599c7ad0d9e1daa598c00f002a0292593c5631d952bbe2b183cb15de0d6a57fcaff17f900e601c803706992b165628b2719052cbe35b8cdc965b12b420984ca8c27184c2564b2b8026002c077425384a600cc1a64b2787422c9a3cecd891a5514062a085008a1f12a456884bb0a1d00261e58c9b00120d6a2d4c413155116962d485a50cf51cfe39f879c965317dc33d41ab8d5606aa58dc46719e90dee1eb887902f62c6a129c34d0b9a094a05dc117061e02ec77841ab86120dea0d2c1ab034a007a321c64300ce0c3a53fca6515ee253a4f7c9ef123e29fc1ad4b23964626f2593c9bb13c70c744f646438c860c4a4a1c56b19e9185e4a1891f018a278a05bc0b70c2d250e0618942964b1bfc78f4b2395ee2442590c66f1d5d2c7e3868b1d8df207523fcc3e501f22a1410d89e903021fe258dc5cd1cf20d322e6c34d0b9a0d4258cc2d90d892c5e15f82c500ba33aa58ac61d185d249e18c8926960f2c1c5084b1380c206ca588c08913d12c3e01d8d7a961b35c40058d7a872f0e5c0eb4b09812a0222583c31913d92bde53f880e95df1c1c577429185222bdc5a445e98bce17a21bbc57b06ed2c1674d81d8960735c40058d5c9603104c2894aff850e2fa2321c64304f60c3a57ec6b10d5e18f443a4afb818a081a57cc3cb04dd2bde152828b189d2bd61e58c9a958b2b14658839907422bd416689578c8a375c2fb895695eb2af45624af396ca0a345b84af1882e3b12577c7af0d3d2b2e112806119192b165088ac507422b2a576c02f01492bae08d822295c7152c2564adb8e16087a568c46109592b3e69086050bd317a43594acd9a3a35c41784acb863626ea564c41309492b1e01780a6958b0f541f44ac380b202a4153c00d02410a3e6c4805b01490a0e141829b051e2f5a141cb4705062d12148c2a705220a3c5a842a797de0a9c5a345a18bd219ec2d0860495831ce437e4ab584b62ad254ec225153a323255fc05b03712a361e58a8c957b191465e4abb80c23472356ced31e2a1ab255cc313061e17cc02e827a956b0e345f44ab380ba35aa558c05d1c3d204e2b98812955f06141b148798ade21e2556c55f08da1a72555c0671bd12aa66768512954b0edc1aa4aa38cf21aca550c49b17312a7e12282ee953b064c08d464b93d215ec32549938826264c289461988ce18f430c495b92b6267254dc41309552a5e11b89ae952b32dc1ad411f8c8a047a546cc890dfe0f542b1844506b61a741db80bd15192a4e16883bc86cb186c1b24a9180b202a2547c11b1919266e074899a951b186c178411b823635d24adc95b150a26da545c533099a3602544c5630d392a1e1f28220822f047408b41198a3607ca089c11902252a1607c83e510cd2a0e7868ed494ff32dc64b4a37927209bc51b4a7d80ce09e253cc181030529de1db831094eb0f5c6b94a6f82ee0d4a535c1ad044929a63bd80631919299e0c481d493b302f41ad464b93aa27a4325896285a70edc1d983bb05a50d3e1db83b3069d044e089801e938308940aa81b8823f047c67149af8656007a4cdc573042d21d633b88749327153c25249578622255c189464b831e087a286c6b30aaa17d4325850d0cf523ae2c588eb1abd0b4e65582d30779255e031827a91d700dc077489f8b42167433d480990120d5244bc0670ef5222e02c82229113017413a42d5816e0b5243ec24b05dd0d161a283bc90f305ec10b42f3868a0bca43ac6730b5d11662b7845888c70b4423148678af60882431c4bb1be121160c081ee8d830f5c3604841831e15ec10f481387aa05ec0748216901f158c78f4809876e0bca3fac24505891fb616682ec8fb710d477647b7805a39d22a9c19d0aa51cae145872a838b01240e247b58bb2204a3cfc1fb1e591dde21487768f370a647424323851a0c8a3c1c5d71c791de61568e448eeb01243cd408d84c6023202ac5bb00a91dce0848f1a87b315ec1ec40c1804a03023b5c3c31d711d760168e768e5f0a7c57e430580920c1238ec52911d51b9e0278dfe89fb0f1c27e435b87960d6a1a4c5670691051602f81448dbb0f4c78346c387b63a72360c56f1d651afe2b48ede8cb701a47324651851a352a324c5dd0602374a072c1fb01c9191e0208e248c770f4c781462f8aea3c62314c4531bf91666035879e84af010412b456d8d6237b435745538d621abc64a85ef0cf51496320826b197913f62b08f30897315741e1852b0b0a334c330448799e2122c17544598b16357c0598ce4888f05e410b44458796158c37f8c8904123b0c64b444184ce0de221fc461097a12a2137c56104dd10d606e8f0487f715dc2ae8584875b159c25e858e86ef343410f4009816200a400443678af6061c10f410f821e32321b2c3b707620914176435b8ac6082a1a4c461097a123a19dc0631ad509b613684a885ff18a468542778da20882137c0c5041509b66b880650949090e2e287fc83070d9c1d6836482bb012471041458882166205fcda5088e02246fe408d8b8210e4721806b19f602262b5846119e9015619d82428043008402a8a6c810b0e9415e405580aa021402c8a68810b2b94044808500be) (q (ReplayFast.packedGroup 6 0x87201cc03901e5036e06d801e86570cac7194b1d8af23c8410e4b17806a101a589c6751bad2c1e095812f1699138e2ad855d0ab2251a090c063160d0036006800b0241135e27184d6962300cc6974b0984660af2583ce150d652afe2bc8ce0826704ac0938b38825304cc0948b7d024a2d32094c129025a2ce2557c05f006602a2552cce7043d04ce5c78b7902662cea547c5791e42087a544c0c7018624121a3c8750d650d161a38344919314ac29488c894ef142c1124a6794ce2df40988b4c94cf04d409b8b388b87170c2df8d6105de0bb401b8aa494b7156c2ac8986935f32ac4d783bc948b0c0417d8bf2947b15e42c347638af21d8a51bc5fd0d2527fe1f285da93eb153c25649e38a561a42181c3e503f20c0a4eec3e506cd110666e8a11088226ec18b8ec713d91406280874a807b0bc401e8ecc93970e9c1f849c380ce144a220ccd908820e0c1f84441888228ba4d1c3cb0dfe32241ad8a89017a299a220c9c3021e3a9c3578cdd0cd21102339c527030e2c7c1b34441929e263447e8a1107ca110452183270d321cec37f87330ce60f4c4d1444191fa34642208a5f07a60d9c6d48672938702ec45549bd8cae2c9a4d5c56f0d85268e1e181610ed60d042ab86530d490c0e64387390e82086c181835e8177336405d469f87c61a7a4cec38f03ad0c1e1838372933702043898d2c86670e741d08332854f016415380a6931f019c6754977802a2c4a4b4c5bd057d054e1ba815281773b1c05d496396622afa4adc0330149006629a8b00802b006400a812092a3125c358415382a624e6326833292630f8c5b840bb93c602ea493c3a11dfd24461ed899a921306144ee44478ade0f6c071844690c715ac43148e5937608ec4f648cb8ade33d239ecb2b158d1a7e386873d0d330c9c1c38aae8ae70f1434f43dd8b3a172458b4155965a12a2072c1fb195615cc072846102aa2a3a17fc3dd05fd14961238a7685a729fc31e86b28177232c59782d31196239405d8abd05a6232c47280bb122226f42b18ac5124e268a05dc3cf158a1fe405d893112a224e44848657064e0e241f1895b078a1cc43d1833f13961a6205dcac5145e1fe41e782cd078602ec2928a4514b6263c193838904de0f8c37e895b8e72375c32286691db232f2292c3c30cae32943d686cf146e0d6c05e8095071225a205dc95b01760e2452240bb8c1a14941668ca50f5a1b3c1ad80bd012a32a41758cab0c42091c05d85ae92b729941668657194a1eb4367835b017a02544b448e585a6047c465c2d31d92232a46cc38706c5232e46c88cb12c626f44ce8ac51346244447282d29197258c46c89bd158a268c4888ca50ac62b144d187ad0d9e1dac4ad88ca92c723644ce896313560f8456289a313560c9c48889bd0ac608940c086570712329476587a302c21ce44658363033a19bc4db496391b224444de8563158a268c64a896291b30b4c58388d9129d25a61e28cb905e21cd430d87a90d3123665328c7f07961a5446c81f7079e23944b489ff0cae329419383e307121e8c3d487ad0e821cd436782c713e923961e5869503ee0f3c627835b017a025432b8ca50f461ea4643873512ee239451b497787c20c9c1c48741058e32e2472c977150a28f246cca65158a28bc2b183cf195e23641e78caf03fa270c4724a678c360bba4e1c3cf195e02f44e187010e6a2c2247fc52714cd236646c8b11198e1daa472cb35163a0b1c2b18695078607dc62788e50ed60f8419387470f5e23fa58ec56307860bac1de8239064a2c7432b88ff197e32e258ec3c302c22e1c3b54b11966a0f0c46c8b2313fd2c2659a83c314862c8c47e4b078ff20b4a53fc5af10ea18fc3594a7781ce0baa47fcca511fd193e32784d3066527d61ad8ebb067d27be193833e817702ec198c3310779275600c80ec9397186c11c87ec8ce70f0c532867311f9270e1e1835b040a058447f48e58786291433988e4932b08c411982be924f249c1cf89639666232a493ccb105a5234601780ec8ff30f3c777467382c2326a325c5631665185e33c8dd6875f3c241d742d385a61adc66e8b0688830e741f542d385a629920d5c2671d1e0c541db81aa85a7253c49388d112c60b4c4ea8ac513960f8c65986570e1627bc32580bd1612185a169c927132a1fe456289cb0cae27bc169861686ff08740c0837f08821aac53b42d384ce375c32286770ce60c4420182d28ff3249c4e18995073a23444b18ac51396195c65989ef0e16185c3fc8a8507722c424eec3e30e72321c1af821b04b203dc187430b963a1c0205bc30b016d23464688a64923f0e741f848d191a2253c48f8927901e1c1c3d78ca518fd247e562891f1396158c3a587ad0d9e325461748d1932a277449388d093bb089c56289dd063227d24eec65714fd234656289cb13aa0c9c48f85630cae0e24468819d13d219bc77d8ecb0a36148c0ac80a313b92cd61ca838911c9249e63f822707060e941ce88d1124e2ff4468cac5123e27544e588d1078630bc0b083270cae2cd2591c3270cae05841a04995964626524adcac5134632943d18c8712b633de0d186791b3133962e1825499831e8c6524cb58e0e1ebc3a54c7f958a28ba627c7070f5e3292599cb33194930be2b18c2e964726f456289a30cae2c8a5ebc3cb0ac61bfc6448bd6985f1dac40788d0957b) (ReplayFast.packedGroup 6 0x23662d585a30462236273bc5ab0b4605843168bae8ae70f441e683bf0fae1fbc3f985631cee1c1c3d786570ae539de3f985630b56168c118820b11b318b446c4085846608c40424e758b5639342d6823117022ffc5f088d9166e1fec19c8c2a9ab7004400b801b03f603ac0024ce39032195c41c4b63852e0a045b14ca98ace39d264cc4c10b1d202e3fd865710152efe3fd87bf02c21f62564c7ef0cae1fca46cc2df05b62f823fec32711b10cbe166831303f60f6c1de832d065e1ff406a80e3003d239e6ad88829047004c00580ec8f170c2c57a4479831e0e2433783e31931116625f8df087bf061c2908a8e83a70434111412d896e348a01bc2130ade00da074c64519c500de4738cd9195225e47528a430af200dc44d80df0d8628e44eb85590a5616143b78c890ece1adc5234037995225e44738ea5148615e41e8858b02b21e2c01b81fb024603a451f81b707be14840c38585151e2c745e1877107ca03dc37c8a0103a619140968ce308f22f02074cea514861e2c22c84af096a12dc51c8a3308c203a456489d70c8a0c64500445991ce3a9452183d10b160564691852b0ee21be43608a17072a11640ec85311ced11663608a170ee21be41e888230a560e540ec81d500de06045df845900ca3b1273cc5210b0939de03b8a329ceb12f42ca4ca987a2208c32ccc8d15961162317c6750ce216ba311c52107f515b62bc8a8687bf156451c855b148e155c2ae893b07be188c41186b70c5e3bcc32c856c8ffb0b341878ca90ffa0baa287c4610a1d39b624b85109cd71ae43574e69821e25e258fcb1f043d327e37f8c8915ea327c34d4e65813a07d22f7c6af0bde1ac2439c63f0c7a16ba173c027050a0124439826485cb0b9417383bc9a930a2c6cd4d1185be0332647c0b3006e323a2f7c5ef1a2118ce0278d9a8487090c30886590c6503ee02280fa810306fc04041258ca235247464023808a008c0924aa58af22a942c14d6f827635ba548c13d1521395e01a805f0876107404484069a7704b469d4081804e011c0404e519462273430e8a249c9b16f43164be997d20152725c5d71cfd08ae212822a99870abc1874be997d21c42440c12701b51d9608e841c841b3cfc17641438796032410640db85320b6c3b240d381a6036a06bc0d71985033e0a1801f019e05fa3fec5c90ff9000e44080031a75361e0078d86968f2d1c5a8828b17dd2d1e152828d168d066e086819a9c8b0e6467c4e438a562f62720c0dd05d538fe1cc86dc964b0e643914aff964a1dba3d3c7a7052a2bfa71ec111062938e60f481df0a2d38ce35b86b09c6314ac2c24e2787a238720f2c1e50b15312e625828d18812f665ec866099af1adc66b4e25874a3852710c3cf1d69387e04f8148840f056405e82069c370f1c16f820a9c2b0f441f44e0b9d6e1dba62ecc4d05023172700c16103a937fe15c86089bfb17ec3494df38d6e11026f6c6b701e9085e1ef82169bab0f346ea4deb864e0e24337893096b730fc1458b5a9bb3027c0fa4dd586520e641a84bd999a61622141c28317b1374e2b38f109ae716e46b94aef85b62bba59dc57907c62cea63fcc7f09f91c0e3818af89b9b08b411786c49b970f346e2c32907321112381c0c50e05370e1e683ee9b730f2c6dbc6ff19122ab41ad4a95952a20024cdc5b913351856308861506250496092807a9b6b0114096843100fd08ae025802704552efe5a7812b172113ee2fe895c89f313e45df84fb181513e627c84f7178d1a0e60b868317f136be67880e10c8d36b62db82990f051dd62f28425026e1dd2686c9bb0bfa29422b4c5691a19098e02082631ce1103e024828b081d36960f480aa82bb0bf40ae4d95851604c40248e4b1a9536360288de09b03012c01281c90101181e2f386069af7372c0404d478ea63782689cd131a8d34361e98d0c9aeb017415780a89ae70b74696403380ba00cc15580a89917172c6454d5b915a18744524d578bce17cc16041438062050a6aac49119e9354e2bc855b04ed353e0c28d17070e2c7a679c46119e5266e16e82971335076e02d803103b501c637380710dc61c826a6c059014d352e024828b00fd351e2f28d5297d334c42084bd997b22fa41428b4891cb23945174d4187a20852524ca49114212c44524a49896e12d45244d299362233403b887a9a4714ac2c44d1f830a0f8c5474d0d8d761a92645c5650a5e322a404c3d5048a2022179c3d5076e0bca685caf51b52087a682c3d30d760fba673c3cf1c39044e64682250326044a354c55d10bd197e0fe80888c47188c32f86a899c31adc68c4cc78aee147c2c24cbf8786082257dc0631e651dde2b08afa8b7f009c3bb4055805a0152244c5bf091119861e1866099730eec010861b076a0bc2659c3db1d9d26a60c089a889db0184276433183fe0cc2627c509189d32be1e4869a86570f1c10540f38026002c079416982d20caa64dc0f913fd31fe65b8766829f019c0a74a8781f22a1a627c06908392de6009800b01d52cee5528586826704cc59d813116f130be01d8406960f2c1c59d8137171d152e2a7854b09e52ce61188b3890f30f5c43c4bf38a5214ac4254b8780f2075a5bec1fd1aa12dc6222876e967308d41764b359d8a09f42884b3187ca2a3a195c4d106552cb616682ea961308c45844b27818a240a591c5790da2))) (q (q (ReplayFast.packedGroup 6 0xb7411541cf839e072461084e9176508a60298c0081b7300434580cd9842139c029c687186500ae26a8e58800f2ba40038c0b00562d5405f8c2704ca2e5c2518c3105fa014c091813901b62e0a029c02b16aa001c6058265172e128c61880cd182e2ba405f8c27006a10ec02f823904b208a4029842d184109960158b55000e302c57480bf184e033460b843b05020bec3288881025e1c845c1872d09160c8416e8c2c819b00ac5aa800718162ba405f8c270502125c3768c31185a0bf416e80cd172e1944390872d063d08fe2518c0a827f128c61840cd800e1264605402b8092001c60582810056309c2ec80cd1b36194461884a3172d0336013871f1922333c15f867f1ae6107c5c1848b185900ae0038db11815001e14080570e3608fc0038b55084a10a460b8c211cbe2e0c2378c311b361c7c66784e71cba30ca003c23f083e1c6c2f28057050200d4314846b0056048c09f8c170842308427384e918662ecc01680550e221c5464886e30dce09945cb813900b22e0c16d80cd000e1c5c0de80ab05760e3c600402b8e3608fc20f8035050200ac60b8421184238ec1ab84e709d22f1c6008c33176600b40a681c10e2d00ae38d862908d6179402b828104721bb472f8c2d170608c4120802b00e21c445cb8c911b36126c618423f900e08fc5aa4807804e203460b8807170604c4401480d804e202e09b8802900f397c38dcc270e36309c2f282810472096420f842b0846109c5aa8c17184204fc4038035045219fc02c8711172e32443734807984e08e412c8b830e36107c215842716aa308409f802f090608a44118b2b0ade0f6c274858a857f16dc15f471b8b6e17941408e2c857f1df42ff423f850208fc38d8c26847f0a0461d8b9700b20afc5c18d9702721c44229848b1c4630b415d85b91ae60b74600802d047e2ecc19c87b189e230ca15fc2810f6230c42298e2f0bce39747298c32827f1794140813f027a2e0c5cb82db00561b9c038871f08d6333c3148769184d014e02f823904b22ba405f843b184e02a405385b70f260afc0ef8053178d13962e98233026e10c42ea8e630bfe302c0238781178e1b6c6478083176606f40e584e50a1230823ffc68718011fee3458c00899f133c67947f383f6133423e47998ab6195c3cc874a88ff101c23bc47f08ee34f21a5c34b1c6906e6007800b03711fc62c684550a791fbe3308cd30c4510d621a8cb2828715840a1401b8aca006a3f5c0491a9113ae29784ea8fcb108c6c647e1806e24ea231c62108c51f7656589c08fb309644d443dd8b7a0f723ebc38f16411f4e1c788fe8d330f8c34c47cf897e0224708820103fe106c65047bf88c212fc25447a787a617ba3a6c4b713611a0666b85ac8ccf13342988b008bdf1adc2f7460983f602222d6c55b137d004600883cf1672186c0108caa8b57158c65a835a8b4f0f6c72045a3831e2f220dac02b036a34b22b9ca45172a0bf45c643fb85020a6462d430f878609ba141c68117f1098628e83fa846f334466342358a3e2a3a118c2df05ba2dea10bc5791a2d078e293866f0d1d03ae2bc852b0ab61612050c0c3040902162ba8216803b135423e401b8a6e326200bc58519a60caa008c011046a08dc1e983bd100e007401040118b4616b404280a104c20f341e883e70022199c0f18ce30f9e2eec40c81610fc1004604280a104c20f441e680170ae6169c1198231074a00445648db31a5d00462d185ad0cce169c008823100360a0c075809f0c121fc440c823b0b55098600b8573046a08dc1de801d84620b7456b4017814208d400b801d046e0c3c1d18e93079a1efc3ff83bd03fa1f940d98260861f028404285a30466004411a80170b5a08dc3a683bd000a356c3338139061e3cd44058b0b05f62ada3a6c5a30b5a0f441f386671016078c3a687eb074a1f720f1c011003a078c0bf474d846608c462e40a1900e0fa4050823104661e9c13f85a70b461812050c0850ae6168c2d68231077e0f341e8883901421f5c3f785630cce2b2465287d9050502862d68995166e169c2d180110462006c671860305060284075428385be0b745c440858ae60a0c3fd83f107a20f34042874d0b4608cc2d682310cce1f4c3f582dd18991d36119823110162b2416e8b5d05163102042c5a3002200742d68231010a1d3433387f310160b745f347f3846231343f98bba8ff70a0c1f747f385ba2efa141c573046a08dc14183bd05060fa4118823314e207ec2d18011003a16b456b82dd0fd63214042874d1016199c3eecbbf17610a0e1f387dd046208cc14147dd87ce2c243f847d9817a1eb4367820a8fa72d8c5ad4573804215cc65545ab846608c4624828d187d15ce2b9827f0b4e168c11982310c0a34ba2b9c3d1079a168c2d682310ae616ac3eb87ef0fe61fac33386570fb116ae1e883cd0b46004400e85ad0b560f9c3a687d30cce1f722d5c5ab0466004411a85ad0462006c4ca8e75166e3934075813917fe2f845f88c2b061e2e4c19c82fb10191f4e1e883cd002200741f3874d0fa6206c3fd88d915291f665778be28fa7168c2d68667046230d22b9c3d1079a08cc008801d046215cc3fd87eb0fb20af4042874d1cee1efa2b9c3d1079a168c1198011003a16b41188573057a02141f3874d0cce1f7446c87d28fbb08c461a87dc8fa72a543e98e771035) (ReplayFast.packedGroup 6 0x300401d848d1ade090c60b84e5186100ce5aa8c27053200cc0288c0a80672d54613829900a6128c019406b96aa001c5fb8c27053200b411c8d730e32333c36d877f00a2302c0298e7f0102174c5e38c310f4a2b4c74340538862126460b40518856392a001c00717ee309c14c803500061c4466787870efe01440298c0b0bae36b40358e7f182e300420f82af1521014e6168c27094630c42e9860f0c7101460038bf7053216dc57485c70dda305c3c18c0b0bf2395a001c2990cfe1da46b98b8305ae30b42468d8e8003010c613800117ca16dc14c800300a22d5421d844d1816305c3f28d9d0f050146001841f00022f940038bf70086309c14c8bb3005a011409580fb0f36014436b86db170630b466787810b8e12343b4805505ae30cc12180339862174c73f400380022f940038bf70086309c14c8bb3005a000c17b8301186200cc6168d73199e1dfc0298b5502560142029c043184e2ba46a28c0100d6302c26d805280d7175c73f8427019901460218c2700022f9414c8bb3005a35cc38c86db000e2fdc07d80c10e5e10cc5e38c0b0cb63082019c00117ca001c5fb8043184e2ecc0168003060230c42f982f7053216dc2e3848b1706049c058867f05b606d438c846b0db6101c005803504f233ac5aa82c501820dac5e3400380062d540958033185a122c4408b8280670a646b982dd0de5000e0038bf705322ba401a88811706122c0018c2d181635cc16e871509b61cb46198321024635d43ff4003806a001c5fb8299091630b46b982dd0e221c54698872d0fca0c8460b81231bee35d42e58228800303dc0218c271766173c0018001005200945c18b5500662fdc17d86510e4a1d4c0358c0b0fca305c2268df68067173c02080f715d20aac02e826304a232746058c2d0be630c432480330f1a107c6a340038b9e010407b8043184e2ba40018b5500e20aac02e8263193a302c2f98051186200cc20f8de115321d445c1878904a219246164033855633c40198daf1df101c60018b550b9e03dc0218c2717ee0bec328871f0e4a1b843a9806b18161f9460b844d0dda33c46fb8c2d08d62e0c09380b11a2101ae0218c2717ee0a342e78ae91cae17c418a80db056a267a001c5cf0082010c6138bb315d204ac152806b039206fc0e58c01178e30840018bf70ca21c9436d8db51a96305c20f847e80070dac1548cd500ce09d413d8c0b05ee1744215800280d70a94574812517ee01ac0388c0b1ce210dc154807b8ff63082038c06b083e0a9474686d51a6201146f0406b854a3a3436a8d31024a2fdc0958ae919e201ac605861f0fca30b42408c1680d702242cc404397662ba40218b9700e2302c05f8b55004a04ac0358bf7000e0a2c5f2804104ca01a45e381bf029a07140608c010dae0adc3778ddd19c901ae57480bf16aa04ac012804500d60234132803b17ca2e0c14b82db016201ec07f82f70fee0ac460081cf0eba1c4c746407b8162009437486eb0dc2333c36c80cb047a0584011407180862e5c5d9807d182e397c2258b83005201c45fb80a30c5233c45aa8be5032201ec61040a380e22fdc72f8b830162049c22585c108d612046168d110dbe1b943c387190c9230c4303827f055a09045f240719cbe2e0c0588127089617042f2800717ca10546788c2d08d60b7c68880710dbe09fc3c386070c9230c203ec043172e01442e08bb3025e08ac2f3807d0146056c5fb80071bfe2f920adc5c102b5028e5d98043172e0144097807d0456179c2578b5502920094212880317ee08cc1598c010542073c6c080a310961b5c2cb81eb199e0a52159c2b11c9d0a5657482948467010c257814916aa2e5c0978bb315d230840e5823310962f940f680410ef101f62048ae9083e114c2278b551842009440181cb17ee01f436b86d5199e34c4206840b0b2e13e414ac0671a0e38a46008be5052a38da115c043095e383a0adc2b31c8d028e2128d3a80872ecc051806100b201940318bc716aa302c5fb800717ca00940a681bf0086002c145815b184208ac60082b71c9e33942f38335186205943788d9a845700943ba8c17039e397c5c181310e5611bc61840a381462f941158c21089e33c426a8ae919e50afe6d28c0084572ba40518be504ca08ac6054265808210e467d80891cb508ae0518be504562d545748e2917ee0a2c5d981cb004a01242148da284570ae4229860a81472ecc0038bf70146305c72f849908962e0c6058191184201ec5aa82b3006a2a4203dc2db005a0a5c09881cb00961edc03d8c330dae333c3ae84891801064616d802d1b7e2d5414b813100961b1c1588c01039e0642051cbb3000e2fdc11580a3184236fc5aa81370d8e0ac460081cf09ce2ecc600833716aa08e461983530f6e211c02581eb0886302a051cbb3000e2fdc11580a304662d541598035015108ce28d806f052e04dc21781cb10ee212c15881f48147146c5d9822b005a107c229843916aa302c14b81370396175461887a50562028c427422b895e17b4119802d0b82048c1158c2104ca107c229843916aa052c60582970396012c2ea899b0f6e30c46168c330c22123468a862a84cb08ac610826516aa0acc0888afa84cb048c257802d00de0a5c21781cb0296020c24586d7185a333c6b9422b824612bc2278dbf16aa052c14b803b091602346168c0b0b72)) (q (ReplayFast.packedGroup 6 0x2e43f381f905121f3429688270fbe07ec2b784cd0aaa146c41083e3030a0e3c1e88117106e1a540b9815902f6205c1938657078a0d0439887390e821ff41638669077a3c94288841719d105ce04282631ac61f7a05cc08504c60a243e6852d104e1f7c0fd856f099a15541128229017232320b4c263010a1f7c144851b02d209e2042c0850fc505b62588586816b106c289408582da0a240bc80851902147c419408582f2146c04283ff03da06840cb801f099a15bc0fd8555016a3c5a042c1790a522a2c2e58173105202141508c2e83db05cc54585cb03f6366476281a503d905e6295856f022e1f520b8c1811d8905b614483f50ab6084c2b786c10a561f0c0b685290e9608442c587c70f5602f41ed83f90eb21f0414287c882db1b042ad86950a360fdc1fa87c30a52147c3a587c70f961e8c0b687bd03f21d8a0b4c17102d23c1406981a1010e07b20b6c4cd02da05e4646879f00a62bc400f42a38a62360a14fc679053e2a8a150c7f302e60212144c7e3051220ec14e87e2853f127428c429d8aea045a144c2970512035c3f4429b811220aa14bc26310690a561fb83f503f215e470c41138112044c10081ff0467042c11942898af20a22083c1070202007a144c1f907ea0fdc2ad86951c3108de2ad82370e9509ee13d8cf2850b187423a427b89a201ea06bc3d101ad09e656287b884cb096c0c142638d7215942ca85931a1e254424983f315ba34f212ac3f50e05094657a85631c09090e2978dd2848317a4301423f88c233d410081ff0466068420d8ec48467101400f422b806a017c053422987fe014a10ac32907363c2a0f3c1f907ee0fd42a3870f043d076e2608da683b313340e7c6791b05072633c8d02838b1aac6c141b580ea0e440ec41ad879a35420d2c5f51cad06461ae82e682ff0b8c1a2416590f205ec1eb837b05c60d320aec76b15821ff20adc3f507ee1d0a09fc06519f503961e880e480230f4c2b88010827312f431a412f803e05fc06a82148257043418a4127897a3792092c6110c25046e09c8aec802300442f7411780221e9a089c0110f9d03fe008887281f7004431740db80220cba06bc0110cb1034e00880d6819f004406740cd8022034a065c011068d03060088112817f004453540b1802234d2055c0110349028e0088a7e811b0044169408380222baa040c011153901fe0088afc80fb004408b407b8022046a038c01110e901ae00887b280a700440d6405180223b9a024c01109d9010e00885ae803f004400f4041852e2d9201fc28b16b900ce61e803318b20a145b74033853e0a1c5b0402b8aca3bd2014c461011203f4252400786e20ef2000c02b16aa00a461380011b7e2fda000c033000200a461384e9184200ac5aa8453007e076c27c8517178e001c5f28e5518020a243ec403f8052309c0158b550572001c5f2403380562d5457480bf0052309a015c0010052309c274802b17ca39546108c0109e21a24619402b800200fc0148c270056302c046803280570a5c00084e9184210a40258409004e00ac5e384f9038e35ea015c00717ee00040148c2709d230846838c0100561ec2019c00717ed00ae2dd80270b7e0ce414d8e72805300042788c3300521a14610402989d20002001c59d080d00060158c0b0066000c5f2804100022e5c0218c27009211442738c3300a2305c211802880a32a4415a87fe8053010c613800317ca01040198001172e0164024845100a2139c61985b50056302c2eb80290bfd014613f82a3057d00a60018be50b9e00cc024845100022e5c02c804117661dfc3be86ef00a2095405580a91bde0cd40de8139178e2e0c0a6802902c90146019800317ca00ac0288c0a8093010c61380331842000c5f28053015e0122029c07b184d01461558d9717ed00ae019800317ca00045cb8043184e2ba40158c2109b601263428c3280572ba421d8cf10ad600aa019c001172e010c6138bb315d22d54012803300a2302c024843318421384015404989322d545fb8049184e0a9460b813700fe1b54648815d027d01465aa803317ee010c6138bb3004a10ac028880b182d01460218c27085600cc5fb8049054a2ecc012800317ca00045cb8051186201ac61687b50c3e1e04098805280d7173c0208043184e12042248611184218ac3428c370d4230ca028c5d90092010417e87931b2a16cc5c18c2d091a0ba46b740338086309c1528bb3004a000c5f28051185a16cc0358c310ba600cc605842b0c3e012c2ff813702621e0460b805397061b6c73d8ddf184100ce0218c2700d630c42e98051185a16cc152800317ca00045cb8bb300a612642ff8c170f021b6c019406b80a230b40218c2700062f940008b9717661e941548c01047e0a9421585d70eb63602028c00317ca00045cb8043184e014461887a5055230043438c3708f630ca028c043184e0a945d9802500062f9457485d300a21b6c3c0806b182e10c409b85d50bfe302c2da8e7118660aa4600868b09ce3082035c04108923084342868b18663004154834a80a3010c61382a500062f940208bb30066305c0f384150892302c20f8c210096377a019c2a5004a10c409b85d50182020c6058bc703923354600400380022e5c0218c27176600b400385b705322fdc0018b5500d630b42e380330efe333c33f876900aa0a745c182d71866) (ReplayFast.packedGroup 6 0xcc61e2893280870cc402141cd9322200448541bb83762cfc5a481cd169d100601d84010805105e13e8d82882b15441bf440d92ce2cec4fd439b859a0f3c664839b0c2a18aa201ce9705dd0d3e122834f19450ff65838d1b07ef208c56343f58ab6156447a427599b63c3476982751e2a2aaa178c39b05e2049431543f397da301461d8b90851335c4030828887af231c15c88b887a7267c15c895c87370bc42e482ea870333fc190437f8c9e0ef21bdc4b513650d76355835c80d3133428880691a050dce25a894486e3242c2b6892886bb118c07d434b8afa0d2a1abc2cd07790d2e2658a4918190d1e1ed858a84ef15e413b429f83620a7a19cc97709550cbe3d2832e866f14ac41f432f86520e02190c6270c42010a0cbc4550581038e0d0819681ab0354071431f814e38ec445431d95963562159ced31e2a1aca14dc5e91c0d0a2620d8516832f065c00f427985d60bbc2de8e9484cf1b24159404180823102131ccd700d5062e35b806a81c7038c00f413580ea0e440eb406b94c622a40358135031609e41d286b907e1062e710813580d622a409a818b13d20c744db83a51c2a098c4a4418b915201ac09a826704f20e9470a8289031509e64dc831d13d5099e1338a0c826b297c18f806b11520c841138cad079e0a6c13c8135129616ac515432180d622a466f8a0d063626e218fc21300d50bde1b9864d16510ba61e1820a85cf168435942dd98fe27aa169c6b91d55020e67984d1099e020a0c5c06b037a22a4113818b031b15e44c4418b8ab626242c3894b0ede0f2c79386ff19121a6c3a5880515ea194c4e481591baa274c1f18b3b031606340048d5284f3156c13c8bd70ede161c2c485790a520b4a13cc55b120e2afc13c429b879e156c14d894b17ae26243b78a3c85b7156c2c38cd10ecd0b4e1fc897c857f12dc79342b98af21b442b6416f82de038c108406b8542298a004c06b00110ace035859a854323e415982a0856f135467942a182ca343c31e863f1cd60a8415b86b90ace262423082b9080601fa15cc89f036e02c456a8185147d0ade15b8dd2854305940d2894b141a05940158989115203e41f28d0f0d722a8452a86b911522be437e87070542321c3d7821b192e06143298565147e3754274858e8057343c646849b00550ade23081fd0ace34f2159cea502c9079e2b1876a82cb05940f38a6101ae23dc45489490ac62b145998a2883cf079c113816483cf298c0b288f901ae079c4a582a18c9628aa0f3c94b141a22a414488a9056607f429585890ede1bfc644835b15ea325c40080bd02b2194c30d8dd5101229a437f88a915f20f3452a82a1137233cc0f3825b00ea13540568b5e856714ac1598289896a0a22159c5890ede1bfc40789ea855b0fe429e854a85570e843fa42a19296371451f429b896a295214bca2b0cc2252a14ac55d129905960b28a5e84c72b145fe8a2882cb098c0b2898884ab03dc074416591f222a4531855b052a15e412a81fb147e07bc0b242958af20a541e782970ab6252c7068bd71a650a5e2bc894d11f6157412a84b914823a4c516429594c615e44f5894b1e4e31fc144c4b714aa0fe452642858a563ca213cc74b125d098e4548a6304c62622133c31913d5098e506855b01f20f9413141658ab60f447068a3f0b0a1dbc644874b14560e646a8832902c906ae13381ab01ee0dfa131ce0d0bb509567068d1e84a314ac68f423f81f20f9429585da8453156c70580ea83e307f41e98e330d6e154c05b8d8b0d5d07be1ce8e1483db1a7c68b41e78dfe32241ad8801017a186c43141a58d7233720adcb7101d5021637e876d0f460d6c556858680d707bc0d28085052e15740fb83f707ea1a540ad8e190aee01ac0ce883080d701ac3f440ff87fa03fa0adc15b00d606940ce87e882b7056c41841a5834a0a5c29587d0834b335c41d806b0fd20a5c042855d07ee0fd434a81f71c3215dc41881a503fa0a6a0d2c1ed010a0a5c2ae84b504a905e633c8b2480d7335c04282970aba01ac14a8695107501ae035869503dd056e28f829680d7335c04281f707ea0fdc14b855d0af21d143d6815b00d6194c64b883a82b702140fb82970af215741fa83f70a8e1c1c66b815902f232fc40e81770a561f52035c085052e15742bc83f507ee07dc2a3870f0a36335c0ad83a907860f2c0f3881d030237544128d1710821f5441983a3099a340c0f88a6f0a26017c03585cf0349056e0ad808503ee0fd41fb82970aba15e43a287ad0c3620040f7ccd71075056e04282970aba15e41fa83f703ee151c383820b017a146c2a5815b0ede161c25787450f5a335c67e81ef100220ea0f7c085052e15742bc83f507ee07dc2a387070416056c3b785870e8a1eb466b846d105a07bc1f1881f1baa08a20f7ccd7105a021414b855d0af20fd41fb81f70a8e1c1c10487450f5a146c0f3818103861f240f783a30453329440a41ed821e1eea0e7c0bd0c3611620bcc08503ee0fdc1fa825082e70f4c35b86a482d314cc0b440838806101407f827b0106143c35941698ad608fa05cc41308c212ec2524085810a098c3ef8289017220bc29382130f9902e613180850fbe15bc0fd82890a3613342aa80b91516172c0b481731af2144424e86b282e7098c04287df190202e60428263099a0a2428d87cd0a5a209c0e78263010a))))) (q (q (q (ReplayFast.packedGroup 6 0x361e783ef001a0fe43fc8047001a0f3c02c83e9074a197c1534059808e016419d8e870d6501661e783e9001a011c00982d7074a133404481fd14da2b6407e8977081e14643558ae6808f0f3c7778cb1001a133402382a9055e336c0488ad0808f0034009808915b23494553400d879e3bbc006404599e2121c176400d996201ec1e78045056a003402c8144801b011400683a500f615f4023844d0826114c03240478f3a11ba022c3a500f601144bb866712ee004c27a857d17e6132c524834b169a2f04023809b1b42300c3558c1302ae0cec5f5409b8946141c35940458136199c022409b808a15f4209819105520ac413e8067013605542988dbc8323011423a84130afa133429885110d560554233844b0582092407d4045874a09fc00982d70afa2fcc2658a4906962d340228cf1032101165c7804509ea142c2848001180617846018b8f08221d5439386e7112e2faa006c035074a01ec6c48247001a002c0d78413016210e423f8196835f0e9403d8d89048e003400982d70afa2fcc2658a49069606465a68bc117b60ff466d84190a0e0b045f586030002178c2d8819080f706bc03d41c5848e29a420182bc80f7323403d83cf038a091c01d82ea838b1adc11281a7063a29a401a8247079e0b0401d827883430a941458c5a82af17742088d9f0fd5038e0718018828b34746b882ea8027004c76340db9b4214440c0851b154903561e78d6505d901f668c827480870b34306852504d6010c03e40a59a6e09c406d40698ab6347a030c06119d100c601080950053186c35e40138026005616683cf0c2e03a46eb8645157a04743388675197a32c415487ed165a186c1908021077a0ccc00780d51ab9004e1e780291c3a067403480150062126c00986b3195a24e4052866682432d0c1458bbc814b068455d843d077901a600980290a6a0f3c05284390d6e0fa465681dd099a01a46c1411b868a0baa025c95b1a5d00a6018804b09362a8c1e783e900520e9c018804b002612ec33386b7079e25dc03d824b0801012e0098029079e0fa4025827506d6199a025c3cf07d200a40098031095e012c646812103b2048425d811b0871048622b8455168d046e1d3828f02661b040d9404b991a104c20f8681009613342988667082e0fca059c6791c8902962098549038a2b8a031c955042e266202dc3b702ae3562025c52b07ad00c601481210026012c0188059079e067404c8d431ae22b341758cad1d9900c6090804b00b200a41e7811b014a256c006803105de0bac05483b705a20d542e280fb08f61aca025c0290242018c009841f082603dc53380b300b6012c5a3853114ce0ce414480e78b821ca2039cb4d05162faa02dc413033a14d4006845d01c6016a025ca6709ea012c1bd899f119a1c14073852b122602fc2ae89ff12b9012e53382d715be300c5a68beb0096102c689874f06b2333c466838f00e62fe41d3817f066a0512031cf0d035e018a0f2c5311819051611e8bda824311d400940b188260ff202dc44f0b8234844c940138026016c24d80290afa1acc26586710cea0d74190848305de09345cc40a9833a06bc1d383e880c71fdc3d280631af9016e014801309161adc014801300b6182c0548b470e9902a6014801300b6182c5a68c0f168e16b40548481136102a60ce8d2880b71e94090402f937e244c57c89b280270f3c01484a5002602b42be84cb08c200bc25686ab1c720fa2017c4cb08c2051420c8aaf092e025417784630c4e121405886b2802702b468d802f0152004c02d805f0c6a37d455481e511a112965838133090715f424184ca89172b0c0ce80ac8913141c24b86b2890313ec15c899e81ab35b406a447f9ad633ac2f98de888eb104c298806480530f3c01483e888df029c02f83fd1b42132c3558ad088db00d422c80a688a714c4299803508a5116602d805f1d89100e017840288a738ec053805f07f9100e00582470ef60bbc4b4840288a324ac3a589248873104c28b8b010d5627d21fec4ab19da0dfe355851880cb12ac25386ab1b79014e1ee86110d6e18aa014c0530a6213342be802909960dfc679402987fa014c29884cd073a0e942288977054e299c6b8806300ca14643558d69005210e42748dda88a3346c583802f1c76029c02f8e030a310ff61fe8c8c888f128474384d709b22fac60a8bab00ae2fa204dc2c11aae33aa048c6ab1aae263c28c40699aee13ca029c0690afa014c1e783a5088e13341d0839d09762c046c1827d02a6114404881fd00f62a4c123809b0582180407d4451873a0e9464681b3089a04ca0d9cd89104606ca223c4cb01120dfe42a809480a713341ce83a506fe014c04884131c06360a1bfc06906fe13341ce83a507fa10e44bb82a708c2144c53384a304d90ff603d80350076299a1bfc4cd00d20e941fe8d1b160e039c053805b00be144a03dc225034e01ea029c3cf191a08940d380530673323453380b3007602fa171c4d31ab20dfa029c09b056a0c7402980b305d502464bb8b0080d30e941ce83a1067207ec1e784cd0ade111c6b684490b16357c097809100d224e454983bd01f60b8c30082c088931dec66d89c286731c141e7857d099615bc2238d6d0b1604bc06b80690d56106c19c8ec48887306c1468bec836727540d944398afa132c1fe82a71606299a210c8010d3a) (q (ReplayFast.packedGroup 6 0x1dbc68c8db90fc105c625888ed032224fa0aac6671b72060456d403999ae05c40f28039018e284c07ec55901f900e60f281710072335c0aa888e83cb05c401c800d138905c666b803902e20c640b8800d13e2079406b8559057225920f2c1e50a56234a0f2c5890ede1bfc0d4caf9124105c60a288ad02ab31fc3b382db0f5a15e43a48589066e035c691883c828b0034441413d915a1d9c44140e7970a01ee0638b268073039c03d80390986043c13e81e4827726443b3896481cf01ec073810f01e714ac46140e78072130c26685311b0609ac3558c6a81b725c4721890a819f27dc330892880f7033c03d852b11b501ee067807b012f156410c824911b501ee2ac80390826130c03d8181036206a458e80f7094e11a400f8097029101ee33c807a819f00e406785590af2161c3b68c8707ca09dc07b821f0302146c26185a8819f15641f28039098602c460c40a98a3616a2032c3cb0661018e12380a8808f237468f8a028073156401c810f00ca011c28d80cf099a060428989511831011e01c806300ca043c66b80db008e0fba06dc0f307e1019601c8d1880c700e4087855900c6146c15084cd0d62346422480cf02e2128c24b80e680c700e466b891f0d5e3364763823d027616243b78c890639011e2c4876f19120f3c18e813a8073156401c851b0542011c30588c900c60acc0328181021e033a032cd031d8a1aac03284990ae5018e2668679154614443fb849700c9011e0878039099a0a8428d8559008e1aac28a818100c6033e294852b117e2cec47140638a360a8402386ab099a144424b839d0d05011e2668aa308920bb435986750ae604f46788bfb058100e601c80630c16011c3558001019e036c60786c1074e0a0a067c3d103f60ac406d856f1ada33d46ed8d5f0942085c067404787a22a8c35986c1008d03ce36083a680c70f440fd806301e615bc6b68cf51abe034c2508f1a81e7018c06dc49300b1018e35981ef190a0f44023c1fb0ade26ac6b68059163624e41544039821e03cc01c860b099a162466b80db008e0acc2ac806517d6257403182f905f609da031c76d190e018c46d40478d56182c2c4876f191215641588301008e01945f5895d05f20bec2ed40db99ae03cc35580390c1613342c4876f1912156424d849702aa011c0a282e3036206a418080db027625741e7805105e235645888140828b0604288860b0ab236246c9814501b62d1c4ae41458b121dc437c876d190e156446d840d00c601e4148838303ad03ce079803915460acc26682ed0ae60cec18640f380722a8c159860b0b121db464388db00c633c46974039821e03ca002c20100720012079c27f099a16243b78c8919ae156427a80f3190a0c0460682fd0d56051406d813b067232c41ce834515be000460180bd0bc2051c0a58447056a2f6a0a2ccd701e616243b78c89190a0c0417e863709460d2c1ce8b8f05f605121a5ccd701e616243b78c89190a0c0460682fd0c7e313c25186ab0c6e2e3c1f482fb07620df40a2431d864215642c4876f0dfe347c14f42fd95463c743bd82ed98260bf45f540f3899a16243b886f90ede335c2ac82ed09120c7464280f30d56126c1bf80db030204ec1e783e907060ce41a280bd028201bc15a81d7134622ba1a2c6ff06890ce619c88c4868b0d6c485433992e62f64486413b8b121dbc37f827881e7335c18e84cd05da122455180f3068a04ec24a8cb906710d1635985890ede1d5c2ac84ad0ae6117c5598141017a11c2079c0f3067704ec0858495000a0ce6270855486671d9c27e895281e71acc2b98ab30ef603cc0a0432191a61d9c480431d8b121dbc6448c8506010bb62c4876f19120bb46428301061a1aac736430d97da0bf460f43018ab2236c2288bd913ed0bb62248b35092e2a8a171c67915460ac605983990e4618fc53e426b95461acc634826b05fa0cec628427581e209d45c242a988d2399a150c52b0a52235214fc7e109fa275a06dc3e501b50a3e1ca8e00851b14c45bf428990be13f4441427d8a5622ea13cc96509fa242a13ac275018a031c48a4275861a215a135cc6906022e6a124c96b1a3e2802039c27f1e1a01ca11eca77184508ae25a884e80fb156c52e4047808e01f210bc54f053d020e0fe808283c71a5c15041dd801a098a0ecc43b045500c60918030823732c41668cb9079e046a0d7c38f03c5065e0b08d0a832303ac1e58db70edd02c654785db030203dc058415789862a6a0aac4971b4105160a48c1315622faa07ec2db0ece18742a2847281cf2e7c17d8c54811f036406880be80b307ec4654029804a187a00ac021005232e2006c0150019012e4478f13110d00664348f1310e1004e0258b46801b3b1c02c800d00260f3c2668cf702d2011c43d83e90a6613341e783a3011e360c0738018811f15f43058a490996019200cc791168e023c04c81df05c6006205cc0f703022c8a02cc0591d8d026e13a87f71bce0dac28c4091909e226c68f886e80b3003402c87f705662a8c33c85f314fa368203dc5310a2d0196607828d17d50166006806500b214c430580ad168d016603283cf07d21334006801300b22fcc3338d8306de1aac33a83a701721b0403d8b471a5e11644ad407b9c0e170c3944065801a004c43d405997da110c14085e91cfa2f72023c2750fee2a8c2f98a7d06fd) (ReplayFast.packedGroup 6 0x249c357887b0cd20e2c0c1808503ad004e53483d500260e8412281c51ac20f74315805301231694359401390f60244565801281230f542f48e070b861812042c29313c5012e2ac88a90a42024201ec10f1dd637b401c81b70ab200f429085770b0a1dc437c83d5044625e40c4804b07d60e0c1d081d70d5a25741458bcc809700f42ac85210aee16143b78c89044625e40c480390ee21be42be808500960e3c12283d503aa05641a683650399012e4bc81b712ba0e2c02581d7095e0a2c5418bca810b06dc1c183a103ae25745e1806f024214f42618a8280970e2c0eb8bd1179e0a943f88bd2807b043c01c8ded010a262200cc0b30032012c105803d023e14842ac80908417012c12f8cd71d5a15642bb85210b0a1dbc37f876d190e09441ef8d1f07b20ea407b839b017a082c3f0404b8072012a12eca310cc2254a128c5590a4215dc2c2876f0dfe0942111c5590a42055404b40858af20212055c24507aa2df4167832903fa2a4c126824b00e202ac359832f044502ce7498019079e3bac00a835719620da46eb404b9dd622a200cc0b31356156406b803904ba14842bb85850ede3224764801902aa012a12ec9ab115102ce01c80b30492097412fccd70ab215dc29085850ede1bfc44a8661046e218212ec10f0165092608788a8816702cc2ac85770a4216143b786ff04920946485876b12e109262ac85770a4216143b786ff02aa033a059c249031a02ca124c76f0dfe0a5a036c18900d902d605a8922847b09cc65e4217938a1d9c5094207848a0d3c1038352810b28fc68b8c8714c602144a541b194c60b744a541af8ca606ba0bcc10d0c86074a045c10b0115055e3b38f13139105561f283de8073001401c88f280db01d41c581d6807300e41138005130a001401c806d02aa14ac2ad8d1f0c2e28e2036c57900da003400280b1928a229414289e480db00144c28039000a01b40028985000a14ac0588d1f0af2055c51c406d8a5605542ad8d1f00da00da0abc94509723a4c5124151888a29720a2c85d0ed6224a097ca150cc224da08dc9050ed625ba063caff0b1102d60638eb11701001601c8227016a0014461408b8116052205ac005016a00e45978559045615e42c3876f1912003419040b5800a02d42bc821719ae046a05ac039096202d4476411b8ab2161c3b78c89064103f646984fd116903ce25a82da800f259430e8990800b046c0038005001a03ca073c0f101cd03ce25a80f312ca1624063876f01fa1bfc4c8829d04f1046e003800510dd001e08d8005001a00e42ac8579096a161c30b8006823700142bc800d0ab238c43b78c89000e338409e410990a6032443241038206042400f40b58c8a046a059c5591c61001600280b50072385436080b2816b185c01c40b381660e9a01eccc5007901b62bc8e15070613342b780d31bb609c40d8810902b202d420d851b00da16140378d08816738540fd84cd0ade034c2aa826902121dcc2498314807b0f440fd82cd01ba02cc1ab85a7007a0e6c1088151048e0424097411b8222055a069c3d11a8235b406940b381ba046a033c76b09fa273a003c76d0ede321c37f8d17053d00160a28039000a2cbc4c84005828a1564002806719ae001a033cce112a5001e128893c800b15e40a280390ab2085c002852b1a3e16143b786ff053d001667085790ab2079429585850ede1bfc27e89cf154605e405983cd06520e640338309000a001a10bceeb007107962bc84b8810b0f2c2ac8084832f06141f18196832331fc4b281718c9631fc295855901d6347c3b789cd1b96275a0a2c0391dd614ac0a2858901d612bc25881110c8a2a6c4bf41458eda1dbc64386ff19121d9c78981451206245c2bc8d171d2624620a2c69706b620047488e510af2345c749829e81530604685403d87a203742d3803d042101660c2889c807300e450480590ab6155c01c80a88163155c08b84e280b300e44798059007202c4295814511490556054857514b9051664d80d7130902c6295803900b2229400680f113ca02c43b7858906e62924061828c81631bfc78f894480b300e4504810f007202c42ab814500b2045c52d41458aae045c1fa40598ab614fc2ab811709c60f446a08ddb00b214ac3608d6d02b2289c0698d4f042e28ea058c0b10072043c4c240b1807202c447940ff8a2219c407f8156816300e42bc852b0b0a347c598876f147206046448ce10cf229745928f13144902a608b8a5c8073156466b8039095e12d40a282d701622924456888d027a31fc3d187ad10be321c3a480a901ae21ba058c14519ae02c450988db0ece043c3d6896b0e9203aa058ccd7028a0b5c2cf8039096212bc2ac810f01621d9c3d687490f46321c30e810f096212bc2ac8155015203cc2988c1c82ab25fc07588ec815315e41f28221043e161407b81810151051601c84b5028a335c2ac81551426236c087896b0a5603ac124876f19123c4c74989f682ab00e425884af19ae156408781550163294c48089910a560f940588d1f1a32291a0aac10f096205544d589df11a6259429583e50321055625a84b102aa03cc4bf88c3121636e437b873b0f2e133429886671b060604334867912f20e3c0c181d503ae1a3c348825f04ba096c0af86551cc505562bc83e502e207940aa88b483cb14ac0c8c579095e15642c280b11a3e))) (q (ReplayFast.packedGroup 6 0xb4430c40e78a7607d2067c1d3033604340c9819902f2014405940b5810e007a045c4c3011502ce04e814081630b3c77240ab845a08bc3a040a5827e12a2051c51b1bf9025e1e58c9e80fb01c4357406f91fa341447e88f31c42167c48086b9162a234a036c1b70b4500260a6800880d307ec1ed835680cf0e1c02bc0670ed5011e2a086d2805f011c6f680470d8215f401c805702ca1484023807d0026138c00c876f0ee21bfc37c86cd00d200bc453894700da028c4da83a1019d00be2be803900ae0594009807d008e01a40c484e300321dc436686f90eda1ce4290802f10ba01b4337838f13c6243c0c181d70bf60e8412c806e805f004c03e804700ae15f401c816500d2138c00c876f1912325c32988010c361bfc57a815906b602f42bb802f101202c2017c52109c600643b886f90ede1bfc452806d005d01a627180190ede322437f85210aee28ec49b88991e520d6c57a8801192e274405e81590c36194c664880913fa0c6c4d3405780ae1b040234057821e138c01c801300fa01a400c87710d9a1be43b78c890dfe1db43af87390a4215dc09180a5012e347c4c3890507962bd434d866f071e057c32a81830a06278c0eb85e500ae10ac1498e62812f138c00c876f19121bfc51d8975126e20040aa835b0c3627f405e8cc905be2742034ca350a56347c05a4047808e0a7404b4047812e035c01c804704c601f4009852100d202ac6f580b2812f335c009804700fa00e42be816509c600643b786ff028a138c00c87710df21dbc37f85210aee025c25c8a15144e06241c7835b0262075a023ccd7008d036e05b85411a3d034e3378798808f043c02340a58312061c4ba4069942a25bc0348a26808f011c03e8039036e004c06d85770a4202ac0c3856f04061b0c6ed859f02b22f147288d4f0fc1011e03e80130072138c023852100321dbc37f811b1a3e04ba023ca57146a25044c18047144501f603e80d701a501f606986c100fa0a74069407d81a6004c01c80db00fa00643b886f90ede32243b68c870a4215dc1e880ab030e0f7c0aa83d9075203dc07380a51416229c02589b5010b0e7404240a58d3a08dc72880a513e5039e52e869d046e26ac72840db94ae260c1148a22815702ac4b740d399ae138c009803901a600643b780db06520e644a283cd02a1036e27180390026034c00c876f0dfe138c04b876b1449034e0358a57128202d42bc84b914460f341cc832902b5033e0d78206816f0f8c3378376816b043c4c140b3846e28ea055c237130d028e4f38f1f114d025e4a382371259019e0b0830a808f15e40cb40198aee39e2009c04701ae335c02382270026006403385770ab2148425a85830ede322437f82170632248457c89f080cf048c033406f80de0b0a00cccd7008e047c02380d70ab2004c09181dd0a4212d42bb85830ee21be43b786ff008e025c00c80a314d21f840c4806d071e075c017806f07423b8a051c3cf16fa014c16886650cba028a00cc5590246077429084b50aee160c00c876e812f1564009812303ba148425a85770b061dbc37f876d0e72011c137877715f20ea41d58159012e02443eb8a4681230f3c04840978ab2048c0ee8521096a15dc2c1876f0dfe2be412e409181560e6470b4053879e02ac1cc8df8808f004c2ac812300ce148425a85770b061db4643804700a61adc048829d01cd024635b8123150a0a7466e827480cf00e413140538ab2048c01c806b0a4212d42bb85830ede3224023813b0ab2148425a85770b061dbc64486ff0eda1d7c6438123150a0f7c0c383d9075203dc13782170c8a375c3348503081212b4571846900a60f4447540538b3e12d409180f1016a0b6c490404799ae011a025c075072d011e02586c1009607ec1e78039008e0b341ab86451bae0bdc65e40478ab2048c0ee8521096a15dc2c187710df21db464380531322048c0ee8521150a061c4fc8047026a07bc4d040538ab2048c0ee8521096a15dc2c1876f1912014c789897080a7156409181dd0a4212d42bb85830ee21be43b68c87150a061c04b81ef07a604d44fb404b824607740258c8500a63a4c55e40538ab2148425a85770b061dbc37f876d190e014c4c88a8507be24ac1d4826e80a7156429084b50aee160c3b786ff0eda321c57c83708097048c2ac81dd0a4212d42bb85830ede1bfc3b68c8701b62a141ec8255019d004e029801300961b0403385210aee00e404885590b0a1dbc37f8288812307f41e68ead191a089456581011d2606e44d782d5016e0242033c0390491012e029801300ce37b4360804a810b06ac1f5404b8ab214842bb85850ede322402585590a4215dc2c2876f19121bfc19980848097012c0c88990810b24840b889f080cf014c0098ded00721b040d840538026014c06b803900ce22a414e85590aee14842c2876f191204f2033c3d1053a019c042829d0ab215dc29085850ede322409d815513ee08dc509408587d21914088831504d2034a033c039031a14ac2ac85850ede32240ab8a6280a7004c66b85590072014c29085770b0a1dbc64486ff0032019c3b58e511001014e66b81b08097240c3b3890c8033322437f825d1e2624ca009c0b300321b04009403d99060e8455e4013807200f4025811f1bda00e401e804b0ab222a429085770b0a1dc436686f90eda1ce444d81890026) (q (ReplayFast.packedGroup 6 0x51403540d38a3e0e24069419183fe13446e8417d8a3e00220bdc213120505ce656803c801315e42c2876f03f21a541e58dcd0011056e2ad855d1245051e0b4806a80f701ec544896081b70784112403d9d26036c19a803d000903f6044814681b7056c36080b70a3e00bc06d80b70aee16143b786ff01f9056e0ad8335020600120adc15b066a3374002415b866a00140b9815b0a3e062a0b9cded066a001464281730ad63a4c0bd8ae108c219146eb84cf183e14342d2889f0b4219ec602862d0bee3074221878f17d905ee0b9857d07f214f20b9c335000a056e6428c83011219146eb83bb14e60c420a7c08900d504f61fd8c4a81b715742ac88b2816f00bc01c88f8812306845794025878e15741044013845606ac4264005804a004c0028e3f0d820234663839906520f343b78901088a22d2046c55b0aba22da012c0250026001402680491bda02341fa88c307ca1b04048818f046902360098005009a012406f808d07ca0244054c841031e321c3b68ebd198e15042bf80b681231f1447488b10a3e156c004408d81be059446288af198e1dbc37f8c89032100960248005002637b4026808d01221db46438025118502461fa8cc6811b004c002804d0092004436088c3004a321c3b6808d198e156c0cd408d804a321c3b68cc70ab60712012c8410ada2122009c005009a012429083cd004a0f940c381550a820ddc334809106520e6400985cd011a3b82048c02502aa15742ad8ded0d82036c49e40259bda02442ad8019004a0ca41e6876f073211140178c890152204c485408d8cba0232054c90b0652156c53a8653195e2592012c0a9005e204c2ad80190ee21b3437c876f19121bfc3b6875f0e7214842bb8979121606241c7835b03ae04c41f08189071e19bc3eb87d303ae140c34883ab004a187c34e4053897e014a054c6c112ca156c00c876f19121bfc4858e1b039902466f68990802705641f2857709ea05540c38541163e0ddc1c186690e46053c67c4005809a01240028091195a004c6f6898902e6051c0ad81dd01c20f940bd85db01ee3be2048c005012232b4009c46b002623e2048c049009a00144c4813d14aa0e8c1f28579028e0044035815b13d6252c53180910b0a146c0548529149904f6024804d000a04f44c4414781be098a09ec173027a00444f5817b07ca051a0bdc3f90e39051e035855d0af216142ed876f01ee1bfc19580bd08c212fc0c984a8827b004403580df12950336006813d196e0a2202cc46b11ce1bfc644885f09fa2004442400580b211ac6568004813705240a3808701990166656805881231dbc37f876d190e0f1c1958209017a024202cc17b02fa01340248039001a15e41e686c100b2156c04483f90772071c64d858501361dbc1cc86ff0372008470d885e838f003428d8bf308da03e415c8a6d154e2c34408409b8ab615e464d85850ede111442f40598072004436084cd001a02241fc8c8307320e8404d81c50c1601643c888c8838b15740e786a88373210c68f887e80b30f9464d8a8f00b221420bdc04d009206e40bd40b5812602d20dcc16907460854642897512b20acc55a417b809205ec0bec113007105ee006817b12ca00e4461886f12163cac37f83f90ede04b44bf417b8c1200e20b9c02f11e100261e585790bb62a3c2c28cd3001105962ad855d1219056e2ad8294820b133420984c307fe038c2348105094d013602689f68153376404f8159015207ca048c15902b50136656809080130134004820882b70e8c1e6821f0442060407b81eb02b6021c04983b708ca2a5a08ac18f016d02464fb804911b60244017896b01be0454075876f0a56156c68f83cd02e504566f68a128123024408a8165079a25ac46d852b1426156c0758d1f0ede05ce5008329073211144944165822a236c4b5857d0a5605ec304816501b628046ea865302e6156c50941738af216141ef876f0752322434d8a1281b7061c29580da822b15c43318172812300bc46d40498092045465689f68093043c0248895012204540248cdf06362692048c049112a0124048411580922384041802e81230c644e64049995a043c02440538ad61bfc6448af506b6325c4008159017a194c30d82ad091d01260e280530092213a039c66f071a099439f86908093323408a822500e602440be804880e7014c6428225001a258c0dc81ab14d23234466807309360b9c5a34053801a07f4017846100a600bc2b587dc80a7024402984df19e507160e281c7109d071666b86c1038e07120e7c3191245071e74981c7005e06e6646822503fa06e413d41c78cbe00ba0e2c57d010600e40b285770a3e071207ec0fd11e5071645a8f2911a506c61fc88ec835f156c2ae8934835712d4479419b8aba204c45b4199867e0d0411c8159058a028c0fa41978cae1a3c3ca87970ebe3224280419388c20b8467e419190020d6c2b581ce831b30745a981cb175d05e65d68ba7038e2cfa0b8cb6b18e60a4c62b416b81b221f20afc09f0f09056e0f5809d04a5055e196816b1c55011e0b081d5008e015a0a8c6b701ea37ca0a6cd7f049e0502073c09f01cd05160f88c8c808f011c37a413b820a08ca081c1110c8a1efa059c2cd016610d2067c2cd019d02ce1ed816f01ba083c05981670205042e085801e825f0444090c4c31c3d046e12d8bee821b) (ReplayFast.packedGroup 6 0x44c42740b180222402057c0df002d02ae11b8850811708dc45b40739316192c4604065846e21c2028c76d0ede321c37f88410fc23cac4eb403d80722302012c103002f0024017803911f2002401e802f11c208dc004802f19ae2402007c8d7046e2372004c017025e005c04f8065002206f4039804d004a0f940408ce719ae01440908cad001e03dc004808b145a15e42ae822104ee1c2c25786ff13b2052a004c55d0a3e02a40048a18804b01cc0088025195a25c2039c017013e01942ae80ab0af2130c05783e5029601cc0a440af898600440408065013e157466b814b00a202f406c82e901161bfc383876f0f5e331c6528a0e8157005c04f80650aba00441e78ce719ae337c1f48383021e25ac29d899112ba25e4652865704b60c9c1f087a31db61ce40ac8edd06bd01ce07b80bd044236a4174401780223bac00b8011016232b466f860b143e00441e783e919be339c5028a3314a626c4159865704b62d1c69780af17e9005e0088eeb195a335c032855d037a14a400b8073009a0f94063407380ca004466f80170aba14a42bc85850ede322437f83cf07d2335c673812305d2329405e8a1307ca176c07b8141111207a405c832317d9005e0088cad002e00944b840178022335c67380cf00e601941e1852900220f3c1f4838319ae339c0fb80171cd20c9c1f080d10d2a195c6528799137a1e8c3d4866b0cda058c05587410e6a1b341658ccd0d2606e43b485b704cd03464c8819d14c501ce0088cdf19ae339c2948e6901a626444df82250bfa060403940cf819a25ac0ce8a0c819b284c0698a00818f002451840b9813a222430582fb17dd019600883cf0172004467387e101620f3c4a986950ab632b44998065064e034c32b8f1312961e8c3d487ad033a1cd43a4890b199a07e42bc83e304721d04163841505d6038406c80d1128a038c0b6893e81731f6c06e820f02de05040b38081021502c676480108117134c071405182be022c0284013802601ba041c56b0321005e16b8016800b0cd4002408181a202c2017c1bd005d01661db82f6804b033c02440118102005c109801119ae05cc4b28579010606543b786ff00b206a4491830f139d0046008801702e600944e68237020a27aa012ccd7002e27c2008ccd7002e084c0088025010205cc4b28579010627c44e689df09620712041c01700222792012c55d0ab22472008c56b002e05cc1fc81690022271c4ed8237022e2782008c169002e27ac008855d0ad6005c0b982610ede322408b8ea113e1004600b8213010205cc0bd89170af200440ad89231e261eb43a485850a520fe448d4017818e15e401280830172039c66b80171e563c9c79484b50dfa321c28f806b0cce06040d1821f07c628e200bccd7017205cc04080c70106039c00b806b0426033445240178a3e005c0d08237114d039e1fc80248173335c0b9802507f2031c04181050172005c63f851f14c502e65128a5d046e2952041c0c70af2084c04180e70172039c0418697042605cc08c893281cf020c34b80250a76031c1098173013e0fe42cf8933128a195c7898eb10f461ea457287390e6a1b34079894b0a3e11e463b87e1073e051407381f302ea13bc26f819f05ea007a079c6570792084c0cd8cf712261f841d281988173217c07989448107084c66b8952804b031c2bc80250172051c4508f271e52020c5244147818e02e4012857902e6051c15f855d112a14a43658ca4828f031c2bc80b9057e009466b88ac823308dc0a340b9842624fc08c855b004a031c2bc821302e602e4499411982ca084c4a983a50db902e642f84b703890096063857902ae0e9404e814d0aba0094257814b029202f407b832b0dfa1bfc643876f043a16140c08118804b15742bc85870ede1bfc012832b02b202f40f580b902810536109893f02ae0e941f483bf013a335c0638579042605cc4a989330ab6195c3a585290f521eb439a86cd0e9206642c087e1095e12c40a6894482af335c0b981650aba0f1c0ab89b114a6287c11d86570e9608dc3d48a4d0e6a33dc6668a3282af182c0b28cd702e6071c12b81cf18fe07344d9823702ad073e4df81cd847617f45ef41c7818e15742bc821302e628c429485850ede1bfc644832b05be10820b2ccd7042605cc499891312a624fc2ad83930bfa195c3a585291d3d055e0b489b8829b05140ab40c7842602040638cd71216264463f83f91309031e0a682130102335c0b2890b10de25fc4c884b7018e31fc28e8147130905360408213121615740b98971029a3a9c1d286b707d226441da823718fe26240448984829b25c44ae814d062e25aa0abc13b013505364ae823b0782335c4c886570e960e4c3d4873502ae0d0c4bc8159073e053407381c6829b04440a641c792fe182c27d8c42838b382c2c340c981920fa20dcc393146d06ae0ac8e08834321a400b889281930ecc064419b8cae0f2411d839302ae0cfc3f08325073e3c2a0ccc389064e0662064c1110625005e2bc85590192005a0abc3c10476055a0cac5590b0e12d4441419387260cfa0abc38513dd05160ca815681b705cc44a40838a3e14a40b48a4c8103043c041808107fe29240878083010206740c9857d01b6068428f8c0c81b7043c041821301e205142be80db0a76132c5248a67033506861ff84ca8337167c4738c108327)))) (q (q (ReplayFast.packedGroup 6 0x24c03780471472019c28d8ea8808f010c00b822503023a944a28e6b0cd2024c03780af14aa0e542938046802f010c75289451cd619a46828a5d012601bc4c280a10026079c37e87390d3228e40578a550af6061c00b40a18086028477e801e8143010c05081a5141102861e6808506360fac1d089b28127010c2b280851e1d01ce087801e80af0014038401f80e6007c68288ac808f011c29f8056803f01cc35c80930026195c050884f072a007c43780d710be05842b180a91db6226a054c0930026195c050884f003e21bc06b885f02c201cc1128e6b06de0fb41e78883028632a4452401f803e213c050c2d300e5007e00f88a9030e15ec05080731d4a39ac42f8669002f149c00b401f80e602a4058889b030a0f8c05588ad014201cc2b1801f02b902c603980af8d723462055cd0500e502a6752885e8143024c009409f8a5a2e1a049c073011f0f3475a4063991a040405f808f00c502366e189ca80c70f3c0b5806305dd022e35b8010810f2c3c1a4408196f234fc09c405b88c2007467e4007800e2612022c2c9075d00961d28eeb004a379c6738ed30d650096012808101160f3c04f8087012602d46e781df008a134402d408b81162d1c026408b8b822b3a041c60b011630a201bc4910aa9009607084bf0296020404180b4803f19a47354013803e02344e68013006e225401289331d8232a45188c7f144902367108012800b00140a8406f800a01ba045c0051a19022600288e4810b00146654073800a22aa038c00514c901960028a5e80b300144c64053800a23f2028c00513d9013600289ba809700145084043800a296201ec005148500e60028a50806f001451786b9006e38844e6403799ba0c644fb402f878e0282012c0051d4a28ba00fc0050d7228ba00ccb57037e2ed200bc395008d0056002894e802700145174011800a02ea007c005158900262208005800a0094004400d8092190411e40098012001408f8009000a00341e78dd70c8a010c65e801500b20d5a004c013000a2cbc004800f07a2004406d80170ab605cc00289710a5615e40758d1f0eda1dc450b8c870df202144d2804b030e185c035400f8012004406d817312e224cc00789cc802f05cc5184011802205cc47040098012004e11380048013335c0098009000a010c0174009802e004c002801f001201ac00c85791bae185c33481ed006d00660468990801300bc0048019025a156c1fc8a52801300240c385210aee0f44002876d0ee2014464386f9010a04d404689be803f022445640178026007c32580a880270014597803903ba004c00b80051c4a389c55e4039809a004401c803d00d501360098705002607ec0a7803d8022005a009c005165e001402684e3007a00e4009806b0aee161c3b786ff016e0f3c055808b17ae0c3c47a403d800a00441e784e303ba331c3b7803d00a61bfc5eb830f14b9014e11b8952809b001402180b7000a010c0084049859a0f3c6648cb90701010e16683cf01d2375c322811d197a118c021895701960c1c313820c807b08dc4564009846e2642002ccd7001206f40178005007a037c0328049009a24cc01780df00e2014c0898a2a80a706f42be84f50c46014c3b74071835e25cc0aa81131459019601e810f00e601c40328009005e00f406f81130452241a054c229121501ce004864b00e30194004802f007a037c038894d022600ba038c02f021e06f40f2811300e5019611b80090fde00bc01e80df1256043c2908577121a0f940aa818706ce150438684bf01061d8409d84ff081218d201ec009005e00f40fe814f007a012411b8009005e00f40fe814f001200bc01e80e500921fbc4a9403d807a013400481bd000a28c42ad8895047e25c201ec03d00120194006806b0fde00bc4a98a1313220f94488839502b219ca01ec009007a01c4046c1fb005e08dc07e4089845221ba038c9f114260c64456403d8012007c01e864b12420c64494403d8c96217a00fc9f112a62644456800f8af20a12004c00f021e00f4006806b0012003c0248017846e2402004c00f0092002464a819d00d60334007803d0092002466f819d00d608dc456831b137d003e01e801f002e02bc0068071001e0132038c017015e007c038855b0112213a00bc01f11b6007c04680170113048c46182b9002612dc0d8401780e2007c002803d11c2213c00b80e1197208dc04488f880e3240400fc213007a01c400f804d00120196006823700d5007e038803d003e02a4004800d00d6019448540a9803e01c4004803d001a01ac032855b046e331c4b8876f07462a32032c55b0161007e0388009007a019442983e500120034035823710b2156c054851f10b6176c07b801e80cb002401e800d00d602e403288690746156c6638a8d0edd019600480648173002401e800d00d60f9411b855b02f901c605c8a12803f05dc1d183cf1c2e0514038824b1ab2007c10081ac80e30ca40cf837d00e20de205cc03d0012003405c806a80e30ca41a685cd048a01c43fb8125021902e60048953132222b42ae80b18a3e326a01ec03d01ae00f402480b10022234c45a8bfd021e213a01ec011017200f406388da807b07ec0088173117a231411b80fd0079031e008817301622384057884f1e261c242b640b9802205cc4708011016f02c446988b5046e195c05b88f915ee) (q (ReplayFast.packedGroup 6 0x2602028cea30001013e0008039009b0b4c0258ea70105012e35c8000808b3a9400040438a7201ba020c6b5000100fe2628000807b12f40438df1010210fa01ccca900dd00a646f865711dd0096503808d1145005603d810910d900462bd81870a4e0e540cb400f8ace132477a400d9916101a004c04f192202a2002c3e303f21d0416389088003001401e800d00a6004402c818507c607e40008387064e002435b80710d2a0f14007874106060b1c484804a801f000400680530012001401e86b700e20f1432b800f002a0e1c19387310f460d043a581ab017d003e00680090002003c029400980020cd40044011810a0034029800101ae0054007c161000a00f41c383270d6e26f40384001802600340298005007a0e3c000800d00a6001401e8181030a089402c4001801e007c002802500ca000402c8225191a3ab464281a71e1a012c0268107062e0144031824b053634ba000c057004a019400880010cd201a400a8563190a013401c86ff191200a41ad869d00a202f432382308073133400680530dee027c1518038805332140268069002a0f3402b8005007a32244d18bd7192e093402582b30cfa2b3c08d401180ae0f2c0214001800a00f4006805307c6003c00f80570d82133400a80290a3614b401c83f9002e31fc02880010e16086c07b841301fd000602b86c1002a158c26683cd0dfe3224008809713460d6c34e80410a9a05fc000402980ae003402986c1002a158c002803d07c60f3477d878b0ca6056401486ff19120d6c34e80bd007e004402083550c8e00061e68cb91526093407d80008083186c05e8005007a0f8c0fc80570d2a0c9417986c505b20142008c0570ac6322434e86ff06b6001401e83e303f21a5422283250d8a0b64008403f80ae158c644869d0c361bfc1ad80bd000a00f41f181f9079a1a541d08a9f088a01441928b1880530f340068053000a00f437b873b0f2e075c1b181830d220c94149835107420132012c00f00ae00340298005007a19bc293807300b20f8c1b3857b126219cc08a870b0e1a0eac2a08c890df21d84366869d03ae140c0148690801b009400f800d001e004a006c00d008201c2006c03f00ca001401e866f042600541e18327001a0e0c32b8ca50f461ea41d287390e6a1b340268479067e1a3402c828714f2089201fc213008201c400683a30026009400f8015194a1eb43678af9007d0106012808a807f05a400b4025800a00f40228013064e015c1098015079607dc020803f0d2a0094095805907c60c441638741198101161d1800c80831914012c10f000a00f4025800d074a015c1d180130cae0f1419383e10d2a0e0c02c81f9004a01440448044807f00341d2800505660014006803f007a3ab402c83e304b20e0c04880410cd20e8c009832706c21cec3998c8900e902461d2800c80eb015c002803d00260c9c1e28657194a02c4059801480832c4c7378dc90d5e1acc28c83e706120e8c20a403f84b2019401f8057001a0e0c002803d0cde060c39d83a31912004c6528213002900fe002803d0302063c0e9805880232a34028400d800a00f436e8e1500e200541e5800d003e32c46568013064e329432b8389137a1ea40ac87350d9a33340588239013a024405182c4801b385400a81f70dba01c42b183cb0d2a001401e8123002232b40098327194a195c3d487ad0f5e1cd43678ccd001a08e40c5819d00b20f8c78f835b0e8e014405e82c71b8d003670a80150dba01c46568013194a1e8c39c8005007a003401f83e1009500fe002803d0cde0c9c32b8389137a3bec1b181590a362112006c005007a19bc70a80150dba01c46418013064e195c1c48479137a3bec02c81590a36148c0fa803901320302002c0bb0026003402b80b51c2a005403a8059007e012c1f280050082329402987a30f5a339c0a28cf7190e1b3c028806509fa219c00b80f7097e026a006c0c700a600347138014801b007c00680c700a6004403a80590176004c35b8071194a1e8c6438cf7150a0192006c0110176004c02586b700e2329432b87ad15ee1b3c028830f06b6005c05e800c818f022c02040bf8abe005a045c08b003d01d664a8074817700140208cad00a502e61ca8012816b0e7c03ac053000a01060208e93002501a61018042808301c4325801507a20fa4325801501ae01641ce804d008201d40344041873a192c00a8041009626ac026831700a101d600f800f0026058400a856f02b2376a034c01f001e004c1c88075037a09fc03481b503a2146c2938181030a078c0e4803c80d3003c0098657078a1bd437b8c870e6632241a080b50e960c9429f8069150e012a05bc2bb0c1502461d28e64811b1ae41f883ef011a0ecc1d28090811b1314020808d07de0ecc1f88111198636aa048c0410222131455c8daa8083069401fc0b707e202dc6eb8ec70cee0244749836d009a00fc1278041027902de6eb86ab016e0db471e40b79bae1aac0644091873a3bbc77b83f080830e746d9403f812234e40208281007d02d60098089068502c60268089032502ae00b89970c3a26fa054c5df1bc502862b28cf4812714bc27581531d8902160048073801e01ca033cbc516a606fc5d7404782f2011c0df81cb1785011e5a781c31685010e3608014802f02840098043002e08940c08ea5128a341452e8563010a) (ReplayFast.packedGroup 6 0x28c046806e807f01c4070806516d900ee0468038804b005c0128012806f030c0354033815a000c070402d9d320bba013c0a9016900962b08024803b024c236400f80f20262006c00d001e01640288c06801b300c0408c0e801300d418f400581062d5a001c0950012020c03c800b015a000c037800500ca2d32001c00b00f20254001801f005600e2001c4d5001602543058079015a000c53d8cf2800700240058095010601e4056801f09aa13a40068405000602540588a6d169a007402b81291cb22d2a00ec4d50162155400e8c3880130024066400f96a2015c5a5400980f200e404a800b015a002423b80651501002604a800b00f202b427380c319e200e472483ef079e021c2cf80088017012c0674009815600240058b5300b23042004c0091811002e004800b001e018c0418c7d00d23192007c00b001e00fc098801e801f397c5c0400b8012002c0318b6b16ce00fc04780b1185a032427b80488017020c5bb400995ca0024005800f013a028c2308023004e33d403a80a48047028c02d400f80122b94007849101422b940168cf10932125c2cc80910066008c01b400f80160024572800f01422b9404880b118da155403684d518e5003e678800b0012127c24e800f0b320244636803300da31cc27384e9006f311c5d28c7918b231ec5dc863319260152007c49f00160024049800f004f026c636400f81c237ec01d8129003d002e0048ae516de170400784070162002c67d8cf50126124404f400f95ca11844a1813f00ed0026572800f00122dac0278b69004e2dd4016c4911a01009e004868516d5008e24884dc80130024284802309d2019c0214023801214145728cf2801317ec57282b70b322d845728cf109d22d640198b410162139c26a8e5916ea155459e8055093a1c440048b72801f2b940288023001e009c016859900be33c427480b109ce135401b8bb7037e0144029840915ca314c5ed8c7100fe396402a85f1173a1c446378c910609017e57282b6805b008c28484e900cd009e011805100a6319c572849109ba0632011c05100a617ec01680e118ce017c2cc817118ae12640518497174201bc6788c7504263114182871f0e4a333c01386db0ed2008c16b80f11715017e0298051005a319c57280b11aa900b657282b7008500a604180c680032ebc03380b1037a017c04a8093178a07045ff8001007e00a402480ad184a062413f82af056a2fc45f08d85005a1c7c667867f0ed22e0416b873c8003019c314800101c5017e5e281c31839000602f80350001000e05881fb068e084423e80ee8003000c00040e3984a304402b8c0881c300fc04240df9b0e34aa06ec5eb1751003604e8201194d0006006800081b71a8c000407780ee0002021c043000100f601e80008143028400040af815e000206cc1db0001035e0d2800081a7049c00040d182720002067cebf000103363d080008037006c00040cb9cd60002064c4eb0001031e6548000818715a400040c1887e000205fc63b000102f635f80008177369c00040b7898e000205ac631000102ce68780008163159400040a989820002051c4bd0001027e2c88000813b159c000409b80da31ca04ccdd30001025e1a48000812b14dc00040938a5e0002048ccfb001637ea002c005003d023e2e08cba811b0b4c000408b8b820902044c18500e22672043c00f168a0a645a84005800a005a042cd670001020e2c6800080cb00ac00f406380ca020c031806916d5020e5b3805318c101965b78c7300ca318a040c0691699003621b84e9001a107203fcc6718be313c5ea403980021ae401c407b97f204dc5a440798a72000203bc43f00eb170469340739d52000200ac0f100290016259800480e314b4002406d885e0012034c42b00090196214800480c7109c0024059884a001202bc4230009014e219800480a310c4002404f885a0012026c5fd000901260c586a700d500be16683cf077900ae03b8004802b167c00a8007170100a622d80b6804b1dac0b08b04801f01e4002c00100560004682800f00b2015c0278001008a24fc01483c303ce1dac0b083950a8615841028a4b017a009401789e1079e013450382cd19920254175823905ca0c9419e87310e6e001437d8a3300a601246778092809b003c0278045127e00a40f3876b0ac2292c1ca816100ae01340004025801e013c022893f0052079c3b5856114960e540b0805700020094026c3e5048619cc527402980b200042b2802900a22242014c0010d720164022893f009e28841ad8af9143602f4000804d0aca003c02b80290a5e28740c384bd1b76135403f8dd1036e2b52014c059008a24fc0278a2115f2286c1d68000801f01340008059008a24fc027800f1a0a23bc425880f119e0f3c73586690d7201bc01483eb07063bec28d83ac801f0134037800f0001016674980011dfa1ae46828a3300ae0134751806d00d5015e000804d117e013c022893f00ae26040f3808f12d9015e00086bb00ae03d44b6405780021aec02688bf009e011449f83c30ed605842b0820512f60bfc4af80c300ae21aa027ccd7009d015e7808000809f000435c804e80a3131477a404f80ae25fc00085650b2a014402786fd190e000466e84c500d62774502405780560002027c0010d72013a029c04d008a24fc4778a4f0a4e0a3c0c08187044a))) (q (q (ReplayFast.packedGroup 4 0x19941268e128013003c1018027002e027400480210079005e101803f0096005c0208b84801f009c0078023005a0234037802b00e208640148b51002e009402682ab137e016c38086f901123a4c4d6402581720092014c02d00520234037802b00e2080c30580dd00ea2ea42f68cbd00a212b42348037048e0af41c183a1004900a61e78028805b02341e7820300d200a6678802c804700a4046806f005601c405f86250186139c58b8b4e801f02dc0518219001e0264036804f00ea0154068805f0132028c029848d004600e40158a6c80ab0154251800c809f1184051804f0042025a036c6451bae034c06085f50a0e1d92035c03500cd002e00580de803b002c00e406980160fda00fc07b003d019e0058d4c807b002c01e401580160052015c02b003d019618c801e806300c400f4063801606ca02fc00b03b1016e57c801e80b304cc00f4057801625da02ac00b054d014e094801e80a3002c581404f801609b2024c00b014d010e07c801e8083031400f403f801603c201bc00b01d9008604c861b00420ada014c0a90081007e005801e8013028c05d4007808a252a000c0cf019a01cc01486ed179201e427384e901b60024051801d00de33c401b8001030e03540034029807e01e406684e9003200a4037401980322f2201fc0cd007e) (ReplayFast.packedGroup 3 0xba000c0010012358c0078099017a0052007cc8d03fa02c40428e61001702c400181bd0a9e13343ee40039d2602c4007839d0006027c0548007073a000c005400f8012001c0dd83f10106004c1ca801e801701c40158b4e8013012c00d84e9005601c45b68007800e02a405a8007837a007400380cb113e364401a8b1700ce0342003c1bd000e00740058033073a37040de805d006a0122003c1bd004e01ac6464001807600240228007037a086406b804b019602bc06c892900e20004021850b00ae2e8a003c1bd0432001c0c38cd701ae012c06580b312a624a45e486690c7a06dc1b7801100ca01f41ba80131242)) (q (ReplayFast.packedGroup 1 0xac058800b1cb2022c002800c8007000404980030012001c0de81b700960062000c0091ac6000c0de800f000e011c04c80630062000402c805700c2) (ReplayFast.packedGroup 0 0xec0008095000632340fe8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23691 : (runProg 6 (evenMask 217) (s23691,get4 s23691 0) p23691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h80 h96 h98 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4330,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5528 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1754 98),(R (R Z7442 u16 16) u80 80),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2670⟩,⟨⟨Z165,Z4804,Z165,Z165⟩,⟨(R u24 Z990 24),(R Z6026 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u98 Z1962 98),(R u60 Z3061 60)⟩,⟨⟨Z328,(R (R Z5052 u56 56) u120 120),Z328,Z328⟩,⟨(R u24 Z1158 24),Z6414,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2212,Z3454⟩,⟨⟨Z512,Z5275,Z512,Z512⟩,⟨(R Z1412 u95 95),(R (R Z6941 u16 16) u80 80),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R Z2456 u64 64),Z3799⟩⟩,⟨⟨⟨Z35,Z4495,Z35,Z35⟩,⟨(R Z748 u16 16),Z5615,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1823,(R (R Z7472 u16 16) u80 80),Z1823,Z1823⟩,Z2770⟩,⟨⟨Z186,(R (R Z4864 u56 56) u120 120),Z186,Z186⟩,⟨(R u24 Z1006 24),(R Z6098 u64 64),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u103 Z2019 103),Z3195⟩,⟨⟨Z347,(R (R Z5098 u56 56) u120 120),Z347,Z347⟩,⟨(R (R u24 Z1224 24) u56 56),Z6594,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,Z2249,Z3501⟩,⟨⟨Z547,Z5338,Z547,Z547⟩,⟨(R u96 Z1450 96),Z7153,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2508 113),Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4735,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z906,Z5696,Z906,Z906⟩,⟨Z1851,(R Z7500 u64 64),Z1851,Z1851⟩,(R u127 Z2831 127)⟩,⟨⟨Z256,Z4931,Z256,Z256⟩,⟨(R Z1038 u88 88),Z6202,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u103 Z2061 103),Z3319⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5159,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z6759,Z1330,Z1330⟩,(R u45 Z2298 45),Z3589⟩,⟨⟨Z568,Z5418,Z568,Z568⟩,⟨(R u29 Z1505 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 (R u98 Z2551 98) 113),Z4063⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4766,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z957,Z5855,Z957,Z957⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7777,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2990⟩,⟨⟨Z289,(R (R Z4987 u56 56) u120 120),Z289,Z289⟩,⟨Z1114,(R (R Z6322 u16 16) u80 80),Z1114,Z1114⟩,(R u106 (R u98 Z2173 98) 106),Z3373⟩,⟨⟨Z471,Z5213,Z471,Z471⟩,⟨Z1382,Z6813,Z1382,Z1382⟩,(R u45 Z2338 45),Z3719⟩,⟨⟨Z600,Z5471,Z600,Z600⟩,⟨(R u29 Z1564 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2589 49),(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4355 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R Z5555 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,(R (R Z7456 u16 16) u80 80),Z1765,Z1765⟩,(R Z2678 u124 124)⟩,⟨⟨Z173,Z4816,Z173,Z173⟩,⟨(R u24 Z994 24),(R (R Z6042 u16 16) u80 80),(R u24 Z994 24),(R u24 Z994 24)⟩,(R u98 Z1967 98),(R u60 Z3068 60)⟩,⟨⟨Z332,Z5068,Z332,Z332⟩,⟨Z1187,Z6434,Z1187,Z1187⟩,Z2224,Z3460⟩,⟨⟨Z522,(R (R Z5299 u56 56) u120 120),Z522,Z522⟩,⟨(R u60 Z1417 60),Z6956,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2460 u16 16) u64 64),Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4583,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5638,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1827,Z1827⟩,Z2780⟩,⟨⟨Z190,(R (R Z4890 u56 56) u120 120),Z190,Z190⟩,⟨Z1017,Z6114,Z1017,Z1017⟩,(R (R u103 Z2027 103) u111 111),(R Z3209 u125 125)⟩,⟨⟨Z357,(R (R Z5111 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1281 93),Z6614,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2259 60),Z3545⟩,⟨⟨Z554,Z5357,Z554,Z554⟩,⟨(R u29 Z1468 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2515 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,(R (R Z5757 u56 56) u120 120),Z922,Z922⟩,⟨(R u98 Z1855 98),Z7554,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u113 Z2921 113)⟩,⟨⟨Z267,Z4942,Z267,Z267⟩,⟨(R u29 Z1044 29),Z6242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2071,Z3328⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5178,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1347,(R (R Z6782 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨Z579,Z5437,Z579,Z579⟩,⟨(R u29 Z1509 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),Z4087⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z968,Z5958,Z968,Z968⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7799,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2999⟩,⟨⟨Z293,Z5000,Z293,Z293⟩,⟨Z1140,(R (R Z6342 u16 16) u80 80),Z1140,Z1140⟩,(R u106 (R u98 Z2177 98) 106),Z3384⟩,⟨⟨Z488,Z5230,Z488,Z488⟩,⟨Z1390,Z6858,Z1390,Z1390⟩,(R u109 Z2358 109),Z3741⟩,⟨⟨Z611,Z5494,Z611,Z611⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R (R Z7412 u16 16) u80 80),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2603 113),(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),(R (R Z5577 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1791 u39 39),(R (R Z7463 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z177,Z4828,Z177,Z177⟩,⟨Z998,Z6066,Z998,Z998⟩,(R u103 Z2004 103),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u103 Z336 103),Z5083,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R Z1196 u88 88) u95 95),Z6518,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R Z2236 u111 111),Z3488⟩,⟨⟨Z536,(R (R Z5308 u56 56) u120 120),Z536,Z536⟩,⟨Z1427,(R (R Z7075 u16 16) u80 80),Z1427,Z1427⟩,(R (R Z2483 u80 80) u111 111),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4679 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z7484 u16 16) u80 80),Z1837,Z1837⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z195 1),Z4909,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,Z6142,Z1024,Z1024⟩,Z2041,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z365 24),Z5122,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1299 93),Z6662,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u106 Z2270 106),Z3563⟩,⟨⟨Z558,(R (R Z5378 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2522,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z931,(R (R Z5779 u56 56) u120 120),Z931,Z931⟩,⟨(R u98 Z1859 98),Z7605,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2942 u125 125)⟩,⟨⟨Z276,Z4961,Z276,Z276⟩,⟨(R u93 Z1077 93),Z6270,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u106 Z2116 106) 109),Z3339⟩,⟨⟨(R u65 Z440 65),Z5185,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z6787 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2324 109),Z3645⟩,⟨⟨(R Z586 u16 16),Z5445,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z7346,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,Z2575,(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨Z150,Z4782,Z150,Z150⟩,⟨Z979,Z5978,Z979,Z979⟩,⟨(R Z1946 u34 34),Z7809,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u127 Z3037 127)⟩,⟨⟨Z297,Z5023,Z297,Z297⟩,⟨(R Z1145 u88 88),Z6374,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u106 (R u98 Z2182 98) 106),Z3417⟩,⟨⟨Z497,(R (R Z5243 u56 56) u120 120),Z497,Z497⟩,⟨Z1400,(R Z6873 u64 64),Z1400,Z1400⟩,(R u109 Z2363 109),Z3760⟩,⟨⟨Z615,(R (R Z5504 u56 56) u120 120),Z615,Z615⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R (R Z7418 u16 16) u80 80),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2613 113),(R (R Z4298 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4454 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z5596,Z724,Z724⟩,⟨(R u103 Z1808 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z182,Z4840,Z182,Z182⟩,⟨(R u24 Z1002 24),Z6082,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u103 Z2010 103),(R Z3180 u64 64)⟩,⟨⟨Z343,Z5090,Z343,Z343⟩,⟨(R u24 Z1204 24),Z6574,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R Z2241 u111 111),Z3495⟩,⟨⟨Z543,Z5328,Z543,Z543⟩,⟨(R u96 Z1440 96),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2497 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4714 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R Z5676 u56 56) u120 120),Z883,Z883⟩,⟨(R u98 Z1847 98),Z7490,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨(R u65 Z233 65),Z4921,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,Z6162,Z1031,Z1031⟩,(R (R Z2053 u39 39) u56 56),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z380,Z5133,Z380,Z380⟩,⟨Z1322,(R (R Z6716 u16 16) u80 80),Z1322,Z1322⟩,(R u106 Z2281 106),Z3572⟩,⟨⟨Z562,(R (R Z5404 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1494 93),Z7278,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2529 49),Z4031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4755,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R (R Z5807 u56 56) u120 120),Z936,Z936⟩,⟨Z1863,Z7618,Z1863,Z1863⟩,(R u106 Z2978 106)⟩,⟨⟨Z285,Z4974,Z285,Z285⟩,⟨Z1105,(R (R Z6298 u16 16) u80 80),Z1105,Z1105⟩,(R u106 Z2166 106),Z3353⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨Z1360,Z6801,Z1360,Z1360⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨(R Z591 u16 16),Z5464,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2579 49),Z4130⟩⟩,⟨⟨⟨Z161,Z4793,Z161,Z161⟩,⟨Z985,Z6002,Z985,Z985⟩,⟨Z1954,Z7833,Z1954,Z1954⟩,(R u127 Z3044 127)⟩,⟨⟨Z308,(R (R Z5043 u56 56) u120 120),Z308,Z308⟩,⟨(R u24 Z1153 24),Z6390,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z2198,Z3434⟩,⟨⟨(R u106 Z503 106),(R (R Z5254 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1407 u95 95),(R (R Z6886 u16 16) u80 80),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u45 Z2386 45),Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z7436 u16 16) u80 80),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u113 Z2617 113),Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4334,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z671,Z5530,Z671,Z671⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z7453 u16 16) u80 80),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z166,(R (R Z4809 u56 56) u120 120),Z166,Z166⟩,⟨Z991,Z6030,Z991,Z991⟩,(R u98 Z1963 98),(R u60 Z3062 60)⟩,⟨⟨Z329,Z5058,Z329,Z329⟩,⟨Z1160,Z6418,Z1160,Z1160⟩,Z2214,Z3455⟩,⟨⟨Z513,Z5279,Z513,Z513⟩,⟨Z1413,(R (R Z6944 u16 16) u80 80),Z1413,Z1413⟩,(R Z2457 u16 16),Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4498 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z771 u80 80) u95 95),Z5619,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1824,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1824,Z1824⟩,Z2777⟩,⟨⟨Z187,Z4866,Z187,Z187⟩,⟨(R u24 Z1007 24),Z6102,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u103 Z2022 103),(R Z3205 u125 125)⟩,⟨⟨Z353,Z5100,Z353,Z353⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),(R Z6598 u64 64),(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,(R u60 Z2250 60),Z3503⟩,⟨⟨Z548,Z5347,Z548,Z548⟩,⟨(R u96 Z1451 96),(R Z7157 u64 64),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2510 113),Z3873⟩⟩,⟨⟨⟨Z88,Z4736,Z88,Z88⟩,⟨Z907,(R (R Z5698 u56 56) u120 120),Z907,Z907⟩,⟨Z1852,Z7516,Z1852,Z1852⟩,(R u103 Z2832 103)⟩,⟨⟨Z261,(R (R Z4933 u56 56) u120 120),Z261,Z261⟩,⟨(R Z1040 u88 88),Z6210,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u103 Z2063 103),Z3320⟩,⟨⟨(R Z401 u80 80),Z5160,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1333,(R (R Z6764 u16 16) u80 80),Z1333,Z1333⟩,(R u45 Z2300 45),Z3591⟩,⟨⟨Z569,Z5426,Z569,Z569⟩,⟨(R u29 Z1506 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2552 113),Z4071⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4768,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,(R (R Z5858 u56 56) u120 120),Z959,Z959⟩,⟨(R u109 Z1905 109),Z7782,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u106 Z2991 106)⟩,⟨⟨Z290,Z4992,Z290,Z290⟩,⟨Z1127,(R (R Z6326 u16 16) u80 80),Z1127,Z1127⟩,(R u106 Z2174 106),Z3375⟩,⟨⟨Z476,Z5217,Z476,Z476⟩,⟨Z1383,Z6815,Z1383,Z1383⟩,(R u45 Z2339 45),Z3733⟩,⟨⟨Z605,Z5476,Z605,Z605⟩,⟨(R u29 Z1565 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2590 49),(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z5557,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u39 39),(R (R Z7459 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z174,Z4820,Z174,Z174⟩,⟨(R u24 Z995 24),Z6046,(R u24 Z995 24),(R u24 Z995 24)⟩,(R u98 Z1968 98),(R u60 Z3072 60)⟩,⟨⟨(R u103 Z333 103),(R (R Z5069 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1190,Z6438,Z1190,Z1190⟩,Z2225,Z3462⟩,⟨⟨Z524,Z5301,Z524,Z524⟩,⟨Z1421,Z7017,Z1421,Z1421⟩,(R (R Z2461 u16 16) u64 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4607 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z7480 u16 16) u80 80),Z1828,Z1828⟩,(R Z2781 u120 120)⟩,⟨⟨Z191,(R (R Z4894 u56 56) u120 120),Z191,Z191⟩,⟨Z1018,Z6118,Z1018,Z1018⟩,(R (R u103 Z2028 103) u111 111),(R u127 Z3242 127)⟩,⟨⟨(R u24 Z359 24),Z5113,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1286 93),Z6630,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2261 60),Z3546⟩,⟨⟨Z555,Z5358,Z555,Z555⟩,⟨(R u29 Z1469 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2517 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5759,Z926,Z926⟩,⟨(R u98 Z1856 98),(R Z7556 u64 64),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u113 Z2933 113)⟩,⟨⟨Z268,Z4947,Z268,Z268⟩,⟨(R u29 Z1057 29),Z6258,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R Z2082 u120 120),Z3331⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5179 u56 56) u120 120),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1348,(R (R Z6784 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2315 109),Z3620⟩,⟨⟨Z580,Z5438,Z580,Z580⟩,⟨(R u29 Z1510 29),Z7321,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 (R u98 Z2556 98) 113),Z4099⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z5962,Z969,Z969⟩,⟨Z1924,(R Z7802 u64 64),Z1924,Z1924⟩,(R u60 Z3003 60)⟩,⟨⟨Z294,Z5015,Z294,Z294⟩,⟨(R Z1142 u88 88),Z6350,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u106 (R u98 Z2179 98) 106),Z3385⟩,⟨⟨(R u106 Z489 106),(R (R Z5231 u56 56) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,Z6864,Z1394,Z1394⟩,(R u109 (R u106 Z2360 106) 109),Z3756⟩,⟨⟨(R Z612 u80 80),(R (R Z5495 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z7415 u16 16) u80 80),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u113 Z2604 113),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4387,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),(R (R Z5582 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1796 103),(R (R Z7464 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z178,Z4829,Z178,Z178⟩,⟨Z999,Z6070,Z999,Z999⟩,(R u103 Z2006 103),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z340,(R (R Z5084 u56 56) u120 120),Z340,Z340⟩,⟨(R (R Z1198 u88 88) u95 95),Z6522,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R Z2237 u111 111),Z3489⟩,⟨⟨Z539,Z5313,Z539,Z539⟩,⟨(R u60 Z1428 60),(R (R Z7077 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2484 u80 80) u111 111),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4687,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5668 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R (R Z7486 u16 16) u80 80),Z1838,Z1838⟩,Z2785⟩,⟨⟨(R u65 Z221 65),Z4912,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,Z6146,Z1025,Z1025⟩,Z2043,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨Z366,(R (R Z5123 u56 56) u120 120),Z366,Z366⟩,⟨Z1304,Z6666,Z1304,Z1304⟩,(R u106 Z2272 106),Z3564⟩,⟨⟨Z559,(R (R Z5386 u56 56) u120 120),Z559,Z559⟩,⟨(R u93 Z1486 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2523 49),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4751,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R (R Z5784 u56 56) u120 120),Z932,Z932⟩,⟨(R u98 Z1860 98),Z7607,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2946⟩,⟨⟨Z277,(R (R Z4962 u56 56) u120 120),Z277,Z277⟩,⟨(R u93 Z1083 93),Z6278,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z3341⟩,⟨⟨(R u65 Z446 65),(R (R Z5188 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z6788 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2326 109),Z3649⟩,⟨⟨(R Z587 u16 16),Z5448,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z7347,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u49 Z2576 49),Z4114⟩⟩,⟨⟨⟨Z152,Z4784,Z152,Z152⟩,⟨Z980,Z5986,Z980,Z980⟩,⟨Z1948,Z7818,Z1948,Z1948⟩,(R u127 Z3038 127)⟩,⟨⟨Z298,(R (R Z5025 u56 56) u120 120),Z298,Z298⟩,⟨Z1146,Z6378,Z1146,Z1146⟩,(R u106 Z2185 106),Z3422⟩,⟨⟨(R u106 Z498 106),Z5245,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1401,Z6874,Z1401,Z1401⟩,(R u109 Z2364 109),Z3762⟩,⟨⟨(R Z616 u80 80),Z5512,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7419 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z5608,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1809 103),(R (R Z7468 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734⟩,⟨⟨Z183,(R (R Z4845 u56 56) u120 120),Z183,Z183⟩,⟨Z1003,Z6086,Z1003,Z1003⟩,(R u103 Z2013 103),(R Z3181 u64 64)⟩,⟨⟨(R u103 Z344 103),Z5092,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1207 24),Z6578,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2242,Z3496⟩,⟨⟨Z544,Z5330,Z544,Z544⟩,⟨Z1442,Z7145,Z1442,Z1442⟩,(R u49 Z2505 49),Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4715 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z894,Z5678,Z894,Z894⟩,⟨(R u98 Z1848 98),Z7495,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z244,Z4923,Z244,Z244⟩,⟨Z1035,Z6170,Z1035,Z1035⟩,(R u103 Z2057 103),(R u96 Z3306 96)⟩,⟨⟨Z383,(R (R Z5134 u56 56) u120 120),Z383,Z383⟩,⟨Z1327,(R (R Z6733 u16 16) u80 80),Z1327,Z1327⟩,(R u106 Z2283 106),Z3574⟩,⟨⟨Z563,(R (R Z5408 u56 56) u120 120),Z563,Z563⟩,⟨(R u93 Z1496 93),(R Z7291 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2531 49),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,Z5809,Z941,Z941⟩,⟨Z1864,(R Z7622 u64 64),Z1864,Z1864⟩,Z2979⟩,⟨⟨Z286,(R (R Z4975 u56 56) u120 120),Z286,Z286⟩,⟨(R u24 Z1107 24),(R (R Z6306 u16 16) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u106 (R u98 Z2170 98) 106),Z3357⟩,⟨⟨Z460,Z5203,Z460,Z460⟩,⟨Z1368,Z6803,Z1368,Z1368⟩,(R u45 Z2332 45),Z3689⟩,⟨⟨Z593,Z5467,Z593,Z593⟩,⟨(R u93 Z1534 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2586 49),Z4134⟩⟩,⟨⟨⟨Z162,(R (R Z4795 u56 56) u120 120),Z162,Z162⟩,⟨Z986,Z6006,Z986,Z986⟩,⟨(R u98 Z1956 98),Z7834,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R Z3049 u124 124)⟩,⟨⟨Z321,Z5045,Z321,Z321⟩,⟨(R u24 Z1154 24),Z6394,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2199,Z3437⟩,⟨⟨(R u106 Z504 106),Z5268,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1408 u95 95),(R (R Z6932 u16 16) u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u45 Z2395 45),Z3774⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5522,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1751 98),(R (R Z7437 u16 16) u80 80),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2628,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4345,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),(R (R Z5547 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z7454 u16 16) u80 80),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z167,Z4811,Z167,Z167⟩,⟨Z992,Z6034,Z992,Z992⟩,Z1964,(R u60 Z3066 60)⟩,⟨⟨(R u103 Z330 103),Z5064,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1167,Z6422,Z1167,Z1167⟩,Z2217,Z3456⟩,⟨⟨Z518,(R (R Z5281 u56 56) u120 120),Z518,Z518⟩,⟨Z1415,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1415,Z1415⟩,(R (R Z2458 u16 16) u64 64),Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4507,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z5621 u56 56) u120 120),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1825,(R (R Z7474 u16 16) u80 80),Z1825,Z1825⟩,Z2778⟩,⟨⟨Z188,(R (R Z4872 u56 56) u120 120),Z188,Z188⟩,⟨(R u24 Z1008 24),Z6106,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R (R u103 Z2024 103) u111 111),(R Z3207 u125 125)⟩,⟨⟨Z354,Z5102,Z354,Z354⟩,⟨Z1254,Z6602,Z1254,Z1254⟩,Z2251,Z3505⟩,⟨⟨Z550,(R (R Z5348 u56 56) u120 120),Z550,Z550⟩,⟨(R u96 Z1456 96),Z7158,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2511 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z5700,Z920,Z920⟩,⟨Z1853,Z7547,Z1853,Z1853⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z262,Z4935,Z262,Z262⟩,⟨(R Z1041 u88 88),(R (R Z6234 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u103 Z2065 103),Z3323⟩,⟨⟨(R Z402 u88 88),(R (R Z5161 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1335,(R (R Z6779 u16 16) u80 80),Z1335,Z1335⟩,(R u45 Z2303 45),Z3593⟩,⟨⟨Z573,(R (R Z5427 u56 56) u120 120),Z573,Z573⟩,⟨(R u29 Z1507 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2553 113),Z4073⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,(R (R Z5864 u56 56) u120 120),Z960,Z960⟩,⟨(R u109 Z1906 109),(R Z7790 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u106 Z2992 106)⟩,⟨⟨Z291,Z4997,Z291,Z291⟩,⟨Z1128,(R (R Z6330 u16 16) u80 80),Z1128,Z1128⟩,(R u106 Z2175 106),Z3378⟩,⟨⟨(R Z483 u42 42),(R (R Z5218 u56 56) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1384,(R Z6817 u64 64),Z1384,Z1384⟩,(R u109 (R u106 Z2356 106) 109),Z3735⟩,⟨⟨Z606,(R (R Z5477 u56 56) u120 120),Z606,Z606⟩,⟨(R u29 Z1567 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4370,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,(R (R Z5573 u56 56) u120 120),Z696,Z696⟩,⟨(R Z1788 u39 39),(R (R Z7461 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z175,(R (R Z4822 u56 56) u120 120),Z175,Z175⟩,⟨(R u24 Z996 24),Z6050,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u98 Z1969 98),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z334,Z5071,Z334,Z334⟩,⟨Z1193,Z6498,Z1193,Z1193⟩,Z2229,Z3463⟩,⟨⟨Z529,(R (R Z5303 u56 56) u120 120),Z529,Z529⟩,⟨(R u60 Z1422 60),(R (R Z7069 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2478,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5641,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1835,(R (R Z7481 u16 16) u80 80),Z1835,Z1835⟩,(R Z2782 u120 120)⟩,⟨⟨Z192,(R (R Z4899 u56 56) u120 120),Z192,Z192⟩,⟨Z1019,Z6134,Z1019,Z1019⟩,(R (R u103 Z2029 103) u111 111),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z360,Z5118,Z360,Z360⟩,⟨(R u93 Z1292 93),Z6638,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2262 60),Z3547⟩,⟨⟨Z556,(R (R Z5359 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2519 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R (R Z5775 u56 56) u120 120),Z927,Z927⟩,⟨(R u98 Z1857 98),(R Z7565 u64 64),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u113 Z2934 113)⟩,⟨⟨Z270,(R (R Z4948 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1070 93),Z6262,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 (R u106 Z2110 106) 109),Z3333⟩,⟨⟨(R u1 Z408 1),Z5181,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R (R Z6785 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2317 109),Z3642⟩,⟨⟨Z581,(R (R Z5439 u56 56) u120 120),Z581,Z581⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z7331 u64 64),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u113 Z2557 113),Z4103⟩⟩,⟨⟨⟨Z139,Z4775,Z139,Z139⟩,⟨Z970,(R (R Z5970 u16 16) u80 80),Z970,Z970⟩,⟨Z1940,Z7803,Z1940,Z1940⟩,(R u60 Z3008 60)⟩,⟨⟨Z295,(R (R Z5017 u56 56) u120 120),Z295,Z295⟩,⟨(R Z1143 u88 88),Z6358,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u106 (R u98 Z2180 98) 106),Z3388⟩,⟨⟨(R u106 Z492 106),Z5237,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,(R Z6868 u64 64),Z1395,Z1395⟩,(R u109 (R u106 Z2361 106) 109),Z3758⟩,⟨⟨(R Z613 u80 80),(R (R Z5499 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z7416 u16 16) u80 80),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u113 Z2605 113),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4435,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z5589,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z7465 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z179,(R (R Z4834 u56 56) u120 120),Z179,Z179⟩,⟨(R u24 Z1000 24),Z6074,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u103 Z2007 103),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u103 Z341 103),Z5088,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z6530 u64 64),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R Z2238 u111 111),Z3491⟩,⟨⟨Z541,Z5322,Z541,Z541⟩,⟨(R u60 Z1429 60),(R (R Z7078 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2485 u80 80) u111 111),Z3858⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4695 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5674,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1845 98),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4917 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1029,Z6154,Z1029,Z1029⟩,Z2045,(R u127 Z3293 127)⟩,⟨⟨(R u24 Z369 24),Z5125,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1307,Z6690,Z1307,Z1307⟩,Z2277,Z3566⟩,⟨⟨Z560,Z5388,Z560,Z560⟩,⟨(R u93 Z1487 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2524 49),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4753,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,(R (R Z5803 u56 56) u120 120),Z933,Z933⟩,⟨Z1861,(R Z7611 u64 64),Z1861,Z1861⟩,(R u60 Z2957 60)⟩,⟨⟨Z281,Z4969,Z281,Z281⟩,⟨Z1091,(R Z6290 u64 64),Z1091,Z1091⟩,(R u106 (R u98 Z2164 98) 106),Z3351⟩,⟨⟨(R u65 Z447 65),Z5194,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z6791 u16 16) u80 80),Z1358,Z1358⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3651⟩,⟨⟨(R Z588 u16 16),Z5449,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1531 93),Z7372,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2577 49),Z4115⟩⟩,⟨⟨⟨Z158,Z4785,Z158,Z158⟩,⟨Z983,Z5994,Z983,Z983⟩,⟨(R Z1949 u34 34),Z7823,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u127 Z3042 127)⟩,⟨⟨Z299,Z5027,Z299,Z299⟩,⟨(R Z1147 u88 88),Z6382,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2189,Z3432⟩,⟨⟨(R u106 Z500 106),Z5249,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1402,Z6875,Z1402,Z1402⟩,(R u109 Z2365 109),Z3763⟩,⟨⟨(R Z617 u80 80),Z5516,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7420 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113),Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z5611,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1815 u97 97),(R (R Z7469 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2754⟩,⟨⟨Z184,Z4847,Z184,Z184⟩,⟨Z1004,Z6090,Z1004,Z1004⟩,(R u103 Z2015 103),(R Z3182 u64 64)⟩,⟨⟨(R u103 Z345 103),Z5093,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1213 24),Z6586,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2247,Z3498⟩,⟨⟨Z545,Z5335,Z545,Z545⟩,⟨(R u96 Z1444 96),Z7147,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2506 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,Z5693,Z904,Z904⟩,⟨Z1849,Z7496,Z1849,Z1849⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R Z1036 u88 88),Z6178,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u103 Z2058 103),Z3317⟩,⟨⟨Z386,Z5136,Z386,Z386⟩,⟨Z1328,Z6743,Z1328,Z1328⟩,(R Z2293 u124 124),Z3575⟩,⟨⟨Z565,Z5410,Z565,Z565⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z7294 u16 16) u80 80),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R u113 Z2549 113),Z4055⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,(R (R Z5812 u56 56) u120 120),Z953,Z953⟩,⟨Z1869,(R Z7631 u64 64),Z1869,Z1869⟩,(R u106 Z2982 106)⟩,⟨⟨Z287,Z4977,Z287,Z287⟩,⟨(R u24 Z1108 24),(R (R Z6314 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u106 (R u98 Z2171 98) 106),Z3359⟩,⟨⟨Z465,(R (R Z5204 u56 56) u120 120),Z465,Z465⟩,⟨Z1380,(R Z6805 u64 64),Z1380,Z1380⟩,(R u45 Z2333 45),Z3691⟩,⟨⟨Z594,Z5468,Z594,Z594⟩,⟨(R u93 Z1535 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2587 49),Z4138⟩⟩,⟨⟨⟨Z163,Z4799,Z163,Z163⟩,⟨Z988,Z6014,Z988,Z988⟩,⟨(R u98 Z1957 98),(R Z7836 u64 64),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z322 u39 39),(R (R Z5047 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1155 24),(R Z6398 u64 64),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2209,Z3451⟩,⟨⟨(R u106 Z505 106),Z5271,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1409 u95 95),(R (R Z6938 u16 16) u80 80),(R Z1409 u95 95),(R Z1409 u95 95)⟩,Z2435,Z3793⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5523,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z7438 u16 16) u80 80),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u60 Z2648 60),Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4354 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),Z5549,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z7455 u16 16) u80 80),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R Z2677 u120 120)⟩,⟨⟨Z172,Z4813,Z172,Z172⟩,⟨Z993,Z6038,Z993,Z993⟩,Z1966,(R u60 Z3067 60)⟩,⟨⟨Z331,Z5067,Z331,Z331⟩,⟨Z1186,Z6426,Z1186,Z1186⟩,Z2223,Z3458⟩,⟨⟨Z519,Z5283,Z519,Z519⟩,⟨Z1416,Z6951,Z1416,Z1416⟩,(R (R Z2459 u16 16) u64 64),Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4571,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z5623,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1826,(R (R Z7477 u16 16) u80 80),Z1826,Z1826⟩,Z2779⟩,⟨⟨Z189,Z4874,Z189,Z189⟩,⟨Z1009,(R (R Z6110 u16 16) u80 80),Z1009,Z1009⟩,(R (R u103 Z2025 103) u111 111),(R Z3208 u125 125)⟩,⟨⟨(R u24 Z356 24),Z5110,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),Z6606,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2252 60),Z3506⟩,⟨⟨Z551,Z5354,Z551,Z551⟩,⟨(R Z1463 u124 124),(R (R Z7173 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2514 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4738,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,(R (R Z5703 u56 56) u120 120),Z921,Z921⟩,⟨Z1854,Z7552,Z1854,Z1854⟩,Z2893⟩,⟨⟨Z263,Z4938,Z263,Z263⟩,⟨Z1042,Z6238,Z1042,Z1042⟩,Z2067,Z3325⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5163,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1344,(R (R Z6780 u16 16) u80 80),Z1344,Z1344⟩,(R u45 Z2312 45),Z3596⟩,⟨⟨Z574,Z5433,Z574,Z574⟩,⟨(R u29 Z1508 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 (R u98 Z2554 98) 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4770,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z5954,Z967,Z967⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7798,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2994 u124 124)⟩,⟨⟨Z292,(R (R Z4998 u56 56) u120 120),Z292,Z292⟩,⟨Z1139,(R (R Z6334 u16 16) u80 80),Z1139,Z1139⟩,(R u106 (R u98 Z2176 98) 106),Z3382⟩,⟨⟨Z486,Z5225,Z486,Z486⟩,⟨Z1385,Z6851,Z1385,Z1385⟩,(R u109 Z2357 109),Z3739⟩,⟨⟨Z607,Z5479,Z607,Z607⟩,⟨(R u96 Z1645 96),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2602 113),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z5575,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,(R (R Z7462 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2682 49)⟩,⟨⟨Z176,Z4824,Z176,Z176⟩,⟨Z997,Z6058,Z997,Z997⟩,Z1974,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u103 Z335 103),Z5079,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1195 u88 88) u95 95),Z6510,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,Z2235,Z3467⟩,⟨⟨Z531,Z5305,Z531,Z531⟩,⟨(R u60 Z1423 60),(R (R Z7074 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R Z2482 u111 111),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5643 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1836,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1836,Z1836⟩,(R Z2783 u120 120)⟩,⟨⟨Z193,Z4904,Z193,Z193⟩,⟨Z1023,Z6138,Z1023,Z1023⟩,Z2030,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u24 Z363 24),Z5121,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1293 93),Z6658,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2269 106),Z3550⟩,⟨⟨Z557,Z5376,Z557,Z557⟩,⟨(R u29 Z1483 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 (R Z2521 u97 97) 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4747 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,Z5777,Z930,Z930⟩,⟨(R u98 Z1858 98),Z7582,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u113 Z2939 113)⟩,⟨⟨Z275,Z4956,Z275,Z275⟩,⟨(R u93 Z1076 93),Z6266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u106 Z2115 106) 109),Z3337⟩,⟨⟨(R u65 Z434 65),(R (R Z5183 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z6786 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2322 109),Z3644⟩,⟨⟨Z585,Z5441,Z585,Z585⟩,⟨(R u96 (R u93 Z1528 93) 96),Z7345,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u113 (R u98 Z2558 98) 113),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4780 u56 56) u120 120),Z141,Z141⟩,⟨Z972,Z5974,Z972,Z972⟩,⟨Z1944,Z7808,Z1944,Z1944⟩,(R u60 Z3009 60)⟩,⟨⟨Z296,Z5019,Z296,Z296⟩,⟨(R Z1144 u88 88),Z6366,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u106 Z2181 106),Z3413⟩,⟨⟨Z496,Z5238,Z496,Z496⟩,⟨Z1396,Z6869,Z1396,Z1396⟩,(R u109 (R u106 Z2362 106) 109),Z3759⟩,⟨⟨(R Z614 u80 80),Z5501,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R (R Z7417 u16 16) u80 80),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2612 113),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4451,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,(R (R Z5594 u56 56) u120 120),Z722,Z722⟩,⟨Z1800,(R (R Z7466 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2720 113)⟩,⟨⟨Z180,Z4839,Z180,Z180⟩,⟨(R u24 Z1001 24),Z6078,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u103 Z2009 103),Z3158⟩,⟨⟨(R u103 Z342 103),Z5089,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1202 24),Z6570,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2240 u111 111),Z3493⟩,⟨⟨Z542,(R (R Z5323 u56 56) u120 120),Z542,Z542⟩,⟨(R u60 Z1433 60),(R (R Z7080 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2490 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1846 98),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2787⟩,⟨⟨(R u65 Z232 65),Z4919,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1030,Z6158,Z1030,Z1030⟩,Z2048,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u24 Z372 24),Z5129,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1321,Z6694,Z1321,Z1321⟩,(R u106 Z2279 106),Z3569⟩,⟨⟨Z561,Z5403,Z561,Z561⟩,⟨(R u93 Z1493 93),Z7267,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2526 49),Z3994⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4754,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z5805,Z934,Z934⟩,⟨Z1862,Z7613,Z1862,Z1862⟩,(R u60 Z2959 60)⟩,⟨⟨Z284,Z4973,Z284,Z284⟩,⟨Z1095,(R (R Z6294 u16 16) u80 80),Z1095,Z1095⟩,(R u106 Z2165 106),Z3352⟩,⟨⟨Z455,Z5198,Z455,Z455⟩,⟨Z1359,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1359,Z1359⟩,Z2329,Z3672⟩,⟨⟨(R Z590 u16 16),(R (R Z5450 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2578 49),Z4126⟩⟩,⟨⟨⟨Z159,Z4789,Z159,Z159⟩,⟨Z984,Z5998,Z984,Z984⟩,⟨(R u98 Z1951 98),Z7824,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u127 Z3043 127)⟩,⟨⟨Z300,Z5042,Z300,Z300⟩,⟨Z1148,Z6386,Z1148,Z1148⟩,Z2197,Z3433⟩,⟨⟨(R u106 Z501 106),Z5253,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,(R Z6877 u64 64),Z1406,Z1406⟩,(R u45 Z2383 45),Z3764⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5517 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7421 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113),Z4314⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4479,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z747 u16 16),(R (R Z5613 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1818,(R (R Z7470 u16 16) u80 80),Z1818,Z1818⟩,(R Z2757 u56 56)⟩,⟨⟨Z185,Z4862,Z185,Z185⟩,⟨Z1005,Z6094,Z1005,Z1005⟩,(R u103 Z2016 103),Z3183⟩,⟨⟨(R u103 Z346 103),Z5097,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),Z6590,(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,(R u60 Z2248 60),Z3500⟩,⟨⟨Z546,(R (R Z5336 u56 56) u120 120),Z546,Z546⟩,⟨(R u96 Z1445 96),(R Z7151 u64 64),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2507 113),Z3866⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4734,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z905,(R (R Z5694 u56 56) u120 120),Z905,Z905⟩,⟨Z1850,Z7498,Z1850,Z1850⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z255,Z4927,Z255,Z255⟩,⟨(R Z1037 u88 88),Z6198,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u103 Z2060 103),Z3318⟩,⟨⟨Z392,(R (R Z5153 u56 56) u120 120),Z392,Z392⟩,⟨Z1329,(R (R Z6749 u16 16) u80 80),Z1329,Z1329⟩,(R u45 Z2297 45),Z3579⟩,⟨⟨Z567,(R (R Z5413 u56 56) u120 120),Z567,Z567⟩,⟨Z1500,(R (R Z7298 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2550 113),Z4062⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4764 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,(R (R Z5853 u56 56) u120 120),Z954,Z954⟩,⟨Z1871,Z7771,Z1871,Z1871⟩,(R u106 Z2989 106)⟩,⟨⟨Z288,Z4981,Z288,Z288⟩,⟨(R u24 Z1111 24),(R (R Z6318 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u106 Z2172 106),Z3372⟩,⟨⟨Z470,Z5212,Z470,Z470⟩,⟨Z1381,Z6811,Z1381,Z1381⟩,(R u45 Z2337 45),Z3716⟩,⟨⟨Z599,(R (R Z5469 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1536 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2588 49),Z4171⟩⟩,⟨⟨⟨Z164,Z4801,Z164,Z164⟩,⟨Z989,Z6018,Z989,Z989⟩,(R u98 Z1961 98),(R u60 Z3060 60)⟩,⟨⟨(R Z323 u39 39),Z5049,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1157 24),Z6406,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z2211,Z3452⟩,⟨⟨Z506,(R (R Z5273 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1411 u95 95),(R (R Z6939 u16 16) u80 80),(R Z1411 u95 95),(R Z1411 u95 95)⟩,Z2446,Z3794⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z7439 u16 16) u80 80),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R Z2651 u56 56),Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23691 ok23691)
