import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s29094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 10847144912193109418018) (lf 9371909838938003128336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119311039013063) (lf 9371954905720602493000) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960235) (lf 1153056758496673872) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 774708756574732316) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260774) (lf 9298059818845317169180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948557) (lf 140747555692566) (lf 16174948557) (lf 16174948557)) (lf 141303419363537)) (node (node (lf 1187857) (lf 1080962877555081268) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9371729710346070769708) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1130537662861443182) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 12282159239) (lf 900812294115098640) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7674584207470803320854) (lf 1925349) (lf 1925349)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 1144006674798854172) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 9372081019704308629600) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 9076897092324469669996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 1369155862459154448) (lf 9372080982320913285148) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1761491) (lf 1130534359494672422) (lf 1761491) (lf 1761491)) (lf 9224480056519836713138)) (node (node (lf 663569) (lf 1008911876090257472) (lf 663569) (lf 663569)) (node (lf 12416639157) (lf 9371810775139363586092) (lf 12416639157) (lf 12416639157)) (node (lf 1007699) (lf 7969930263337716285448) (lf 1007699) (lf 1007699)) (lf 14093884496544365527102)) (node (node (lf 14564139145) (lf 9297933711458680799248) (lf 14564139145) (lf 14564139145)) (node (lf 2089151) (lf 7527136373262611120182) (lf 2089151) (lf 2089151)) (node (lf 7852564517) (lf 9076770951952484466724) (lf 7852564517) (lf 7852564517)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 7527055294175667142684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 140754333794312) (lf 130306155323533) (lf 130306155323533)) (lf 13503521126143666995246)) (node (node (lf 112709673787525) (lf 139649252352126) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 1135002774884286510) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007261) (lf 1130533262130511942) (lf 2007261) (lf 2007261)) (lf 8523800631)) (node (node (lf 14161207443) (lf 1144026463994478659) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 9371954890327439704108) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 7674584201973245181964) (lf 1843421) (lf 1843421)) (lf 141303419248833)) (node (node (lf 12751913102) (lf 7896017190651223769104) (lf 12751913102) (lf 12751913102)) (node (lf 15369609417) (lf 9371909859828724056118) (lf 15369609417) (lf 15369609417)) (node (lf 7986864231) (lf 8560226100085774745656) (lf 7986864231) (lf 7986864231)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 864770297789153296) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 7896026204447548293148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130855843971214) (lf 1130517865209397262) (lf 130855843971214) (lf 130855843971214)) (lf 9372026984762366017710)) (node (node (lf 1215980696489771014) (lf 1135001675037114412) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002839869819446395028) (lf 1144024267790205000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1108004263508508699) (lf 135804250415303) (lf 135804250415303)) (lf 7986913337)) (node (node (lf 1220741) (lf 6420169578360718196752) (lf 1220741) (lf 1220741)) (node (lf 4094074909) (lf 8855301942174068244526) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 9003074034455920082956) (lf 6510288977) (lf 6510288977)) (lf 3211529)) (node (node (lf 10773132750418740527108) (lf 8265006115321614434320) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8707800060372300988486) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125)))) (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 9298239956233342550032) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564335817) (lf 9371909871923351961676) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 1153049062452035672) (lf 1941613) (lf 1941613))) (node (node (lf 11342585993) (lf 810733699330375708) (lf 11342585993) (lf 11342585993)) (node (lf 4362461229) (lf 8855355975473992138780) (lf 4362461229) (lf 4362461229)) (node (lf 14027399313) (lf 1130517866685792292) (lf 14027399313) (lf 14027399313)) (lf 141303419314385)) (node (node (lf 1140973577) (lf 918834384642531382) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651925158) (lf 8855247897879028072492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 140754334679156) (lf 15101272279) (lf 15101272279)) (lf 14020088513050675347516)) (node (node (lf 12282159239) (lf 1080956279210246160) (lf 12282159239) (lf 12282159239)) (node (lf 4228309039) (lf 8855301945472603127860) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8707691955289546227748) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 7084324429206577840156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 1130485978969063432) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1153056760912593012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 1144003926019784732) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 900814494748966956) (lf 3691421747) (lf 3691421747)) (node (lf 1777875) (lf 1130512370469748792) (lf 1777875) (lf 1777875)) (lf 8389566517)) (node (node (lf 114908697043081) (lf 1135012667535679552) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288703145) (lf 9298059827641410191404) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 8560262102494514708488) (lf 2056413) (lf 2056413)) (lf 1153061709118619838)) (node (node (lf 118759605059720) (lf 7084333429808762830864) (lf 118759605059720) (lf 118759605059720)) (node (lf 532537) (lf 9371810780636921724982) (lf 532537) (lf 532537)) (node (lf 15638241445) (lf 1153051257985663012) (lf 15638241445) (lf 15638241445)) (lf 3326257))) (node (node (node (lf 1006706695) (lf 734172510832263184) (lf 1006706695) (lf 1006706695)) (node (lf 7315234859) (lf 9371729701549977747484) (lf 7315234859) (lf 7315234859)) (node (lf 14027415751) (lf 1130504670935449612) (lf 14027415751) (lf 14027415751)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 900819992307105846) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691476) (lf 140754334302278) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 140204310421687)) (node (node (lf 1243022086335799314) (lf 1144031961552699459) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 8707610877302113878028) (lf 1810637) (lf 1810637)) (lf 9482770506746634698944)) (node (node (lf 12751913102) (lf 9371756716550672252944) (lf 12751913102) (lf 12751913102)) (node (lf 125358017413252) (lf 9372026953419035902006) (lf 125358017413252) (lf 125358017413252)) (node (lf 7986798631) (lf 9076770962947600744504) (lf 7986798631) (lf 7986798631)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 918813493921603600) (lf 13355835527) (lf 13355835527)) (node (lf 4228243495) (lf 9371765730346996776988) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 1130537656418992142) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913489)) (node (node (lf 9731956875) (lf 864786790463569966) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 1144031964371599446) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 140754334449752) (lf 118211661586583) (lf 118211661586583)) (lf 7852597337)) (node (node (lf 12147925125) (lf 7379400270195359711248) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 9298059828740921819182) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214430691536) (lf 9076545759876487626766) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3326217)) (node (node (lf 95119098552453) (lf 7527172381168909221904) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 9298167925027583557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 9076770970644182138950) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 783718704608559132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 8855446079352376918102) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 9076897081329353392216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379454313395251101828) (lf 864776894858919964) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583834159) (lf 8855401011470265925660) (lf 7583834159) (lf 7583834159)) (node (lf 132506252353741) (lf 1130534359360454692) (lf 132506252353741) (lf 132506252353741)) (lf 1153054011731804368)) (node (node (lf 1140957193) (lf 1135007169977540662) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 7674584199774221926408) (lf 1777865) (lf 1777865)) (lf 9445872513900345131228)) (node (node (lf 12416376981) (lf 6641602564839673528336) (lf 12416376981) (lf 12416376981)) (node (lf 12953575599) (lf 8855337974269622157364) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 7969930278730879074340) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 8264916049926136627228) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 1130512367248523272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8855504637150434525356)) (node (node (lf 86321394720907) (lf 98967322124340) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 1080958479844114476) (lf 16308936883) (lf 16308936883)) (node (lf 1728661) (lf 1130533261190987832) (lf 1728661) (lf 1728661)) (lf 16980549861)) (node (node (lf 114358941237388) (lf 963880277192015939) (lf 114358941237388) (lf 114358941237388)) (node (lf 864792845495992488) (lf 8855355984270085161004) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 137453719142602) (lf 9076842994153359736840) (lf 137453719142602) (lf 137453719142602)) (lf 141304359002337)) (node (node (lf 1946329101) (lf 8264925050528321617936) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 8855337975369133785142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 9076734924254977064998) (lf 2007269) (lf 2007269)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 774698305241579536) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7896017197248293535772) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 1130531059214909452) (lf 16040730767) (lf 16040730767)) (lf 140203907735727)) (node (node (lf 6346382602072256233604) (lf 918828892922937388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568007182266614972436) (lf 900825489865244736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 1130534362313244752) (lf 48934106488855) (lf 48934106488855)) (lf 1144050111280365782)) (node (node (lf 12147925139) (lf 1135030259721961539) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 7896026214343152943150) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 8707754992490189996044) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 6510092305) (lf 7896026197850478526480) (lf 6510092305) (lf 6510092305)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 9003074058645175894072) (lf 15638257863) (lf 15638257863)) (lf 3260743))) (node (node (node (lf 1122313) (lf 1008885487811190800) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 8265006121918684200988) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192777) (lf 1130512368053829652) (lf 62128917192777) (lf 62128917192777)) (lf 7584194665)) (node (node (lf 1187983) (lf 1080959579020197934) (lf 1187983) (lf 1187983)) (node (lf 93694038668630720082395158) (lf 1144046258022760560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 1130538761970434152) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1693418338862825560)) (node (node (lf 10256777044238822162438) (lf 8855139796094808195088) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 9298122879135705120814) (lf 16980123837) (lf 16980123837)) (node (lf 140752589619408) (lf 8707908115977032499214) (lf 140752589619408) (lf 140752589619408)) (lf 3260685)) (node (node (lf 125906229502117) (lf 9371846788543219826704) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 9372081002112122585152) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 1153051260267364422) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 900812294920405020) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 9372026971011221946454) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 9076861061328427384936) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 963859940924637212) (lf 9597722763) (lf 9597722763)) (node (lf 7583670289) (lf 9298167905236374257692) (lf 7583670289) (lf 7583670289)) (node (lf 123709085524113) (lf 1130517866820010022) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 5435957261) (lf 918839882200670272) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 8560181037701221892104) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 14564139159) (lf 7527046280379342618640) (lf 14564139159) (lf 14564139159)) (node (lf 1564855) (lf 9298167918430513791028) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 9002947946860493013028) (lf 7852597349) (lf 7852597349)) (lf 3260711))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 11745468587) (lf 6641611578635998052380) (lf 11745468587) (lf 11745468587)) (node (lf 15906480331) (lf 1130533257969762312) (lf 15906480331) (lf 15906480331)) (lf 1957999)) (node (node (lf 112710479093899) (lf 123156577935456) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 900815594260594734) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 140754334187576) (lf 14832836757) (lf 14832836757)) (lf 2023543)) (node (node (lf 1543675923) (lf 963882476215304259) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 9298122878036193493036) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 1153055654153191432) (lf 6510321693) (lf 6510321693)) (lf 141304358772929)) (node (node (lf 120958896808084) (lf 6715425569931664982032) (lf 120958896808084) (lf 120958896808084)) (node (lf 581699) (lf 8855355989767643299894) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 9076861025044543668262) (lf 7449944167) (lf 7449944167)) (lf 3522871))) (node (node (node (lf 4764917767) (lf 819744752043212816) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 9371756723147742019612) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 1107962482066153484) (lf 16040648847) (lf 16040648847)) (lf 17114718439)) (node (node (lf 7527046286980775231620) (lf 1008900885470511148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1144019869743693888) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1130531064315183192) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1144050110474928310)) (node (node (lf 10537312389) (lf 1144046255204073539) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 7379562416274619760686) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 8707836057283482812428) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 1368227) (lf 9371765723749927010320) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 8265060184905422045248) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1153055657374416952) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 1188989884648439812) (lf 1134986279256612880) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 7527172387765978988572) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755344) (lf 1130534358286712852) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 141303419363565)) (node (node (lf 11745222795) (lf 1144009973803499566) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 7895990184446622285868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 1108015258624950299) (lf 53332287348809) (lf 53332287348809)) (lf 1693417238545760312)) (node (node (lf 14429642899) (lf 783718703803252752) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 9371954891426951331886) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 8707800032884510294036) (lf 827427) (lf 827427)) (lf 3424531)) (node (node (lf 8412526040113556504708) (lf 9371864802941729341456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 8855401035659521736776) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 8707908152260916215888) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 8855446040869469945872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 9298239987019668127816) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 8707908156658962727000) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 783715955829489692) (lf 9731907717) (lf 9731907717)) (node (lf 1071952929991475342) (lf 9371846795140289593372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432081) (lf 140754333909014) (lf 14027432081) (lf 14027432081)) (lf 141303419347177)) (node (node (lf 9346855575561) (lf 864791194952532022) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 7084360466799689891884) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 1130538762373087342) (lf 14564384969) (lf 14564384969)) (lf 2056435)) (node (node (lf 14429905047) (lf 918826692624613392) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 7379562419573154644020) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 9076861016248450646038) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925323) (lf 9372081028500401651824) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 1153055660864077932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 1080949679992627228) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369155863667130384) (lf 783720904437121068) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1990867) (lf 1130537658029604902) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 79724190736521) (lf 1080969474624847936) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719529) (lf 7527172396562072010796) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 8560226073697495678984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 101165137297544) (lf 9371720687753653223440) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 8707908128071660404772) (lf 15906709733) (lf 15906709733)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 1130484879725854732) (lf 14832738445) (lf 14832738445)) (lf 13503584177088541573166)) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 1144009974139043886) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810581) (lf 1130534361642156102) (lf 1810581) (lf 1810581)) (lf 7986667575)) (node (node (lf 945853788350218387) (lf 1008923970718318659) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548467) (lf 9298239971626505338924) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 7969732107153134878732) (lf 15101305037) (lf 15101305037)) (lf 1157564759124345056)) (node (node (lf 1228942) (lf 8264952072126085890064) (lf 1228942) (lf 1228942)) (node (lf 1646725) (lf 8855446061760190873654) (lf 1646725) (lf 1646725)) (node (lf 7449927751) (lf 9076734934150581715000) (lf 7449927751) (lf 7449927751)) (lf 3440955))) (node (node (node (lf 13355786375) (lf 900809545336029200) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 1130522263255973902) (lf 130855441318030) (lf 130855441318030)) (lf 1974385)) (node (node (lf 9961448974183116652550) (lf 1144008874291871788) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 1008923975550238806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1108004263844298840) (lf 119311441649815) (lf 119311441649815)) (lf 7986815065)) (node (node (lf 1482901) (lf 6641530507245635469328) (lf 1482901) (lf 1482901)) (node (lf 8389107765) (lf 9298023799943902789678) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9076861010750892507148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 10773348923200854310916) (lf 8855301925681393827856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 9298122889031309770816) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1153035867104346182) (lf 1908841) (lf 1908841)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 9372026932528314974224) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 8855446073854818779212) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930637) (lf 8781713147352444665944) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490069641) (lf 819744752848519196) (lf 13490069641) (lf 13490069641)) (node (lf 3154485265) (lf 9298077833243826683932) (lf 3154485265) (lf 3154485265)) (node (lf 16175079633) (lf 1130522264732368932) (lf 16175079633) (lf 16175079633)) (lf 1153054011731837160)) (node (node (lf 44531361898505) (lf 1008906383028650038) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 140754334695542) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675216444)) (node (node (lf 14429642887) (lf 1134999474738790416) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 9371810779537410097204) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 9076626836764408348708) (lf 1892515) (lf 1892515)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 7379472334386467536924) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285802504266) (lf 1130493675550572552) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104127393965)) (node (node (lf 81000833945388945089052676) (lf 1144000075715338268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405331) (lf 918828893258481708) (lf 3691405331) (lf 3691405331)) (node (lf 16443449555) (lf 1130517868027969592) (lf 16443449555) (lf 16443449555)) (lf 7852564533)) (node (node (lf 79724123619464) (lf 1144019869408149568) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 8707836055084459556872) (lf 1728715) (lf 1728715)) (lf 1153061709118554302)) (node (node (lf 118759605043336) (lf 7379481334988652527632) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197728441) (lf 7527172402059630149686) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1153055656032239652) (lf 16443613413) (lf 16443613413)) (lf 3375413))) (node (node (node (lf 1543577607) (lf 702640711203520528) (lf 1543577607) (lf 1543577607)) (node (lf 3020201997) (lf 7084360458003596869660) (lf 3020201997) (lf 3020201997)) (node (lf 14027415695) (lf 1130512367516958732) (lf 14027415695) (lf 14027415695)) (lf 16175194343)) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 963870387090407478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1130522267685158992) (lf 1761367) (lf 1761367)) (lf 135805995245751)) (node (node (lf 1243022085866012676) (lf 1080987066810892384) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 8560117989505461846028) (lf 2072797) (lf 2072797)) (lf 1157564758318907584)) (node (node (lf 4362313745) (lf 7084369458605781860368) (lf 4362313745) (lf 4362313745)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1153040264211398712) (lf 6912794663) (lf 6912794663)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 963859940119330832) (lf 11208417415) (lf 11208417415)) (node (lf 3154436111) (lf 7379562406379015110684) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192781) (lf 140754333843470) (lf 62128917192781) (lf 62128917192781)) (lf 7584211049)) (node (node (lf 9731956875) (lf 900815593925050414) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508519) (lf 1080987067146436704) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (lf 7852597305)) (node (node (lf 1237015) (lf 7526974222785304559632) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 8265060175009817395246) (lf 12953559221) (lf 12953559221)) (node (lf 123709823844560) (lf 9076626824669780443150) (lf 123709823844560) (lf 123709823844560)) (lf 3522827)) (node (node (lf 99517145063557) (lf 8265042144118633463824) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 9371954901322555981888) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 8707908146763358076998) (lf 128108608430249) (lf 128108608430249)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 810740302372831260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012041) (lf 9298167937122211463254) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 1153056759033544792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 900805692213452828) (lf 1138699) (lf 1138699)) (node (lf 7583686673) (lf 9298122869240100470812) (lf 7583686673) (lf 7583686673)) (node (lf 123709085556881) (lf 140754334023716) (lf 123709085556881) (lf 123709085556881)) (lf 1153054011597586640)) (node (node (lf 1140957193) (lf 1144014369366499382) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 9076626821371245559816) (lf 15101272265) (lf 15101272265)) (lf 9445872513900345000124)) (node (node (lf 14563860629) (lf 6715389541134645952528) (lf 14563860629) (lf 14563860629)) (node (lf 1581247) (lf 8265105214304626065460) (lf 1581247) (lf 1581247)) (node (lf 1089999768121016482) (lf 8560226089090658467876) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8855211860285916020764) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 1130517864806744072) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007368015970476)) (node (node (lf 95117487743115) (lf 100066833752118) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 810743601713020974) (lf 12282388627) (lf 12282388627)) (node (lf 16443400341) (lf 1130534360702631992) (lf 16443400341) (lf 16443400341)) (lf 16980549813)) (node (node (lf 114358941237384) (lf 1008916274136809539) (lf 114358941237384) (lf 114358941237384)) (node (lf 499739) (lf 9371864818334892130348) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 9003074032256896827400) (lf 1810525) (lf 1810525)) (lf 141304359002305)) (node (node (lf 85837127663780156267462668) (lf 8855220860888101011472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 9298059833138968330294) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 8707836071577133973542) (lf 16443547813) (lf 16443547813)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 783715955024183312) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238057828838834188) (lf 8264952078723155656732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 1130533258238197772) (lf 16040681671) (lf 16040681671)) (lf 16175194287)) (node (node (lf 7526974222789667537028) (lf 918828887084392492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573477) (lf 963875884648546368) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 1130537660848177232) (lf 65426915254295) (lf 65426915254295)) (lf 1144050111280365750)) (node (node (lf 1220755) (lf 1144037459110920259) (lf 1220755) (lf 1220755)) (node (lf 2056363) (lf 8264961095818015064110) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 8707800028486463782924) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 8855337980866691924032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 9076861034940148318264) (lf 15638257831) (lf 15638257831)) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 1080953530431176720) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 8855301932278463594524) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 1130522263658627092) (lf 53331750363153) (lf 53331750363153)) (lf 7584194641)) (node (node (lf 11745239183) (lf 1080959575597277230) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 6641611587432091074604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270018969750) (lf 140754334580840) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1693418338862825528)) (node (node (lf 1252047979033059334) (lf 9297861653864642740240) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 9076861011850404134926) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 8265060158517142978576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 8560262142076933308496) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 963862689703706652) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 9372081014206750490710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639725) (lf 1153051262549065832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 963856087936163868) (lf 13624254603) (lf 13624254603)) (node (lf 7583834129) (lf 9371954881531346681884) (lf 7583834129) (lf 7583834129)) (node (lf 132506252353681) (lf 1130522264866586662) (lf 132506252353681) (lf 132506252353681)) (lf 16443662547)) (node (node (lf 139273) (lf 963875884313002048) (lf 139273) (lf 139273)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 8707754990291166740488) (lf 761883) (lf 761883)) (lf 14093884496544902529118)) (node (node (lf 12416360585) (lf 7895981161854204739600) (lf 12416360585) (lf 12416360585)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 9076734923155465437220) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 6715398554930970476572) (lf 11611234443) (lf 11611234443)) (node (lf 13758980237) (lf 1130534357481406472) (lf 13758980237) (lf 13758980237)) (lf 69826572574767)) (node (node (lf 112711552835723) (lf 123156577386563) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 963865989043896366) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007257) (lf 1130517868967493702) (lf 2007257) (lf 2007257)) (lf 8523800691)) (node (node (lf 82814444134824463330082835) (lf 1008918473160097859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 9371909854331165917228) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1153056753664835592) (lf 8389369933) (lf 8389369933)) (lf 141304224686305)) (node (node (lf 120958896808076) (lf 7084360451406527102992) (lf 120958896808076) (lf 120958896808076)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1153051258119880742) (lf 7986815079) (lf 7986815079)) (lf 3178809))) (node (node (node (lf 4765048839) (lf 819734301515366416) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 7084369465202851627036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855844004038) (lf 1130538755796418572) (lf 130855844004038) (lf 130855844004038)) (lf 140203773452463)) (node (node (lf 7527046286980976582788) (lf 1008900880973979692) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 963880282695057480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130533263338471512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372058511608756486326)) (node (node (lf 12147990677) (lf 1144052852273938499) (lf 12147990677) (lf 12147990677)) (node (lf 4362575901) (lf 7527136368864564609070) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 9076770938758344933388) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 1400995) (lf 7379562399781945344016) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 8855355995265201438784) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1153056756886061112) (lf 16577781959) (lf 16577781959)) (lf 3375437))) (node (node (node (lf 1188989885118226438) (lf 1144003925214478352) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 131403384971407) (lf 7896107269240841109532) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078722576) (lf 140754333892628) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507192107217)) (node (node (lf 11745222791) (lf 864790095440904244) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1108015258960576620) (lf 6510288983) (lf 6510288983)) (lf 1024123)) (node (node (lf 1237127) (lf 810740301567524880) (lf 1237127) (lf 1237127)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 9076770943156391444500) (lf 843843) (lf 843843)) (lf 3195157)) (node (node (lf 1368103) (lf 8265105194513416765456) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 9371909869724328706120) (lf 14564270279) (lf 14564270279)) (node (lf 1080992018976014504) (lf 9076843033735778336848) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473755))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 9298167898639304491024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 9372026963314640552008) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 9003056061838852423768) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 783712101566103580) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 7896125283639350624284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 1130494776941264932) (lf 15101206729) (lf 15101206729)) (lf 132507057856721)) (node (node (lf 1140973581) (lf 864791188510081078) (lf 1140973581) (lf 1140973581)) (node (lf 135801968320663) (lf 7896017206044386557996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777879) (lf 140754334629998) (lf 1777879) (lf 1777879)) (lf 2056427)) (node (node (lf 12282159251) (lf 963862688898400272) (lf 12282159251) (lf 12282159251)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 7674593222366639472676) (lf 1876131) (lf 1876131)) (lf 3490077))) (node (node (node (lf 729663413244969092) (lf 3408249) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447385737) (lf 6641602571436743295004) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 1130480481410842632) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 1153056760375722092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369155863667114000) (lf 810742502201393196) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1728659) (lf 1130538757541249062) (lf 1728659) (lf 1728659)) (lf 8389566579)) (node (node (lf 114908697059469) (lf 1080969471201927232) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526455) (lf 8265042159511796252716) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 8707800026287440527368) (lf 1810643) (lf 1810643)) (lf 141304358953199)) (node (node (lf 118757323341960) (lf 6641611572038928285712) (lf 118757323341960) (lf 118757323341960)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 9003074047650059616292) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 3020251173) (lf 8264925057125391384604) (lf 3020251173) (lf 3020251173)) (node (lf 15906480269) (lf 1130493675819008012) (lf 15906480269) (lf 15906480269)) (lf 13503584177088541540398)) (node (node (lf 112710479126669) (lf 783720897659125804) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864357) (lf 864790095776448564) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482261) (lf 1130537660177088582) (lf 16443482261) (lf 16443482261)) (lf 69826975031351)) (node (node (lf 1220629) (lf 1080981565829988419) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 9372026947921477763116) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 9002749775282748817420) (lf 16980386013) (lf 16980386013)) (lf 1157564759124345024)) (node (node (lf 1556630) (lf 8855247882485865283600) (lf 1556630) (lf 1556630)) (node (lf 1876173) (lf 9298167919530025418806) (lf 1876173) (lf 1876173)) (node (lf 7449927719) (lf 8560262128882793775160) (lf 7449927719) (lf 7449927719)) (lf 3522875))) (node (node (node (lf 10134610055) (lf 900799095143686160) (lf 10134610055) (lf 10134610055)) (node (lf 3154468903) (lf 8855256896282189807644) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1130531059349127182) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 1215997189231337482) (lf 810743601377476654) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9002857885867424645268) (lf 1080981569588297814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1130538760896692312) (lf 135804250415255) (lf 135804250415255)) (lf 7986815033)) (node (node (lf 99516339626117) (lf 6715317483540607893520) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 9371810776238875213870) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 1153056753933271052) (lf 141302345474257) (lf 141302345474257)) (lf 3260681)) (node (node (lf 10773348927598900822020) (lf 9298023783451228373008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 9371909865326282195008) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 8560262136579375169606) (lf 7584161865) (lf 7584161865)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 9372080975723843518480) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399305) (lf 9298167931624653324364) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 9076861052532334362712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261177481) (lf 819740898585133084) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583686701) (lf 9371864809538799108124) (lf 7583686701) (lf 7583686701)) (node (lf 15101206673) (lf 1130531060825522212) (lf 15101206673) (lf 15101206673)) (lf 1085498367919587536)) (node (node (lf 139279) (lf 1008906378532118582) (lf 139279) (lf 139279)) (node (lf 9076626847213796245654) (lf 7896026213243641315372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 7674476113383164837896) (lf 15101272265) (lf 15101272265)) (lf 14020088513050138345532)) (node (node (lf 14429905047) (lf 1144006673993547792) (lf 14429905047) (lf 14429905047)) (node (lf 8523341871) (lf 7527172400960118521908) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 7674737337554715590692) (lf 1990891) (lf 1990891)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 7527046286976412385308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249052440094493458444) (lf 1130494775062216712) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 9298240007368016167116)) (node (node (lf 81000834017446539126980612) (lf 94569275613228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 963864889532268588) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 1130522266074546232) (lf 14564352149) (lf 14564352149)) (lf 16980549875)) (node (node (lf 936828446616682632) (lf 1144019866924638272) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622761) (lf 7896125292435443646508) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 9076770936559321677832) (lf 2056403) (lf 2056403)) (lf 1148555360443678910)) (node (node (lf 237595) (lf 7527055287578597376016) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 7896107283534492270646) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941733) (lf 1153056755543883812) (lf 1941733) (lf 1941733)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 92369916657680) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 7379508363183486566428) (lf 7315234853) (lf 7315234853)) (node (lf 16040730823) (lf 1130517865075179532) (lf 16040730823) (lf 16040730823)) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 864785690951942188) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 1008906383364194358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 1130531063778312272) (lf 48934106587207) (lf 48934106587207)) (lf 140204310323415)) (node (node (lf 1243022086335799300) (lf 1080987063388209219) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 2056383) (lf 7379517380278345973806) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 8707691942095406694412) (lf 1810589) (lf 1810589)) (lf 1157563658807279808)) (node (node (lf 6509797393) (lf 7379517363785671557136) (lf 6509797393) (lf 6509797393)) (node (lf 12027664485213765386246) (lf 7527172407557188288576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 9003056044246666379320) (lf 16040927463) (lf 16040927463)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 963849490866397200) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395921) (lf 1130494775867523092) (lf 53331750395921) (lf 53331750395921)) (lf 7584211025)) (node (node (lf 9731956871) (lf 1008901984982138926) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 1135030262674980960) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108004270019068102) (lf 1130534363923857512) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 7852466233)) (node (node (lf 1252030384766599174) (lf 7895909104260166680592) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652184) (lf 8707836058382994440206) (lf 140752589652184) (lf 140752589652184)) (lf 3195149)) (node (node (lf 125906229469349) (lf 8855337954478412857360) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 9298239982621621616704) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 9076843028238220197958) (lf 132506789388457) (lf 132506789388457)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 819747501627588636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 9371954913417183887446) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104396091627) (lf 8781713156148537688168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 4362444817) (lf 9371909845535072895004) (lf 4362444817) (lf 4362444817)) (node (lf 132505178579089) (lf 1130504672680280102) (lf 132505178579089) (lf 132505178579089)) (lf 1990771)) (node (node (lf 44531361882121) (lf 900825483422752832) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 7379562415175108132908) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 7674737322161552801800) (lf 778333) (lf 778333)) (lf 9445872513899808129212)) (node (node (lf 12416376969) (lf 7084324422609508073488) (lf 12416376969) (lf 12416376969)) (node (lf 17114341567) (lf 8855401024664405458996) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8707800041680603316260) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 9297933718055750565916) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802504204) (lf 1130522262853320712) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 9298226494919463764140)) (node (node (lf 112709673787531) (lf 105564391891008) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 819750800967778350) (lf 16308953267) (lf 16308953267)) (node (lf 1810649) (lf 1130537659237564472) (lf 1810649) (lf 1810649)) (lf 16443547829)) (node (node (lf 114358941221000) (lf 1144024267454660680) (lf 114358941221000) (lf 114358941221000)) (node (lf 1007677) (lf 8265105209906579554348) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 9076861008551869251592) (lf 6510321741) (lf 6510321741)) (lf 141304358904033)) (node (node (lf 103364630315148) (lf 9297942718657935556624) (lf 103364630315148) (lf 103364630315148)) (node (lf 140750441922744) (lf 9371846809433940754486) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876133) (lf 9076770953051996094502) (lf 1876133) (lf 1876133)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 810737552788455440) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8855247889082935050268) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 1130534357749841932) (lf 13624729743) (lf 13624729743)) (lf 17114718443)) (node (node (lf 7527046280383705464964) (lf 963864889196724268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 1008911880922333248) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1130538760359821392) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280234678)) (node (node (lf 10537312403) (lf 1135039058432458864) (lf 10537312403) (lf 10537312403)) (node (lf 1126004373065187498) (lf 8855256906177794457646) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 8781587004781436207116) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 319523) (lf 8855256889685120040976) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 9371846814931498893376) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 9003083065844430651448) (lf 16577847527) (lf 16577847527)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 1080943082922860560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 1130531059751780372) (lf 62128917192721) (lf 62128917192721)) (lf 7584161873)) (node (node (lf 11745222795) (lf 1135002774548742190) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 6715398563727063498796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1130534364192292972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693418338862694456)) (node (node (lf 1237139) (lf 9371648630159615164432) (lf 1237139) (lf 1237139)) (node (lf 12685058205) (lf 8855446057362144362542) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1153056754067488782) (lf 876645) (lf 876645)) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 8855355968876922372112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 9298077857433082495048) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855486620552901755048) (lf 8707836094666878156880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 1008898685977493532) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 9298240000213807661152) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 9076897090125446414440) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 1008895937198424092) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180087824) (lf 9298239962830412316700) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 8855446076609772716176) (lf 1130531060959739942) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577880275)) (node (node (lf 5435957257) (lf 963875879145463872) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271937331252) (lf 8855301941074556616748) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778315) (lf 9076689871766028861448) (lf 778315) (lf 778315)) (lf 14093884496544902529086)) (node (node (lf 14563844233) (lf 8264916043329066860560) (lf 14563844233) (lf 14563844233)) (node (lf 1564847) (lf 9372026952319524274228) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 1153035864822644772) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 7084333436405832597532) (lf 15772000427) (lf 15772000427)) (node (lf 15906513101) (lf 1130537656016338952) (lf 15906513101) (lf 15906513101)) (lf 13503584177088541573222)) (node (node (lf 86321394720901) (lf 131952670957680) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 1008901985317683246) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777813) (lf 1130522267014070342) (lf 1777813) (lf 1777813)) (lf 8523800679)) (node (node (lf 10134659219) (lf 1080976068271767619) (lf 10134659219) (lf 10134659219)) (node (lf 417819) (lf 8855446056262632734764) (lf 417819) (lf 417819)) (node (lf 6241755165) (lf 8707502790911056789516) (lf 6241755165) (lf 6241755165)) (lf 141304224686273)) (node (node (lf 990895282651824268) (lf 7379508356586416799760) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1153055656166457382) (lf 7047274567) (lf 7047274567)) (lf 3277113))) (node (node (node (lf 9597689991) (lf 864770297587589136) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 7379517370382741323804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114362766901390) (lf 140754333827084) (lf 114362766901390) (lf 114362766901390)) (lf 16040911023)) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1008916278968844360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1130534362850115672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986913385)) (node (node (lf 1286293) (lf 756690508969115664) (lf 1286293) (lf 1286293)) (node (lf 8389140541) (lf 7896071250339426730030) (lf 8389140541) (lf 8389140541)) (node (lf 6510338129) (lf 9076842996352382992396) (lf 6510338129) (lf 6510338129)) (lf 3383707)) (node (node (lf 1466531) (lf 7527136352371890192400) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 9298077853035035983936) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7969930297422576746566) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 1188989885118226436) (lf 1143993478645571600) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 131403384938639) (lf 8265042150715703230492) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1130512368188047382) (lf 14027432137) (lf 14027432137)) (lf 141303419363561)) (node (node (lf 1171591) (lf 864790088998453300) (lf 1171591) (lf 1171591)) (node (lf 135802102669479) (lf 8855220876281263800364) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1130538762238869612) (lf 5973401673) (lf 5973401673)) (lf 1040507)) (node (node (lf 1499287) (lf 819747500822282256) (lf 1499287) (lf 1499287)) (node (lf 16980091037) (lf 9372026949020989390894) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8707908119275567382548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 56628540203047) (lf 8855401004873196158992) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 8855446071655795523656) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 9076861048134287851600) (lf 1925227) (lf 1925227)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 9371954874934276915216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 8855401037858544992332) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 9076843038133824847960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 810737553593761820) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 8265060165114212745244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 1130512369127571492) (lf 16174948553) (lf 16174948553)) (lf 141303419347153)) (node (node (lf 1140973577) (lf 900819991971561526) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1130538762775740532) (lf 123709622509769) (lf 123709622509769)) (lf 2072701)) (node (node (lf 14429642899) (lf 1008898685172187152) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7674674287159932289060) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 6715389547731715719196) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 1130481580922486792) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1153055660998295662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 1134992876326379548) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 864785697729937452) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (lf 7852679221)) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 8855337969871575646252) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 9076734907762302648328) (lf 1810635) (lf 1810635)) (lf 1153061709118619886)) (node (node (lf 118759605059732) (lf 6715398548333900709904) (lf 118759605059732) (lf 118759605059732)) (node (lf 532541) (lf 8855301946572114755638) (lf 532541) (lf 532541)) (node (lf 1908965) (lf 9076861023945032040484) (lf 1908965) (lf 1908965)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 8855220867485170778140) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898132620) (lf 1130494775330652172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194347)) (node (node (lf 112711552868493) (lf 810742501865848876) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 1008905283852566580) (lf 64325255864341) (lf 64325255864341)) (node (lf 2007189) (lf 1130538759688732742) (lf 2007189) (lf 2007189)) (lf 140204310421719)) (node (node (lf 1243008891726479364) (lf 1135024762163740739) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 2056381) (lf 7084360467899201519662) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 7674593209172499939340) (lf 15101304989) (lf 15101304989)) (lf 1157564759124213952)) (node (node (lf 1556622) (lf 9297969740255699828752) (lf 1556622) (lf 1556622)) (node (lf 1679493) (lf 9371954895824997842998) (lf 1679493) (lf 1679493)) (node (lf 7986798663) (lf 9002983986652628320312) (lf 7986798663) (lf 7986798663)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 918823943845543952) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 9297978754052024352796) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1130534357884059662) (lf 53331750395977) (lf 53331750395977)) (lf 7584211053)) (node (node (lf 1215997189231337478) (lf 864786796906020910) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1499191) (lf 1135024765116842070) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 140751984877656) (lf 135804116164807) (lf 135804116164807)) (lf 7986683961)) (node (node (lf 10537312389) (lf 7084252365015470014480) (lf 10537312389) (lf 10537312389)) (node (lf 8389107757) (lf 8265042160611307880494) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 7674584203072756809742) (lf 141302345441489) (lf 141302345441489)) (lf 3293449)) (node (node (lf 99517413531813) (lf 9371810759746200797200) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 8855446067257749012544) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 8707836089169320017990) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 8486322024707362447522) (lf 774711505353801756) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638143177) (lf 9372026965513663807564) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 1153051261475323992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490266249) (lf 864780749122306076) (lf 13490266249) (lf 13490266249)) (node (lf 4362461201) (lf 8265105201110486532124) (lf 4362461201) (lf 4362461201)) (node (lf 16174948497) (lf 1130533259848810532) (lf 16174948497) (lf 16174948497)) (lf 1153054011731837136)) (node (node (lf 5435957263) (lf 1080963977066709046) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843417) (lf 9076428662987640897544) (lf 1843417) (lf 1843417)) (lf 141304224719085)) (node (node (lf 10134659209) (lf 6420241635954756255760) (lf 10134659209) (lf 10134659209)) (node (lf 12953575607) (lf 8265042163909842763828) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 8707755005684329529380) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 7895981168451274506268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124497688531386380) (lf 1130504670667014152) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 9298240007368016167084)) (node (node (lf 81000834017453136398098436) (lf 95668787241006) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170899) (lf 1008900885806055468) (lf 12148170899) (lf 12148170899)) (node (lf 2007251) (lf 1130531062167699512) (lf 2007251) (lf 2007251)) (lf 16443662517)) (node (node (lf 936828446616682632) (lf 918844280247222339) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 8265060173910305767468) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 8707908112678497615880) (lf 2056395) (lf 2056395)) (lf 141304359002353)) (node (node (lf 1286173) (lf 7895990169053459496976) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 9002839861568947552294) (lf 15906676901) (lf 15906676901)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 4764803079) (lf 4764803079)) (node (lf 7315234829) (lf 7527082315773431414812) (lf 7315234829) (lf 7315234829)) (node (lf 14027382927) (lf 1130522263121756172) (lf 14027382927) (lf 14027382927)) (lf 17114734831)) (node (node (lf 112711552966797) (lf 900814494413422636) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1080963977402253366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1130533262801600592) (lf 65426915254343) (lf 65426915254343)) (lf 140204310323383)) (node (node (lf 10537312403) (lf 1135030262339436640) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9076626823570268815372) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 6510092317) (lf 7527091316375616405520) (lf 6510092317) (lf 6510092317)) (node (lf 12027736542807803314182) (lf 7896107289032050409536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 9076843020541638803512) (lf 16577798375) (lf 16577798375)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 13356032135) (lf 13356032135)) (node (lf 7449600047) (lf 7896071240443822080028) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418129) (lf 1130504671472320532) (lf 62127843418129) (lf 62127843418129)) (lf 62129722695761)) (node (node (lf 11745239183) (lf 1008901980485607470) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 1144037461929738336) (lf 65424633159703) (lf 65424633159703)) (node (lf 972895731106496662) (lf 1130537662458789992) (lf 972895731106496662) (lf 972895731106496662)) (lf 7047159865)) (node (node (lf 1252047976952643590) (lf 8264843985735028801552) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953559197) (lf 8855401021365870575662) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652176) (lf 9076770939857856561166) (lf 140752589652176) (lf 140752589652176)) (lf 3244301)) (node (node (lf 99517413499013) (lf 9298059812248247402512) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 9372026958916594040896) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 9076861042636729712710) (lf 132506789159081) (lf 132506789159081)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 864783497901375516) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 9298239994716249522262) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 9003074085033454960744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 80396297311661228071944203) (lf 918820090991370268) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7583834157) (lf 8855446047466539712540) (lf 7583834157) (lf 7583834157)) (node (lf 132506252353737) (lf 1130512369261789222) (lf 132506252353737) (lf 132506252353737)) (lf 7986913395)) (node (node (lf 139277) (lf 918839888039215168) (lf 139277) (lf 139277)) (node (lf 3825655861) (lf 7527136367765052981292) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 7969885227341442498568) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 14563860617) (lf 7379472327789397770256) (lf 14563860617) (lf 14563860617)) (node (lf 12819292335) (lf 8855446060660679245876) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 8781587017975575740452) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 9371720694350722990108) (lf 7181033515) (lf 7181033515)) (node (lf 14027432139) (lf 1130531058946473992) (lf 14027432139) (lf 14027432139)) (lf 9298240007367613317292)) (node (node (lf 95118293049483) (lf 109962438402120) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 864786797241565230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482329) (lf 1130538758749208632) (lf 16443482329) (lf 16443482329)) (lf 1135041812513980596)) (node (node (lf 1204243) (lf 1144024264971190339) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 8855401020266358947884) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1153051256106614792) (lf 8389402717) (lf 8389402717)) (lf 141304358904001)) (node (node (lf 120956816359564) (lf 9371729694952907980816) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750441906360) (lf 7896125297933001785398) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 8707908129171172032550) (lf 1892455) (lf 1892455)) (lf 3506487))) (node (node (node (lf 2617434119) (lf 810727102260609040) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 9297969746852769595420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040681615) (lf 1130537656284774412) (lf 16040681615) (lf 16040681615)) (lf 140203773485231)) (node (node (lf 7527046286980976582794) (lf 963864884029186092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 1080969474960392256) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 140754334384208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1112522164304265398)) (node (node (lf 12147925139) (lf 1135039055815114819) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 9371765740242601426990) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9076734909961325903884) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 1351843) (lf 9297978747454954586128) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 7896125303430559924288) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 9076897063737167347768) (lf 16040911047) (lf 16040911047)) (lf 3408201))) (node (node (node (lf 9740205138888510980100) (lf 1134996725959720976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 9371810766343270563868) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226405969936) (lf 1130533258775068692) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507192107241)) (node (node (lf 1171595) (lf 1135002771931029550) (lf 1171595) (lf 1171595)) (node (lf 93696104703966975552176150) (lf 7084333445201925619756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (lf 1693418338057388088)) (node (node (lf 12282159251) (lf 774711504548495376) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 9298167915131978907694) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 7674584206371291693076) (lf 827459) (lf 827459)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 9298077826646756917264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532535098593321030) (lf 8265105225299742343240) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1049465172316979368) (lf 9076770976141740277840) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1134999475544096796) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679563) (lf 9372026976508780085344) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 9076870070726705397868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 909820592747806859) (lf 1008892084880957468) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369155863667130412) (lf 9372026939125384740892) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1728595) (lf 1130533259983028262) (lf 1728595) (lf 1728595)) (lf 16577880243)) (node (node (lf 5435957257) (lf 1008911880586788928) (lf 5435957257) (lf 5435957257)) (node (lf 101717107974313) (lf 9298023798844391161900) (lf 101717107974313) (lf 101717107974313)) (node (lf 778267) (lf 1153030365385375752) (lf 778267) (lf 778267)) (lf 14093884496544902398014)) (node (node (lf 14564139157) (lf 8855211853688846254096) (lf 14564139157) (lf 14564139157)) (node (lf 17114325167) (lf 7379562420672666271798) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 8707836070477622345764) (lf 7315693605) (lf 7315693605)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 15772016811) (lf 7379481341585722294300) (lf 15772016811) (lf 15772016811)) (node (lf 14027432077) (lf 1130538755527983112) (lf 14027432077) (lf 14027432077)) (lf 110621361578709332567834670)) (node (node (lf 95117487743109) (lf 138549740724348) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 1080959579355742254) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449493) (lf 1130531063107223622) (lf 16443449493) (lf 16443449493)) (lf 8523800663)) (node (node (lf 14161191059) (lf 1135019264605519939) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 9298167914032467279916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 7305649320498383061004) (lf 8389369885) (lf 8389369885)) (lf 141304224555201)) (node (node (lf 12819030159) (lf 7527082309176361648144) (lf 12819030159) (lf 12819030159)) (node (lf 1679561) (lf 9298122883533751631926) (lf 1679561) (lf 1679561)) (node (lf 7047274535) (lf 7969930289725995352120) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 7527091322972686172188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855844003982) (lf 1130512367651176462) (lf 130855844003982) (lf 130855844003982)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 1080958476085649452) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 1080973873006903368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130537661385048152) (lf 119311441748167) (lf 119311441748167)) (lf 7986913369)) (node (node (lf 12147925125) (lf 6346382602065745772560) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 8781713105571002810380) (lf 6510321745) (lf 6510321745)) (lf 3178761)) (node (node (lf 1351717) (lf 7896071233846752313360) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 8265105220901695832128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 8560226107782356140102) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 11342520455) (lf 92369916755996) (lf 11342520455) (lf 11342520455)) (node (lf 855780147877691534) (lf 8855337961075482624028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206733) (lf 1130531059885998102) (lf 15101206733) (lf 15101206733)) (lf 132507192074449)) (node (node (lf 1433743) (lf 1008905283517022260) (lf 1433743) (lf 1433743)) (node (lf 135802102669463) (lf 9297942734051098345516) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 140754334613612) (lf 6510288969) (lf 6510288969)) (lf 2072827)) (node (node (lf 1761431) (lf 864783497096069136) (lf 1761431) (lf 1761431)) (node (lf 9298023808193998979228) (lf 8264961099116549947444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 9076861015148939018260) (lf 1892581) (lf 1892581)) (lf 3162391)) (node (node (lf 10846928735012479320070) (lf 9298122862643030704144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 9298167929425630068808) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 9076870055333542608976) (lf 7449976939) (lf 7449976939)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p29094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee60278fae9f6f36346c8804f1dcb366c7728fa69f6b20ac3af807a9f671c942e581d507723c7c36a858d099619841e882630fa63e841014fb18bfe365a7d7c07b1f5b1da47d5c7c70faa3c1a7d4c4d107993e9e1dc85c7099e0f427d2c3a103893e4e7c9879c9f4704e46bb4fa18ffe1e6a7cfc1a1033636446bb84d1027205ba7cec58d0cc13e6e40e86409f333b444064f9780d636140368d8d0b9601946b3800300023dba7cac26d0405195e68883e107fa103c6c6804f0cae365c2e1811b1e293e4e3e387d51e053e46163814a8caf344402781d904fa359c084807b0ed21f1c3ea8d11009e0ee41e68d91099e366c32b86991f1f1bb46cc46578da6195c2c94f8d8d323e2e2d885929f1301246b34f879efa3dfc0b84f85809605c400280789f070bbc7b84f81805a00a46a0416f87720f440b78f7f9ebe1f427bec5c709aa0f427bdc7ff0ecd0c3e2ed806307bd0c361868349061d3de601981231e6d3dde028816e9eeb16942fb4f7380a202540084f7183aa3d9a7b7c1d504d6080c7b6c0df0f2e3dae41087769ed3138c1ef4f678b7e015c1024f6583aa04e417482051ec705c47b0c7991ebf206c3c04f5d891a15aa7adc1eb05cb05a4170c2e506860b8273dc06f1cf53d660bf84f09eaf05742a684c89eab122c2b74f538c9e1c9a741c39f1d053d462058f4f8b4e17c231bc41f08b918ce2a0850d0ad5160631b85810c653d3639d856e8f3f20dc40f879e9e9716d40fc4f498a9a06da258c4b10a613d1e04c80d09e8b1a6435b4f438d3216c435b4f418682071a79fc0f700493cbe04c8f2f01a93cf61cb83069e7715fc2c086609e730e4c0e3474f8f8e2052128c74f1019078e0e9802f04a2078a79bc09901a93cd638086ff0e8d1b6604c81c68dab1b542c486d89ca7394c2984f3383b23cc62ee82149e5f150c2b54f2d8a4e116a795c5410ad53ca61b68f2787260eca792c5470ad51f16423833f0f921f12791c2f51e43210c3dac8290f693c7e2ea87250da53c761c983ac9d0b0e747424f1b8da61b4418284ee9e3302640694f1783b608ec0124f159e063b96772807a9e27013c7744f1185d60812787c39107593c36027802d1dd13c2e3af874f8e9e1f2c7814f09803a164a783c5cb1e053c160cc81c49e070ee41e74f019e021bac3748dc89e03375c3778e109dff0ee402d83d09b8b1b8436f8dc49dfb07642ec85928eab1e6c3aa87d307a53bee0ea82ef00e63be61028ef79c7a1d7a77ac3e71dc53bce38085309de3009425285309ddf01dc3c4c789105a1d823d2c8210f493bb62f382031c7a20323d0c82b0f413b8e76b8ee300ed3bae76887e29dd30ee41e78ee780ee3b963e58ee390561d7a770ccd31dbf1b7466a4edd87e60f946184edb847209fa76cc5930e061a742984ed7877207543c987cb040a1b0c1e84ed5881e17c2769c5cd0be5209e41a86f50eb31d644134ed190561f2a767c2eb15913b360e981e28e131bec3844ecb895614c2763c7031d8d3b2625785309d8f1a6c29847bb8f2620ac3dd40db8d661c4a06bc3a10e55005606b801501b539061cc8e409d8b1ac435685928e2b0d9c308870c8a2f1c041ca87390e5217541b885450e2a10d63008ebc885f10bc28b84349d871c0439c8ec1872a1caa75fc54f0e293af637f87130e2a1a642d58592876f075c01b85b305ae08840fb43b5876e0d041da4ebb889e13ba3a9c0110ea61d4275cce3710013ade1cf872c9d6b16a410c85f49d67076417d821d04253ac62cd81e29d5f13841ef4ead895e3aae26085309bf7176c34c8dc185fe1b5a6dfcdfb1b7e37043718dc29bf73aac6f986e71bf53aae37786e51bed3aa61bb837b03f11cb6380872c8f7b206c3de4ea783ae01140124ea5894214c2751c5490a613a86416877a903320ac40c4e9f889213a42984c6798ce14c274ec5b5008a0f2274dc82d0f111e4634c86d68803138c20083de8eaf1d5c3c84e99814a029c5194e97889e11341424e958e0208542ec85dd0e593a4e0ec82149d23151c3c24e8f86f238ba746c1671d1705540124e8982a605840124e8781fe08e41424e2f8a9a38ba742c0ff038d3a0e380865f0e553a060ec85df04291dbe410876e9cff0dc41d9477d90361df273ec6ff0e2939ee2ef82128fd320fc3f447f1900e1fc273cc7590fd939de3f888070f6d39d62a8836f0375033e2a880ce9ce3154c7384e7385360a444d54e7186fa06ea41ec6a906c61c2a3d5c83d107e1eaa737c239050139b62e785f08bf715fc36945f98bf215fc2fd4e6b8baa1b4a728c3651ca1391e18b8e469cd338dc4174e6786da0eb272cc3611cb1399619783ac9cc70cac71a4e61819606ea72fc1db03ba0d5272ec23904b9392e72589ed052a2c9a72dc6ff06f618ac38b4e458df639123aec75d0f620bd272cc6fb0a7e1aa43854e578706391a3c1c8330f0539560f3837304ad394e0a081c48f5b20cc3d64e518a7e18343864e4d855a3932727c35d06b62a02726c23906e60d52725c2970536265a724c37502b606e2723c2a905e9391629f870a9c87058c0d54e4182fa071271fc7871c7b20ac3c94e3b827a009271cc4a1099120c641988309c6f20fc41e4e3586d60eb2719c37304b1033e067878586f206ea3adc75b0f0938c61be85531c5f05740dc4e2d8b1a161c0e2817f02fa1b5a715c08f0355) (q (ReplayFast.packedGroup 6 0x19f46cb83a904da400610182a30f431e843c94ff9832e3fe46c88d9b0dda173c7ba8d989fff36142e5805b03aa361c7ff84191b221b9c3768d9b1b3a366434c90011dae080c173826d1e3e365a800c5cb00b63e4a7ffcd870752065c0448d9113b61b9c37683b51b3636642e785a50d3217c439b86d31fe3060c3684fcd9b0a172c02d8d8707723f341748d9b1dae173c3ce87c70faa0f4426584d11b2210647ff8ff1159217dc1cd85830da13ffe20c8d851b0e0ba40b58ffd875202244ed89cd1ff70e3c183834307591ea60ec821f0ba6084c3d48d81060a366c7fcc1971fef1b9c6c847a98ba6087c0ec821304220e5c13180591fe210646c884d10dda36642d285f307520ee433182a30f521f1c3ea83d11feb170c7f9cfbf1b2d3fc60b58981024607027f7c5d3043e3f4e2098fd29fdb20ac3bf400f8236003a7f5c4550a613eee01f8fba9f4f3e9c7d08f109f5b3eb403c4fe9883e117a788c1d51e213f7e7ef8f8089670bac17484b31b3505ce40d878102e53f9e34f83549fcb169c2f94fe389961b527f0c13902e1100e2e884029fbf3224013802b1aee169c7eec3fd1ed30f24221843b0961100e2018f689de3169c01f83fd0792110c7784fcd87720bbc7be8fc59dae3e867d087d29f7711141e44fb788863b9276ac5a71da93e3627385309dc7172c1dc82e705fe3b5c6c0879d09a21f1c3ea83d09d5f173c2018eae80f7170c781400f9b2601ec00746439f8a3652181c04f1e0508560278fa680f701ec7e28595042a174476a430186020c0c1aa42159b1a013c2b98f1480f716542bc85731b2a16746cc82151faa12ec6c886431b3601ec0268ee31b0901ee03d87670ffe1e6c7718fcd1b093b8e10e86e71b0d190e2e883fd07be17c46ca8c890d3213ac2738d81009601ec3b487670f8e1ffc40e879b1d56361410282e70c861b4a755c1d91f1a108c75542158ae6363402782150ba6173c6c28d9b1f6e3ee47714215809e36542ce8d990976364403e87690f8e1f547d38d9b0d3215dc2b987690ece1f1c3ff87d50f360f447dd84cb09a208546c246578b8e195a7edc82d101215f27ecc1d904253f5e36f8d989fab17441fe8fd38b4e17da7e8c00301c53f3e25d8d988caf013c1dc84d10cae0f427d4cfad00e9195e3e587d11056206c3af878100ea00140b8400f9b26003c7d486569f9b3f241014fcb9b2e11646b34f118b923c427e3c6e71b3501f603d800100f93ece17e82129f5317442d18d9d0d063b561fe85f08caf364c0078d8d009e195c6c38ed51b0a07542e58fa91dae080c1738fb51f723edc2e78d9d0d063ecc7e34fb58b963c4a7d4c04f1f6a1e4a76ac5a30ba608747e285f28caf013c7d48d911f7201dc3b487c70faa195c7d48d910ba6168c76a8fc58d06367210ac6d7060a3602007cd93042a003c6c2804d1f8a01ea7e4c5c11f8d3f163b387ff0f360ff42e88fc49f8f09b46cb4fc5809a07542d385f11b3a19f46cb85c51f29190e33187190c9e365c2ff826d0c853f0e25084c31dcb10ec29845c188b209ac6b344b389d6360211fc1d50ba208142e28d970cfa1c942f883d50da1003e6ca800f1b2217440ec823f1b0e087410982fd1b3608742e886df1b320ff47ba423f83b236542598e811b2a003c6c885d119121b9c3768d9d1b3636642d286991e3e164c11f84230c0d131622c813289670b9c0078d9103b2174437386ed1b36366418285a50d3236042c9804b00f61d7c415877f096617040b844b3991204e46bb84c5084612cc29845c18ba2132c1fe83de801f174420183df09c613846c08d9b009601ec3b087690ece1d7c41687c70ffe20ac404881d0f361dfc0078d8503aa17241778204801f174420183df09c2366c2718d8103b2003c17382ed1cf608746c3400f8ba2100c1ef84e11b36138c6c084cb03b2003c6c3821d042217e413186630ca6365c2ff85c10c81003e02586e102e236646ce800f001a16942f886630cfa365c2ff85c10c7a1aec2be42159b2a364c6c68ee51b26013c7dc80770ece1ffc3cd821505ce3b5c6c285d30ed21f1c3ea83b91f8636047be8d9b1f8a170c6cb8d9d0e4a19f47e482090be6160c7e34fc9877219842c68fc7879a132c3684fc59f723c4a7e1c04f1f7201dc3b387ff0f3608541738ed71b0a1da43e3881d1f82366c2e38f129f6315f433e8fb09daf07542e58204842b013c7dc80770ed21f1c40e87d5077201c410a8d811efa366c7e18656842b1d9c3ff87a70ed21f1c40e8761105a20243af882b042a361c7d68d850d2b174c75946579e0e361210ac6951b36171c76b86e11b0a36642d283a90ba6076410a82630546198c32b85f08d2b0ee42e78fc109ca361436a86d703aa172c34a857d0bfe365c3928d9c9f87174c0ec83b9042a098c6ce8fc30b86365c39286d509960f327e1c3b907a2132c36a87190e4a365c2ff86670c7d3f062e981d9060a139410a86d504c61c646ce87251b2e17fc33385c30c7d3ee601584bd1aed3be60ea82e91df201ea772cd8d009e36447d48d871f7236140ec85d3043a084c17e8ee49f733ee46c64fbf8cfa36727dec26b04053ea602783b90dce1bb403d8d9d1b3636643b487670b9e1a643e387ff0faa1e6c7dd8d851f7a0c147d48d809f7b0ee436b8f1f0996365c2e183d09f770ee40ea85cb040a0f4417384cb0dad) (ReplayFast.packedGroup 6 0x1846c28d8702e61e743e3881d00ba359c13585cb00fe00341f08d930bf217dc2d18d951fe617fc33386408c2719f43418f86801f02040238d8d001a364c1f58d911f7212f46bb800f0b6e174c2e685cf1b0a365c6cd81d504da3d8c1018d810f2601944158d670ebe16760848072801f0204023800d1b1a0fac6c88d9307c2169c2fb85f1001e08746c285cb002612a41e48549097636646ce81d50cc6109c644867d0d06365c6ca826d0bfe16741018795105a205c309824f1dca3502007c00d1b1a0fac6c88081008e190c0358067001e3602103c755040d084e20f8530810336341dc800d1b2602047cb8d9107d6084c6888d85044e3f4c02d85cb0b9e06540cd8d9b1b0235dc267813905de05c43c0881b0fa20f4a7e6c0e31f8320ac3ba4f978342364c688804f1f723e5c2db85d30b9a36146cb81d504da080c3c9882b0ebe3efe08d80729ec7013c09c8f629f2f344408d8d111b2600341f085a70bee08746c285cb03aa17c47dc804f1f2d3ec63d082a09ec70bbc26a8f631dad3e5e03987670ffe1e6c7df8202810336347cb8d871b22364c7ff800d07c2364c2d385f10cc602046c285cb00b63f0408b8d411f7636547f985cb00b607541368fb09f83361c1d486631f7a3efe1368ff29f7b07548004f979f2e36327d8c5ff040619043ce87c710393e5e04086431a22065c7cb4faf833a35da7d4c26b01cd3e7e6cd84d507a53e5e6c08d870102190c6888d8500b605cc0ce8d770f32206c3c08f9185d204e40b64643801a0f846c980710452169c2fb85cf0c8502061098d910102013c02c8d11032e3602109c00d1b260fac7f78d10801f359c6c38fb90212003a040c0810426190e3218d9a9dab169480247bf907e1efc19f46439daa361a109cd930ba6076400683e109ca0c1436b82130b06087c2f88d111f72046c03987690f8e20747e086429dab12ec80240819b263fbc040477b894a050a040cd811b0e34447dc811b001f01cc3b0882d0ef612f425d8d771b3204e47c8400d9b26003400780691ace018c688806f1b0a011c084807d0ece1ffc3cd86570b8a365c7df80758ba23b52007c00d1b1a003c03a80611b0a017c0238d810b963e7a03acd93001a344403a8d851b1a172c04080651ace011c08486570f2620ac3af8f9700ed3e1e6cb85ff1b29195e0ea8fbc810301d46c08d8d1b0a172c1dc80470102364426883d10f9620ac3af8d11020f046c03e40819a22046c6888fb900ea36346c280471f5101ee34c86d080eb003c023801d00d6019c6b3821d0ba634446c68fe5020e36046888d6700ea364410e85d300f60b9c10782631fea1f3203dcd810cae366c17e820f073a070203ac21d0ba63ee408380750ed23e1c3e384cb09aa1f546cd807b05fa365c36b86d5041e160c32885f2801f003c030805f010201fc6c28d871b020ba47fd4f878ed21f1c3ea83cd87720f32007cd8d008e003c03580651b0a34446b381071f5d17f609983a912fe0e4c0e0400f9b1a06a40238d871b0234447dc80790ece1ffc3cd8173001e36120b9c2e91dad003e03381c2801b364c0078d11001a04042fe840702e6089c431c039012105ce2e8840707be361c43185d1080e36047c38d9102e617dc2d28fcc82e7361c2e8840707be132c10f8d85096636046c2805703aa04346b384591b2e09b42e2820302e61e627c3cd870ba2101c1ef84cb1d5e366c0ce8d770d2e3d967ba8f868d2f087c6c280570b923d922fec00f1a22364c00685fd032a068434b45fd9b1a104c0808fb10bfa36040cb8d911b0e087c6c28eb31b36173c40482e71f9a1a640bf86d69f9b3e3c6c3480980b6202476b45fd9b0e04042fe8fb1812200cc08b8d408bfb016410f8d8503aa172c1748809040900360078d111b2617f40064fab83b239ea2fec5d1080e0f7c2fe840309d636446cd8fab1b0e089c7ba8fd69f57174420383df0bfa218e2758d9b08063fda2fec5fd0d97089c7ea45fd9b0e36042e8840707be3eac6c282e900ae3fec0448863139a0c3475786cb1b221bb46cc8d9d0b4a17c42c9823f0cc619f42fe8f9b8f3a365c3e385c504da3e6a7d5cd870ba2101c10f85f70b4a36647c38fa78dda36427c3cd991b0e3abc7e64eb380b63e9a404cfab0f391ea61b68256801b364c0078d110f5236340068419032a1a5e0078d111b1a360434b8d8d1b22360426880591b26003c6888227077236140ec85d30426066c17382fd1aee366c09c8f8681bf002c06f47cd80aa0ee426883d102de1f3c00588210eee037a006c00d032a3602006c227001a361434bc5cb00b63e7a006c5f9077207642e98eb3042617dc7ba8d8105ce0bf42ca85a31b3201646cd8d950d2e171c26a8f7d0f9a1f44416881b10121e040b8800d1f6236727e2c399038d1ea66c387a91f8a36048018ff91a82063c6bb81b1075225747fe897e9ff3022c7fc50058dc23662801c4131a82361c044818f1aee06c41d4896913b63ff61b781b49f8b361c6c683b902d601647fe8fef1b0a172c1748ffb083236442688fc507a13ffe2e78fc69ff7361c1d48ac91ff62b427fec05902d6361c1dc821f1b0a07542e582e9040a1e743e387d507a213446c884191ff91ea63d48d8c9f9b1b846cd47a99b0e1ea46c281d500b6172c7e68d811ffe3fe420c8d910dce1bb46cd8d9d1b32173c2d285f30cc6))) (q (q (ReplayFast.packedGroup 6 0x34443a783cf099613842718d9b1b021ddc25e8d77005604e400585bb02363bec0398d850ebe076473d882b05ce1dfc0b843cf9a2236442fe83e10e9e12f46bb802b001e05b43bb83cf023601cc3b387ff0f361d941ef85b70bb6177c6cd8efb1b091d96005806f00d236143c88d668e9f364434ec74f1b0d17f60b68d91001e344400585fd1aee00ac34e8d870eee1d9426584e109c6366c6c0813900f21d9c3af83fb0ffe20ac45b879b0efe3e0c0b88d8505ce39ea3b2cd111b22003c0b685fd1aee1a743b28d868eef013440b81d91b091d960b68d91001e344400581991b02046c025807d0ece1ffc3cd87651b360fec7c189811b0a04cc2ef87768ecb176c3b28d8503b20bf473d469d9b22002c3e58d910d3a360408d807d1b26366c2ed8d410eee3e226c9c6e5001535062ed87651b0a07641828e7a8d3b002c3d3802b009601e46c885db0eca36141fd869c8ff3135c3f6c5230fda20a43fc45fd9b2217f40cf8d868ecb002c2df87670ffe1e6c3bb8764902f01340258d851b021f4617d8e7a8f2316fc32b409b813614c22fec16d1b22003c688800b0326360408d85fd0f221ddc3e5c4e10f4f1b946cd4791809616dc2ef8ef91b091dde03483fb07bd1d9632b8d6682db05b46c6475180ca071a3a7c00b0dd63f3a365c5dd1f6505b60b68d108d3b076400585e319121bac3728d991b36367434c85dd0da21c946cb866b15be1a342d58593095612dc2e0c6030a61003e00585e30462003c1e7c1991b0105b6027800b07da16f41dc8047079d003e00783fb02d912ce0ec800b05fa3cc436a82630cbe1c646cb85b90cd619120b6c00f07c23444025800b0bc608c41168d8d077216f40238f7d07a2366c26585dd05fa05b2103c7690e9e179a007cd110016178c118822d001e0b9c1038d8d00de177c1ef84e11b36002c25d86dd1b3110e63a7876885db197c75b42078096002c1dc85bd07da011c7be83d11b36132c2ee816d8f221b546cc8599097a35dc01580790ed21f1c6ce88150e4a179c3358d96808f002c1f687cb002320ac3af8106801f012c0cf8d77005604e40078d8d00de177c1ef84cb02e21e0440d87651f7d003e0cf8d77027200ac025800b07da01e43af882b0efe05b2006c6dd097e3662005cd93001e002c00686cb1a210036176804d03aa364c00785d1001a0f840088d8100da1a5c1ef8fdf1b3613a42e487d10eee184c10140118b820b9c176804d1b26003c2e8800d07c232241778d9b0966169c03a86630022004c03483c91ace1524084826b008e3e3436b87910d3a081c2644047887610e46a08f811b2a01cc127876705421ffc3d340119b26003c00685c105da0bbc6cd80750b4e0b9c02681d50ba20f8464483df1fbe139c1038d7702721f443bb80730ec21d9c41687ff0ea21e6c101857b0b8a00446cb809308b2193c2298d670da63dcc2c880468eef364c2d3800f001a0f8464487768fa30bb47e4800e8967170417382ed009a07546c9800f0ba200341f08eaf09c201a436b86d51ace160c2f8864f0966365c13585c50405190e3ce857d0f8e202a201c06d080517066c985a70b81184e3c9882b0ebe01ca256c4ad0a611706176804d03aa364c00785d1001a0f8464485c11b361724102879310561d7c3098d910c86360403683df1fbe13a403987778212044c6b38d4108aa00fc298877588860f22321c00d05da075402685c9040a1e6440d87810f2620ac3af83e11912134c0b88005027201cc6bb811300863da46a044b1898612c2309c2ed03aa01342e08d9b0b9208147dc879310561d7c176804d1f7d170600683e11b26003c2e882ed009a075434b8d810b8201a46b3826b03fe1e4c3cb87991056208440d875f0eee1e0432145c1801a0f840078d930ba21a5c6c082ed03aa184c3c0881b0f3208140ff85c50b82365a34bc06d09d60f7a321c2ed009a003c30980691ace04241358fd100e5184e6c9800f0ba200341f08c8907be132c2738171040e3e8a259c79710421ddc176804d1b26003c75780691ace04247d442ed9b0a003c6c9800b043a3f5211fc5490991002e1768d911b0e002c7c7408184da3f2a005c2ed1b22361c7e38d930b4a1a646ce800b1b0a003c6c985d1001a0f84040806307be13ac6c080570be2198c6c384b3047e19f43098f9a85db364c007808100c63abc6cd8d87200a364c007808100c6100c6c08eaf1b36174400683e107be132c6c38f750d2e3eba103c0430792130c10940818016364c00782291fa9011e7788d408017003c00683e11b2617440378d870016087c2fb85a51b323e9c6c9800d07c2003c2e88f648017361c688800b1b223f1c6c8800f1b2600341f08c890ba201bc1ef84e71d563e3a005cd93001e01bc6c38eaf1b363b5400683e11b26003c2e885f11b0e01bc2018d8100963abc6cd82ed1fbe0f7c26580471ace0424039875f10561dd43bf81710016038c1388ff2808f00341f08d93001e17446c3806f1d5e366c1ef84df1912115429884b72009003e04080471b1a0ee46c9800f1a22017c030805d1b0236146b381d50b96190c2e685cf1b2e366c13c84d505de081a321c00f1a22190c6c982271fa51d560d08d908c873634040800f1a2201846c285cb00be360402383b91b26361c0b9879d0f8e1f5432185cf1f3d190e04080471b1a003c688805f1b02) (ReplayFast.packedGroup 6 0x1d9a3e7c5cb00b609b441e44b98b7a0f9478187cf1da21f944068e5a84fb09f44194185830a0092256c4b909591d3e02c874e9dcb0c941d640e7855a0b6a072c5dd0421001e073800701c93b8e13886409daf0a7407182430126035276ac5870c59014602880e69d8315846c34ebf827205ba75bc39b06a92056781866910293ad64068eb19da21e02757c15702853aa61028fa107a1396e23b85e7084e396a74ac0391d03169c1e44e7b8b9e17da733c653042139861b781b89cb716541e44e5787320702728c2e91011391633e85f09bf7087c030809080f7173c03d4dc58aa206da6cdc3c90b6213226ccc0631041361e6c387808f23014c3c84d978b7e080a6c8c5d707bd36362de86751e06361e775847a9b0b3e843d34d1180aa344241ec83d0f0136062d683c89aef19d43398da29acf02c40124d118f02172c135883c99131d041da483f8a8e06da41ec7d50d3a080a419c5d9042120b62a0856e90570e840e348298bbe0f7a410c5d107bd207e2e48ef4903b177478d421387fe084a0b7c05902dd202e0298f6e900f16fc688480583b23a520b9c05b02e51ffe36e8dc48ffb074c75847158df61c5206dc6ff01b5145e28b8ec28ff7154473041e183a607820f2c1d303c906ce0d681b28fef0c5472b41ff83aa07fa1e8c3b907a1080e0ea820284030754100471d8dfa1c72391c6fd0e451c7e37e871e8e371bf438d47f58df639423e4c6fb10791c2e37d870a87a70ee41e9470d8df61c32390c6fd0e41025e3e480968f731f243dc47c1900e1f023f0c80710091f1e40387e08ed31f1c3b447d38ffe1f4a3b9c7ff0ee51f7e40f87de8fb3207c3ec413b905204ea3d7c8290f5d1de641987788ed720cc3b547dd90661f723e1c83f0f851ec641f87b08fcb20843f2476d905a1db22bec80b0af9148e3fd85228f871fd429147c18ffa148a3bcc7f70a450cfe3e1833e8ed71f0419f413b8ef204ea04bc76b012d206e2808f2a8f4f016c76b421587d608523cec1d71e95078e2cf81e28f271c047a9478180b63c1a3bbc6ff1d7d1d561c88e668e571c04760472983ae3aa2200c06d08011c9e2e98eb48d431c0c350424183b6090238bc7010e4d1c4e38087288e231c04395421183b20842107c1d9041d07e60eb81f883ef075c0fb41f583ae07d2106c1d90419181e38286068d971bfc38946978dfe1c4215bc1dd056d07ce0eb81f28d2b1bfc38b464586d239122ddc5db0d2d13ae035869481af1c0406b440580de3a02130c54f1cb5020621f83c8801f1284276400d82ea0092005c00b1b1a020402d87771b09002e007800d0016065c6c8416d84361e4a005c00d00161bbc37186e91b0e366c6cc84eb1bf500360068d87001e3604005840500b205b46c6425b84b60d1413044e78a4e117a202c081001e00346c3800b02db05b43d38d9082db00340b64213807216c41e484c1095e084a187c6530d1900360078755001e003436585ba801b36046c2882b00ae020400783ff001a364400780570102002c2df8c891d5e066c6bb81390c8a359c3c082ef1b360c3c27384048f03015c0ea8fe11ec23d9a322c05703aa09ac7bb8f610405101622a85310dd213046cc400d801e015c0408e7b1b360bbc0058f710f3a1e643e3881b103a1e042028171027200346bb44058016003c73d8d9b080a018c2df84cb07be175c6cb866b04da1afc322482b8016361c75b882a9d5f3abc0074eb79b0236146c3800b00ae020400787a79cf61e9a757c4cb09a60c3c6cd4eab880a018c2eb83df09be114c25b85309cf71014270830e9c9b06c45234d9d8c0218b26cac52708b935062d68fba8c7f0e5c72640819b1a003c005863f1b220fa437786e30dd2361c6cd8d991b3a1b2c34c8d851dc60202365c06104361b2a31fc4bd0c7d1a763e3879c81c30254070463f801636346bb869d0eee36146a083e90dc61ba46cd8d991b3a1a64040800b07d216f41dc82e705fe36042688fe11efe0f42040c00b1e3e365c0ea85bd077219ac1368d11040615d43ce87c70faa20741e8863f099602026c9c41f088d350600787550d3917f62ea85fc9a230754136866b1dd91f2e2de8f928eef1a74005800f00c2086c3658d9b0f96003c0d0869c84a316f4128469d8d3a1dda415c6ef1b21205e2ea86010b2520567cc85e68fa314ac27a47cb8dc63642365c1d90d951dfe15c814a8e9f0ee43a7477782da36423b2c1d504f2080a102c1d504091c962de8f0a8bfb1c9436844b3820601da040c7190da9011e2de8f028023000c03b400f9a22003c04085fd0966002c26580471b1a1f2c6c2877707ea0042259c5fd1a22003c040800b0bc612cc11645bb8eca002a259c00b07ea041c00587650996011c6c6806f00160fd43b487c709663a04131881d102a177c00586e91b32367434c8f1f0da6365c38c85b90cd618fc2ba85e689671dfc005416d8b76002a023c00b07ea0ee42de804f008e0f42040cd11001e05b42fe84b301011e4e0ec87d081031ddc00583f50f963614008c08100221e4a040c00b0b7e0754101879101011f2e00581d91cf61dfe17e8764896717f40b6800b1a22003c2f184b304591d9e0158078896701bc00583f5020e1da43e384b30ecb1b8c6cd44b3903a12ca07cc0f900491d3e26883d08bfb002c00785bb8dde361a1e7c1d51f29003e0b68d91001e)) (q (ReplayFast.packedGroup 6 0x3914712478d89960f4a20bc05705d20812109c59902db12ec710414b858e0b0c7108da7006e01562d981f68013052c1ff814b00c6015470c829d02da084c0048adf091e1a342eb868d061e11641088d73082e36e202ac16d029601546d385a9080e17442fb421382da052c02a8da7006e33f41f0878d1c3216a46cc81f71d3a084c2a481631c711e3602a8da707c2002470683ef0f1905e60bc814282db01546d382251c3238341108ef0829705b40a5441784d62ae20b6c16d1bde01546d380091c1a105c1f1878d9bfa13ce2418e9c882f01546d38417044a00dc2d481f706e605b4004878d1ae6048c12e834b1cc613cc6e9886387522b42279cd63082e0dcc0b68def00aa369c70682d5032a35fc0da8d8309e606c42688a7a8f1b33f402a8da70ee636e420b8225006e16a40fb837302da0024135878d1bfa04a472e8ab88f1b33f402a8da70ee636e411285a902da37bc00481011c1a15846c386630cda17d42e68e1e8ee7089401b80611f01105e02a8da71c1a3d4c02a8da7006e38340fa85a90b663bb470c42a39dda38320b6c08b0011052e70c80551b4e38343748e210dde0edc6e94055801238340ef8055024e048c6fe8d6304b600bc125814b1bde0f8c0b684131c32166c33a87fd0b7a05be74d880f0bcd05b6706800900aa049c6fe812303be096c6b1824b029637bc1f1816c82970ffc22c814b1bfa387c3368e190d1a0fbc5934055801204046b98f4b1b0601546fe81291ac600bc125816f1bde0a8c70c829d0ffa1e1c3c58e3d0f4a1e441528db90752218a151c40d09063a520b7cd73001201546fe81291ac60254125802f03be096c2068f4b1b060404706816f1c323a5421380ad0ee61e3c15181e082df0fa40b6c089155101567a58d831ae638342b08e0d02de014c02a8db91bde05b46e98fef1e3d05be004810102de017c3c684171c311e3600481011c1a0fbc33a8d8d08f637bc3f18e3d0f221e32431c16d1ba5105e0048e0d19fa3a542a4841f1eba3a944108def07c634444318adc82df0f841ff84131bde363470c414b9d2a15246c94009807238340b780091bde052c7838e191b4e105c1f083e31bfa063c2d38d7f0102358c12d8f490496045c0d8895e882f38340b780091bde052c7838e191b4e3ad42ca85a11c42104c20b84c71bf635fc6dc80311dea3afc0f04ef59c1a090c1258d63010237f468881210ac235cc79789ea9d6b3c1c70c8da71d6a3c1c70c8da70572063c0ca8d7f05c200c42d281e50f0e38f471284131fde39146dc8e1f1daf016c2e583ce9d7f3ac43c342a3831e06541514eb58826169c20b89bd0242045c7b28dfc882f017c7988227031e0a8e6e982c31afd086e75a85e6829705bc706814b1e0e38620a5c03702de00246f7805f1c1a33f41128f810b5202440ca8db907c2105c6e98dfd07521f3c2b081211c3e261c4bf85cd0ae21d042f94009807205bc706821b1ae60ffc75f8db900be02440c781951afe374c1d48f071c3208942278da71bfa116416180310242387c13685c50cda0a8c7de87a300123a840a54ebf9d7e113c6fd8dfd1c32116433a83ef0d1a04844f64ebf82da374c2038f1e843705bc70683ff04351e366dc816d1de1086e0ca8dd304363c7a14ec6750cd63d846fe421b80be06546e983a9021a063c6bf809119fa37ec2e88821044a36e42748da700a609ac16180310436195c2b985c503ca387c3c3878b08a63f043d2853101c60a7404a8d62853b0a7412180e301263b5c2a880d084371e543cb8e9b0f4a079415185950cc617c20b8c10d00a105be0b78170833737f42d3808082e33d2c6c1416f8f1a358c0198d831c1a01740b7809107c205c46dc805707fe37bc26885cb07a21f5434e81731ba6066c75f8d7e82e301743c68d63006605bc04c81d902e237bc2ef8fab004a08441cb82b30616066c3bd417180ba05bc13e878d1ac600cc0488d831c1a0f2c26884f302e2104c70c41719c3e01742f1866b15ca3dbc346416f811e38346c1878d1ac63d4c6d381711ba6086c113819b1b7238646bf80570b7e166c09c8ef51bde0fa40b74ef59ebe201c77a4f5f87de113c6fe417180ba00cc04c8d8319fa1bbc3768e191c42389410f85a51b72015c1748f770f321e6c7af87d31c8a387c2e281710be21a246fe8f83042637ba7c1c4d107c60f420b8c58b0ba200946f7813709a205c2722c5cd1c893dde0ff87a704da3bd46f74863843e36e23c6cd831c1a3ddc6b98f8310c61e347a9c221044a3d4a3c6c8631b4e00bc1258f891ba6089c0cd8e191afe1ff40d881390f1a1df40a34f899f12131c3768e209f13369c6bf8139058607847c3c78d0efa052a431c05d10c53e0e7c183ff1bdd3e0e7068d83011e045c1e584d109e626127c0c5d30b523dfe7ec821103ee18fc0fa4f7d8b6a07da7bbc0dd03853dce1a5825c9edf00e420680909ed316d40fa416f89a205ba7b3c19703853d960408d629ec3113470f4f539de238627a5c16b03853cc601c841301213c7e3778e189e370c4c18682e915953c1e0ca8ef09df71bbc7064ef98dd6388277ac4591c3d3bc63778dd29ddb1ba47104eeb87c20fcc4108e189cb71d843af8e9b1c7a07947668203040a0d7c15e823507121dac41ec7b305e920ce2f18dfd080a098c176830f023e19d4151847b0746156c3a54767809a) (ReplayFast.packedGroup 6 0xc6b180091a6a044403e40dd812e002469a80031ac600a402580dd00f1049625d8e0c81bb3dec409875f1c7a03746d380091a6a012c04b8e1f000e38642dc81251c1a3bac2f385950b321bbc7108dd3008a0b5c0fb8217079e36e2092cf7b1026001c70c8e1f0cd6025c70f80071c3216e410985e6820f3c0c6f740dd801234d402580970006358c70f80071c3216e42cd81071bfa03746f78f0b012e002469a80031ac6012c08ac02900f1041e01485b9022a19a4070c20700ed03760048d350006358c08880091a6a012c04b80031ac600a403b875f1f82113c0708d72812f037404b8d8281bb000c6b180071c32002469a83f31bfa0fb46f783f51c1a045c70f84010bbe113c6dc8d73009a09e404a8f6d01c5025e0018d63001234d408b8029009601cc0048d35000e38641fa8e0d07da37bc1f98dfd19fa1d7c71e80dd020e12d4224809681bb001c70c8e1f00de01a406e4107801234d40038e1907da37bc1f98dfd07c2387c414844f01bb36e40718d72812f137c2984003800e38640048d3500060f841f983ed07ea37f46f78e0d087e3bdc74e85950afe16c46d384bd080238840168d7f1b060b2409c8f8703c9000e70f80071c3216e40048d350006369c2cd866b0bce204c7bd81068007000c0048d35012e35cc02480dd021201da06ec0971ae6387c0038e190b721d7c7bd8819102619ac2f385751dc5025e04b88151bde387c0038e19089e37f433480091a6a047c34689ed07aa27f406e83fb1c19037608f866900fa1d8c3f284fb08f5025e01e88151bde075c0348099004a037400180a11c3e001c70c85b9001234d467e8101024a37f4334807d1ef6204c2f385991c42025c0258d83028213047f540979c3e001c70c86690b72002469a807d1ef6204c2f385790aee15d43b187e50ebe20643b0813719f21d4c320847708f618f41378267083a157438f8097108d365e2638e2081c709e46cb4003902a37bc0048d3519fa0004001802d0056369c6bf85b51dee37f47838f0d1ae6387c0048d3504e2038c7b5876300f93c3622a84b09e0f002408e8d349def0fe47744eeb800e38643358e1e902b387c0048d35009e001c70c85b91e0620546fe80091a6a013c3ea87691dd63bd608d80769dd7001c70c80091a6a00b40158da71afe16d477484090547131c1514815801234d40278e1f000e386440a8eeb0b3200ac778ce21098e35fa775c0091a6a387c0038e190b72397608f8f12902b16e440a4007801234d408d800680a3169c2058ee8800f001c70f80091a6a33f472e8def009e3bac1f0805107d6358c7068029097a35fc77a87610ebe3a6c71e83cf1b72174c0338eab1b4e092c6c681e10b420b0c7108ef11ba53bd60048d351ac600a40394eeb9c3e39746f78eeb0f9e36e2775ce1f1cba37bc2e180091a6a001c67e80671d563c346d34eab808a3aaa774c03f010139760038e1f001234d42278dfd0cda39740258d83080638341f88ee900f93976003844f1bfa01a40048d3519fa397477583f11c1a137c25a8fea9cbb387c0048d351cba35fc0158073000e113c6fe866d1dd13bc610e8f749dd31d8c3f287611d36113c6fe806919fa169c1fe882108aa11dc2138e9d02e23a946d3803f0982358c71085a11b193976003844f1bfa01a40048d3519fa3afc72e802d0052369c6b183fd1d3a3f0c4104ebf801234d41f88eb5897a383272ece1f000e113c6fe866d001234d403b87630fca010c72e84769d5708647c04e5d884e169c0b843cf8b8a0f3a003c0071ae537ee11185a903370b540fb4007801234d40848e1f0336358c0038027000600b40158da71afe16a425e8e0d1bf61d7c03e83e107e202046fe4dfb801234d4084827100923f3250ac2c51429001e70f8271001234d408480491bf61d7c7e080068337002469a81091c3e09c40248029012a066c6fdc00900e634d250ac5a103c91ef6156830a8f77100c0d547999e1601e2028c03f00a11dce2d3840f0bed10660048d35004e00b40fa8da6882b047403b431d9dee080a0ffc4150bf1066e7e6875e82e30ff41e4416d8bbe08420a5c5c3009e00a408a8ee880a3002469a83e107ce066a004c00900a206846e9410f8cea0f942f3405180123d9c004816d0832014402e810f0066048c0488dfb033a08946dc81971afe0ea46d38d8305860ba420b87bb0639043e02e810f1bfa00240b683131ac604640a5819d1afe05c41128da704b6092c161899109760b820b8cf3102d9052e6b18009011206746bf814b0362369c12d824b0586283c55283750369052e6b18d7f036205b4189800919fa00dc3b985a9032e07dc0fa8db91b060c341b982e9036a2852087c10f1b7201440a58d7300a609ac32b87971ed600240cb81711b05052e0878db9001205b4028844f08a206746f78e1f1afe016c13682030f321ef40cb8d8307520ba418e82b90586052c1128da6821f00240b68419021d05b60048e190dd605b202bceb11b7101460048cfd00a2386437585b90b7a388470f8eab1bdd014602b80511bf9015e004841900ae36e4087c21f0bf21a2471240578b9617147b08dee80a300240288fef1b72172c2e28def1c3e100c22c8d831ae6015c174826b03fd01463cb8f6b00a23fbc6dc40518012172c2e28def1c3e100c22c8d831ae609ac08780509b1b00bc1258ecc9b0f)))) (q (q (q (ReplayFast.packedGroup 6 0x24c6dc80091a6a01346e9813b03a63be2085c0291ac602647534097800e01940348def001234d404b8e1907da02ac00180931b72042c0048d3507da013416a813b9afe04de0158fac8217004c7be41078b6a102477440ab8006001c0498db91b0639446e940978b52000c1098ed28127019c13e400781263ad404b8d63012635cc0048d35015638640288dfd02163afc26f800701563862003c75f1da2025c6b180930086001c6dc8cfd0b4e01446fe8ebf0f023f746f740ab81261ba46cb40978126025c70c84c71c4202ac3748e0c815712f404940979ae6002469a81030052024c0038db9009212f470680971bde172c1f580ab1dce041a055c093097a38340048d35012e37bc1f580071b72172c1dc85a71ae6040c04a8029008605140ea804919f233ec1e48427026e1d843af876d0ea638f476880ad0156080c3d3874f07a20d9413982770556133409d833e812f169c049804302e2107c04985a70086130c0b88003014211342234093800e36e40048d351ae601240018cfd1afe00ac0498dd3012e0404039829d1b06051c2e585bf1bde386403685a707fa3644226845309d214c4097803f0ee9051e6b980091a6a01240038db91afe00ac0a34125807a07d204bcd7f001234d40038db9005635cc02480971bfa042c039875f1c7a195c6b980091a6a01240038db91afe00ac0498dd3012e37f40858073053a360c2e585bf1bde38642018e0d07e2049214ec75f1fda3e42092c1251c32002469a8d7f0056001c6dc80931ae6012404b8dfd021601cc3af8ed10f0237bc1fe87bb1ba636e46c1830d05d22732092c0931ba61bac3778124828f025c6fe810b00e61d7c71e8656824b049471040979afe002469a80071b7200ac6b9804900060424039875f1c7a195c2e58096812735fc04981471c3109be73b84da828f001c6dc80091a6a00ac6b980490212184c3c840df8cfe3d42049c0091a6a00ac6b980490b3a001c6dc80091a6a037c6d3802b1ae601243af8e3d0212195c04985cb1c4237bc2d28146840f19fc6fe414780060ff46c340df9ae6001c6dc826b001234d408482230b5200ac02480730ec21d7c71e8fc10cae15ec06f8ea1001234d401580071b7207546b980490ea602546b1803d0efe07da049c5a1059201cc3c481e4800f001c70c8147001234d46b981090006176402482071b060a746e980931b4e1c9c1f0840f07fa01f47068def0ebe134476883cc8127024c137429d8b4e000c10e8ed284df002469a802d0212012403987611d36285471085a50ebe3b440f285730be2041e0048d350092041a103c0091a6a001c70c81471ae6042400185d9040e0a746d385a904dd0a760048d35009200b403987610ebe3a6c76881e50ae616542f8810787fa0f84083426f84323b4a103c0071c3213ac6e9806b19fa3aac6d38093858a02061618ef0800f35cc049829d040e09bc00185d90422098c00380091a6a042403e87611d3633f416c8da70b3607942008d63010216c471086eb05921ba46e98d7f033e3832103cd73028e024c0048d35021237f409986751311020601f80070006176477b80811bde10242de8e0d0dde1f346e982071b050b662da80451efd09be00185d9001234d467e8027005a369c2da841904de07da14ec007001234d46b9810900fa1d7c768804900de011c6f7426f842218fc7ec420780d60bec7ec4007801234d41f680071bdd074e02085b305b207da09cc7eb09ad024e00182071bde01bc0048d351ae604240248cfd0782001c0048d3504de01dc7bd8813053a1d8c3f287a50ec23a6c37786e91ba6388471282170b62369c0e9859b0ffa10042f382431ac615ec01f8ef71bfa131c6bf8139083a024a09cc007001204e469a441d884e11da137c0091a6a00b40158da71afe085c6e984bd1df5081e0048d3507da16f46b9804902123c2c26f4147801234d46b981090092198c103826f028e37bc0b78da7042e374c77d80091a6a16f41f680091a6a12f46bf802b1e25051e0018cfd00de051c1e0ce0d07f620a422984b51d49051e1e0841d1ac600fc00180070cc6002469a84df0ec21d8c7bd8e9b0f4a1f9440986ef0dd238946e98e210d02085c6d381d3005a166c3fe84c70bce090c6bf857b012604e609c8d8305f620ca049cea10ea6051c04981af01b10f0620e8d63000e109c21f843b088637f425983c107f6130470644df801201f469a44c1800633f432385311dfa1a6c77644b380de198c00180091a6a33f44148653099611dc29884050fc61f9c27482e71fda1da47c28d82883b000c0038663001234d40148077083a1d8c21387e51c4a1a0423b8dfc800f000c00480071a6910760048d35005201dc3b08e9b0802369c10b8e9d1ba60fec77d44018b36363213cc38f1cc509be1378002840f35cc001820704df3864109c67d1c49081e0048d350212000c2ec8e67001234d4024806f1bde0fb42de8f1482df16f41f6802d0b36038206ec3e10b4e17d204bc44d1bdd001e1f9844d1bf9000e70f80071c32000c6b1809701ba369c0a0c59b0b7219ac0b78d8c826f00a402484b281bb001c70c81371c1a03746c184bb1c421bac0cc8dd2826f04dc3af8e3d1c3e002469a81411b7201341e741419dd604dc7bd8813012e387c0038e190b72179c2ca85990dde01147108dd305ae085c0fb4137812e) (ReplayFast.packedGroup 6 0x1b5a7e1c3931e153f0674e8d4104ad3eee0dd818b01a93a360dc81bb01323a327dcc16703793ece1bb81630d660b7a79ec2091e790cfe2ac833e9f63107c23f845e9f5f0e7407f81c88ea70de43a94e57818637f2627cc4f0a6106360c68e569f5b150c23f85688a4f117c29385689f530dd47174e7f8e7a39fa7d3c0f1038d025e1cb80969f470e843894fa182fa0e641834f9f8c9e035a7cec34f0686079c12c457385020a1404c857288770dcc21d82dc9f37189412e45238e6a122c2b443378c561dda17cc3a1039107e601e825503f10bde17c833705ed0cd619a83330a451d3e2a4841f1d49105e3a78fa1082d3e6627086d49f2f159c3a142c9859207927cac43d0c593e4e19782289f23031c3164f8f812206841154f8d8c4a034a7b0c40b1ec13e261fc8f87887a3a727c2c03d0b5e09540fa4f838b9e3f4a7c0c12900660242777ceef1d993dfe2cb85e69eef14fc1b4870c82db01bc0b64f7588021e8c1504f6f84d62a8a0a5c3e702953db61368fb1079d3d4e2d68039081a3d4a309c04d0c260f3a773cee71ed6265414689e29ed70a24148899e9dcf263c4d98297135108560278ee7042905be027816e900f016c403412f88b204ba7b3c6790c5d3d96095884c9ec316b47a94f5f8b5a10247a9c43d07913d2e027807883ff1a140ff41058b0e18d2056c04b00e5025604a81050159038602786710b2e0fb42de80e08f473a6c3d14f3184e204141504f2f84da171402682a10f42080a633c26d18cd036e2a5837701b518761048327045d185e30b861d0b253c7e0ed81d904fd062e738803b1d41061e0c3818b00493c561cc818d03893c360bf81c29e1705fc0e24f07873206240e04ec986fa154c37f8621083e3b2434a47d18fa2118a781c4811fd13bee44781cd10bd3be633c82808f131bec3c44d358aa634d2750c5531d413bd60628ef09d57022409a42878aa63aaa141c28706960a0a778c15d1e9137f61ba8dfc9ddb01a41ef47158a6a133438a4eeb89161d12186c20906193b8e39a86511dc53b9635c83088f131e243864ee3873e1c4275fc49b0e893ad62a38e489d57056c7504ea98a8a1cc42b74ea186fa06e2423c545108d15d62a385749d1712442bd47f18e821fc26fdc5451bf5083e2ee820e9cef02840da4e678a6e1f22253c4a7028539761c88e649ca311fc2b54e3b8a1e15b2714c3711cf938961b78e2e9c43019c1064e1f9f56118270cc48d103538361ca8733076137f60ad81b49bf71cfc73e45898b123e726f7c53b0e19374e37e86c105521f1438f4db9904e19126d3c6a91c51366615e81b29b2f151c7aa4d8d8a823d526c3c54104f910c6218851d0ac5360e31d871c9aff08241404d7385520c5c1664d638e7a0ed269ac37d1cf933f629d871499f7123c32980f308bd33e6044832d0355211e39d8f5481d7109407546198c3e18642c94833870e18f62ac863c90331a8c3224815870e1c7a3f8c48b0ae11f9e1c78ee48fc703cc13f47cd86460eb23e0c55705b119061bd8640816702fc05947bb8c761c82059c0b3004903ae075809e8f131f0441c477f8d861fda109c21308551dd606381348ea7151c3a9476d8a823d723b1c7310ad91d4e74881b9007602dc74545b986c616e2320c5450c811c9e2ec820e8e47122c2b5420786f2081a34dc5450ae919a632982808c831cec268463f90621c2a31ec6bf0e3d081e2a382068beb20bc3e445b9859e1ebc41a870a8b3b1c3c12c459583ce0b722bdc50f0ad515e60b182de8aef15042bac50f1eb915ce03380248157160c055455d891a20b226fc26505e513463118e7c899b20e4261c7e10ac5130631280c704b912d63a08f54879b1bf436282a907990a8e1ce82a289670cbc7d54477908220c43e4444385c610ee1a78258883b0e5439c83b2883309cc39144158dea101e3ac884287fb1f0442243cd8f8a1c8a1e0c39107650cfe362871e85b30e2c360871e85570aa43df42a381de071a14ec32f076909f6280856c84ef03bc14242738fe22112109c7c71071081e06181ba82e3095c11e862c828f132409bc0431b0102ae2c6862c812f082413f40818a8e06ea02bc38f064a0ec2004c4071b31001e0328e3a8007001c00180091a6a33f422b8057005612c46bf405780ae000c00384591bde002469a84511bfa0f9c04b841480af000c00384591bde002469a84511bfa0f9c04b80ab00ae1d843af8e9b1da21e047818db90ae6086410e8da71ba600b450a808103c9042e032813d1d4d03762e58202812f000c0038009012e34d2055c0070006002469a80ab012f013c04b40ab800e000c04b80091a6a02ac0158d7f1c3212f415140ab801234d470c83ed0b7a3c2c0048ef51a69015e003800308b2000c00384511bde37f402b8da70006001c0498db90b9602ac0048d35005a3972055c0070006002469a84591bde0fb470c80030b9a002469a83e7040e037202bc0070006002469a805707c211646f783ed07ce38646fe85cd0b5219fc2fa40578006001c02b809788b237ba02bc0091a6a015c6bf802b0006001c0498db9009a3eb202bc1371c32000c04b80091a6a001c0498db9009a01046fd80ab027a015c3af810b00f104ee26582e71d51015e00180070126015a09bc13b026e35fc02082d51ef904de0018007012636e40048d35009a04da09dc003000e)) (q (ReplayFast.packedGroup 6 0x281c4e18a0313a60aa4360838b07260714742816b13620bd47908d82a15b0aa484c50ab848a1daa2d9c5b30d6d343608d81171a1942a644e81cb123d429e0ca81c4a14b08ac114808f0be1428e52981cb170d428654c81cb17d1427e19681eb010a08a283fcbe703962a5a15bc69f056d34ee08d8d3a9e4f3a145af45f586e23c9a28fc51f0be941a678583411c5d1816742909f053641a483f41b78aa205640db417782ee181284fd06917ce072c54b879f9d1e1e7a834cf29053a41a27dcc54d06f203247dc509d87260712606c60d181940b60b587f6836f032c0db464383aa190c10042759c6e1bf48168274a10f0d74386451f86c638dc843851f05b10bc613282f0a0b33cfc82c80249db3176c76c509b865e358a84cc23506be1daa800c36f1e4d303635487088cbf197c6068b3f0c1e307232fc65f0c16400232fc65f16790cde1bd8336a12f1444715509586f60d52849c209064e3e826c9c4511b2541fe83f8b5ea123065c0e2508f88a23f3282bc3a10e02397c73e861b20ad0aae1c482aa96ff423c5bf8b86a11f0c6c18b8ba4859b0aa4166508d9e161b5278fc39d01fe3c7a826c6c12099007e00f801701a5422e2a58e7ca11318e438d50758c461cf483a508785521aaa7f5c6ff0a9612842828feb09dd42161b18deea10707a40428230a103075c0ec822aa0ff40141498be6819b07a4066825aa0fb1bfc2a7841f20f714c425782609ccb00cc069475787263992355c6fd0d8209d2353c7571d9915f635386ab0af941e62e885929d7b152c75e506f8d4641ba82fc54f0c42417a83bc72f1f3d2dfe18c8b7ea0eb152c7145073812e0d3c79e460585663cf213dc27b0c0941c61c586c51e460cfa3aec75d105d41be0ef82cca0db3964835ce690c793df60228f7c8b4b169435b40558a7e16e201ec25d04b200f402a5053804200640695045807a00ec16d4bc7a08a41345e350458d821b0c60a4603872239fa231c60308c5407636a8dda9fb307ac80e41f583ea00dc16d465f8c22302a176c0ff1f5e107c32f82ed1f9f117c822847d0b75387e22085809abb03fc829479f9f9e2c6c14c8be68c97387c141458d8b1a161c36b425383b6076414041f585b6192c0fa41898f3e094a0c2c189030901ae7ec806b04fd352e6a58d4f0dd635726a5c6e10dba352a7eec7031fb941a6557829915d53f667ec82848a931524752506784e6135a832ce6920710496325812505b5192e16d85b305bd191e20f848108be191c3254fcb855a3f2a7fbcff716be0a3c1458b1aa0c7152c3108694a0c31bfc3a7415782ae3cfa13ac3891c6e1ec413a87bea03f0e5480f505f9b2600fc7a34e35872638d282ec5db0da5416e1c98e629f1702741aa464b8902117c3258f8aa03f1cdc80f50438b9a410a82cc17b03853f6632e8fd904fd0b4e1a782d304b1415e7d180d70baa3af2120c24115a9360e1c48d8287630e4c1d850558e221c4c32a86c8a0a7194c14150519e7e070a827c22b0d060ed2211c6190846164a826c6bf1775412e15683069f1b3e3412b47518ea207120b2c37302ca03240da5049905e38dc19f50479e7e0702822c41f08c5410e2e7872ca0830d3c12b503f90820cfa81ec5cf0da540ee28281a6a0730e3431e421182fa08447d05027838a409c0e34211861617741088067038140de2ea85890da540d63da82f69e6708c411580611e6540ce2ac87ba8fa301ac3e8480587422012818c35d0e1540be327872ca05b147c38f502b9e7e071a814c54b0d29360e3608d8284eb09d438e425f86e6097c16d502782ea3cfa812c62504b50cee19d82da8c0b181404e502386420ab47d9465b873e196c14085dd1f9905362a58377029940861538fb2a03f193c3884e838e5e3a0a80ec15f05b5406e3108776829b1acc34a414980ba01940d24005829a00140a450178ca6405a80cc163055e403a80bc0ff1e0540560bf8fae8c0f197c30350138c4a3c62808c705047a0d52006c17b0019403e0ba877a9e7f03f479f443b8c121a8c21d4f578a0a12847ab433b854e1efa13ac33b04ea0bca07cc0fb01f10b960f782e490771ee441d500d82c60b6a805c1ef1e3119362f7864ca0130c64566500782fa3eba402c80500ce071a802c28f05362dd2801c151004940063068b2e9d0f14ec29f8a868c0f0e7c74344238846181a7ffc2af00491b3e7c282e28d931b3c3644ffb893e136a7fcc295155d3fb60dc8fed03753fde1478ff5852a2bea7f9c03d1e8d3f7e1c28fde9fdb00ec06a4fe5837606e401d8f369fc3079c1164fdf87062d4a7eec2b106a93f5e2c1857f0dad3f4e12f82e29fa301ac4024241851e2af204ec09d04813f3e14d829516793f361d0872c8d931b242c94e8d8a9a3a327e5c39906a93f260b581a69bdf182c6f7425f869e097a7e3c6470c96164a7bfc3750371193604781e704611926324864d0b253dae7e18fc6882f172c20b4f698b7e3dfa7a5c3eb1e9508561f58214821f16f408747bb871a1eea164c5a105913c061478f6a815b00ac056459586e616523b3c3f50ecd038e02680e28caf014c32b433f87160cfa06ec05b01b938361b88e0c8ec715143b14dc79e021b7437286e31b8d07e62d781f89d2b01147b44dfb86e237ea414c4131d2901be03788288f3b01143ce4817872a1cac40b87129f8f035c7d18e410baa) (ReplayFast.packedGroup 6 0xdc43944d43849a350a3d1cecd0f460a927a3cf47141218444fa4f478c1e18344fb4f0f88923a92751c5431ea91e8620f8ea28edf19b47b640958cae02543b78796853f016c13683cf0f420a7a77fc2e71c7a1e9a762c02d00ed38e602680769be71fb426e4a798b963bfa1e9ced107a5205e40b89ed08ce27d240bc47308da2fca3bbc47108ea27a2394c73f0d951a862a085011c7117062d6862d0e0a170234bc3710e7e0eca2bcc4850ad511f615683210af10c3e413903085db0e7441581c502ea03e20c6c539061e259c53c90ed031a18843158971052e257a0c6c539061e259c53c814d12c60c6c176818d21da14cc2ad848108fa25c43a589690d2e13fc2f286a31c82433a176c539061e259c0c690ed09020bb4313c97105222582187c539109229e4876853306e2189c18789750e6638a436586ad102d0c3e1878a7920c243b22afc3710e7a406a187c53912da06348768515090225c418787bb0f8225848038964861f14e453c86a112be43b40c6848112e211f44b485e50d7e13ec1b888430eb21bdc189828d1e1e25820c6c55f0a7229e437f90ed031a259c394895f066e0c3c13047298a7243b453c818d12ce1ca4310897106e20a344b08e5d12b91ca653c8539031a259c1b8855f0dfe43b429987770d2a0c3e1df84bb0e661cf43a7896912ea25c44b684ff0d7e17946fb807b1be5063653c90ed0a721a844af8297051225c44b0895d0c4206342f4830e8d4343b420f8a790dfe14cc83d45199c822592210c5e90d1906362af90ed14f2188429c818d09760efc4b484ff1bea05344af879d057f0934005418d884214e4876853314f218841df8969078e0f140a689630abe418c130869706ae0dc4394895f1e8e1cbc4b3800b12ea13fc15f86bf0d8225b40c68964857f0e1c18d851b0a32145415f8814884314e4876853314f2212431083bf12d20f1c1e2814d12c6157c28d85190a2a14ac2108ec50b26418c130869706860d5c1b8872912be1cbc3508967001625d435c831b070e205427f82bf9082210c3ac86f5057e42aa313c6270d621a523e2c6fd046a1f143dd4f4b805a3d2a0bbc32702ed3d6e1968f5aa01f054c8074e878a6e3a1a883c5411c750b2601882c89cb700c472d457384a615ca3c4c35d0f110f361c583cc9ba70e2c6e94f1b82d63c6a40fc05b103d44161c58b4a87b30f647ff5103870e0e141c18b568c2f076430b510186ce1c2a87fc15f03de0b6a0bcc15102f106fe0df90fd891e43ee0788132a1f312ec16f50f799fa265287acddd0bed43be297845e890f01b41ef44618bbe164a211c4c90d6a00fc1e441bf88c206fc864855b090d08f62c9823d0845121e87590f488c306fc864855b08c219e40a690f488c306fc79c81bf090e43242ad8747029a1a0c34384611e063a7474290ef045a25e287acf390e8d121e0df90c90ab63ce42438747029a1acc2a5867908be1184295816307f61322879c3770d2943c62ab8814a1df10140c6806ea1d3075c874500b86e60964805825c9fff14bc22d4e3586d63c3a53cc5370a7225ca0dfcfff1c6a06fa30ac46d08e629e20dfcfa901fe3ffc864855b0e8e3cd41bb814d0d6643ac30a809d219637747ad81be82830fcc0a04eaf894a3aba876c5390a6a25aa7ffd0c90ab603fc195832d0e8e43ac4bc41bf81fa03dc79f8fff094a06fc75750eb8c460532872c4ff15c10b96239846721c90b4e1b981ef05ca0b4c16d50e983b60962873d0e714520a3c51150e7852a0a2c51e46178bbe185a872c96b21c7073c4ee4f478a9e3d1a85fd0bf13b943861948746a1bf07344e54fd3808a3f4a86ec6c114c10b4e1b982d2a1b722b414a88b4a19f25d486789649a1b048468650cf8f82101c37c50c9a19220aa7a3c447078e3d1a84bc32d02c6425a0bcc4a502f1432686490cf21230e8484850cfa19e432419690191bba436c79f4ddd83ae377286dc32d09763d6a86cce9d05c1432632790cf065a390c04283a11f9a3c2c72090c9204d435e1e480190b254356869885f11ce0a2c46550d3a1a6214c144884ea1a70a5414788c2a08b411406c4bcf89fe2f3a867cdd9219d03060608024a1a3107c7ea845a855f16142c7863482f30abc0bc41058afe0412765c03907912a2e29b85390a6a2a2a25bc4b71d95433e39b8fa92195433686689db039a29aa866c1d1039e25a2865d0cb12fe073450b50cb83a2073c4ae50c98b22162c36b50038076400a6eec1d9045134866ee8df307da3482221c3730885431e1a4834105c500d601a9002a18b018c01b80909d6f1c041568eb6a187272c0e68a5a82af057c0ab4fd386e600fc0218fd2a1830d3c1a282e2a0973e7419685949d5f0abc757450b82fe142c277406780ca019c82550bf935a0a244cc50bd814a28a285cc28b16b942de2508ea5089213ba4bcc979216d2f7629b853517b93ffe72f8fff06a942de55b90b9154d25e685b8978a17700a408980e0a1730a2c4bf50b38a4a050a4bcd0b312f142de14a828f154542d62aa84d6a1670a244bb50b181e23c32790c08902653af61cc8fa69bb303c44154699a15e1a6430289868d3342bc79086051c82274c4e1831713861cac32a865910de0e543898699140a0dc475e4699865e0e5438986a91bb21a647b54f21876a0c4c19190af1e4101563548054a15f0e4c7d34f218c0a))) (q (q (ReplayFast.packedGroup 6 0x1f42f58109222230b41288c9b020a00ac63684c70dd2328a082c07d222230b408d807d0bd604248888c2d04a2326c88482230e061bfc0708c9f087a1ba40828ca31fc216ca128c5b504a232642048ee91f0e311c85d8c9e84a307e4651859907da013c087811f10263dec03b802b097a31b208ac7030e02417203ec115101a38f488885eb00fa04240fc8c3d0dba1ba461f8c3504a20b9c17f8f711851094638187011f3239ac6188ed71875045688885eb00fa04242df87050a5e14a437f870103ae16d408a81f9187a166436e86e90bce30fc61a8c411db23b74619856721c21e7208ac7050dfe198c33a867118663e5461c410b8bb61384368407d821201f408583ed009a1f2a085c07d1c7a203408485bf0bd61c0c37f811502161e040eac5b50e0a14bc29481d703da16646628cdf1db21b8c683410b8e061bfc3c0810b1f1233143748cbc8217042c1f083f90f2e3302085c5b506a60d1c294852d1dd2132412e810a822b01f471e880d0f363dec3ca81090b7e17ac1118313068e14a40eb84f703f201142da9109022a07b43ce84091ebe041c18f82d506523a740de825103aa11342ea8cc508731b7466341d58ce216fc0ea8353069a1bfc3808281222a2eb413685ff11e62df45238b7b16aa3f6c36086a51b710946382852f0a5233dc6608ed90dba000a08ac04d0b2e166421c8cc519ee0fcc08a83fb1a82315a0f6c1ed07e619d42f341ed8e0a14bc2948cbb19a63b6476f407d809a04242f5807d07c20fcc1fa83ed04a207e440581eb03da013463087918f220f3c3e94c619d3a013429481d71ebe041c3c883cf175a11346c98c5e975b1c1429785291a02330c76c86dd1a05202e3c883cf0fa61e7633d879c8fa7334465d845918c119ee0228353068e2eb221cc5970b3233dc6698f89198909461e7912883f31c0c37f878080fb013408485bf0bd60f3c33d81f919a219d408f807d05ae0b546808c790b3200ac102c5e7087238e203ec04d079e16d42df820505ce1c1429785290e02075c1288d031db2330c03e878d8ebe3b447f18a7884a301341e787030dfe1b743c641f98cf60424884804d0bd61c0c37f85d50fa61c9408a880b04a21e5c36e8c6918fe07e42d98c5698ff1c0c37f85b319ed31a62da87050dfe0b5c0f38cf718ae111431a4251821217ac02682510fa5202e66a811f00f91f4e88485d50bae1c0c37f8cc70dba1e04662467b809a0f3c0848791221219ec40688131ef604543e985d71016114462f480b82120134128867a8fa716d462a8ef71d62330a33dc04d079e44242da8045021217ac11191110e0a1c0c37f87970cf6175467a8f5f087a337431a86e91fc21e362d98d008cf71e5c02683cf0f2244242da87050dfe1f4c2eb878d000619ec7ca47d3a21217847c48cf48f2f19c47b4478d8dba442438186ff0bc21144634878185ae16ca23dcc9d009a33b41e7879b1ef6045462887d30b6a3bdc3c08cbe82170b543ce4109a23e17ac1119111186e327402687030e020044666811f021211ec6768459197e20247da82e7005200ac7358c5118ea33c404c82ef021631fa23dc6ff0e02171413683cf0cda3ef43cb83a30fca11ec2ad874719e504262f58223222230dc64e911f002214bc877912708b90046026878d197e11342278ced18ca17141e781090f36202c7bd80108f1b1f3c688878d19d9447e2f58223222230dc88f9121197e0fac0cc8cd8a25b199c7b65121a21217ac1118c9d222230dc12a85d70f3a33b416a811b18ea00ac309511f8bd6088c64e9111186e31fc88f8cbf04aa0cb43ce511f808a088c8888c3706a61c0c1a3870107d60f9c66c8ccd020e3d7c25e8c5104ba31d462181130f3a3d8c18f861319e239ac6764bad820e3d7c12e4255848644242da804d0bae33b45d68c5104aa3bdc6758ccd1ec3199c08f8f6c975b44242eb8ced048601341a983470142044c12e8f6d1f1219b4666478d88a231922f5c5eb222208ba2f5c78d225e0d341a8852d03ae16a483c91090bd2173c2f585cd06123d845d6850509d92eb61a3834d0e02447c1d79121176a2eb4891c6bf1a154486380831917aa1b046854f6186a20d3418481d70b5241e42968f61198e448c89884ec9ec30fac1f3911f008a0d4c1a3835119d2335c25e84bb1ec2014416f825d0f3936166c28a788f1b44b4897911103ae30dc2d490791862442461685cb00b60d4c1a6870106a2173c2e68309187e0a0461d8f1105d609b43cd91210fa61e3289cc4e50da104ee2e5805b0e061c04368813b0da541e6382870320f144de37786eb19bd310e014802b188544d62ea8c3aa2671bbc61a513189761b846624665a21216d4382852f0a52075c76c85d70dca340c3328002a2171b7488584bb196944be884912d195e17a488f8cb8a25b44442f1822ea25712ec66c5129997a3374893c5d72211449666c83ed1869448e1a9834d05021c0464b8cc305d609b4890cb510d7e2d5a88fc347069a1bfc380911d875a1d1288dc7030e0240f288cccb90dca342a88bd0ab20f544562488f350d1541ee83d8caca2270d340e25111806e075c1a69026a21f1b94663510d869a071a885c6e50dc632b2884c7050e06075c2da8592a1db16f42df8c96a19f1b9465250ab8dde1b8c65b501ba03641ee3728ce4a03712ec3728d06a00f336c7a98cca8e53) (ReplayFast.packedGroup 6 0x178c08f91090b6e01f474a82430b6a0014382852f0a52075c76c85d70cea0f7410d82fd1966315c64a42fda19e01343728f6d1a05094603e8e95048644246608cb1193e175c332804d1eda33d205dc3cb08ca1c1438185b50872001488480bb05fa047c02285b700fa09442e685d519d63e1410d8f1284a3011403e8251023e0114884807d000a1f3c67a8ced1f0a173c2798d030052207a17ec3cb08ca130461b40bb800a02ec17e8c2d0f9e30ea17ec5e3079644242f0804500fa0014380804f08ba140c08f8077005213cc7c282fc8a071d7c77f878c89e71f3c62a445d808a01f4128cc9f19423e140a58c468177178c022910900fa175405d845d193e32947c2811f0436085464d82510dca325222ed1090baa0114271804f000a047c22e8e3889c7178c2da807d0056086c7c2800318ee1b940208cb088bb0014392421b8b6a01f40148c4300820f7205dd1090baa01f47be8c3f0dca30bc16b87ca808b119488485b70b6a001403e852f03ae182405d84e3008a30dc337859708ba30c422d85d9043630b222ec353069a11842eb8c2d0d1a30ec1408bac808b01f474a860906a60d1c12e846509e601f47be80450a5e0d4429681d708ba017404c8ea702ae00340a144f380fa3a541ff90c5018e3a72271c46522120fee2d484c087af17547ff40bb8c120f5c05d43dd98a2316c3728c4887af119488483d70b52175c34643d788ca442426084650b6a1c0c0eb8fc70d1902ee05d807108ca44241eb82550ce60f7420d83fa881f01347b043dd8b9a0f721ebc66f07ae0fee002807d15bd0f5e2f180bb00e2119488483d708350f6602084c88177047c05d866f00fa0f64281846507f613cc0788988817701f4281910909c617542ec83d907f6103c05d80050e0232fc64e8cf10ce62bc457286c51011140e27185b50e06075c7e344e387b20fec1eec4651ffd0f6603e852f0c12119474e8e950a52111c0638005023a260205dc60908ca442403e8e95008a14bc294852d03ae140c22380bb07ba318423283d922110f76884807d1efa0f742718eaf1d4d31862ea818709e9140e2818e9c840b16fc08f86750409315e13686a4985311640e3479d987a1df636e86e9187e041461a47718dba3312352c113009a0c7471c45af86a60d3474b816c89e714bc22e44c18b9a3ffa23ec67d1ffd10e677e8ffe87c31c04675807b00050bf63e78cf483f31ba43778cb483ef1c0c38085dd05fa1b4a0cdc3091d9d0106020819a83e71b7468441c98dfe1c047cb403582362602002c3e11d3a00141f0807d221217342fc803500a24342057c567015d041e6188cc319820134333811b1ed902be37f87010d121d0a01ac07d1d2a0d4c1a38f9a800b072401a81f707c201f461b8cbf1d2a3df474e83eb07ce090c15c8427224a333408384bd18a231d46218111036202bc002877d0ee1072601a81f700fa0d1c3808f7d03920fb41fa8cbd09761414662847d0daa10e20e4c3470e0230c41f48c350976141461e847d0daa1a9204fcedd18660fb465d4035869a00d402e805f0391024603e867b1d2900d61f0807d006e02441a9852f068e0d4401a809f03f21b6c7be409f9f02049c04f403580fa00dc1f08353068e0d4429681d7004a315c0fc8f8103e600d40a1819503ea3d4c12e41f987c201f401b809103ee0d4c29783470a523a5474e80c70982111c2fc860903f213cc65d83e9199913ce1f783e3197d07e665e8cd907ca401a0fbc3e103f21e7403e90c509e630a20f9c07d06a60d1c0f981f70b5e097262bc197033a050a614c3e103f21e745bd807d218a16a41e5870506a614bc1a3834d0a520d4429681d71d2a16d47be91091d3a118476c85d702c6130473786db09920edc6df83ef0cea44a464d8bad84da2afa36dc4bb0db52dee03e90c50b520d4c1a3834d03ae3a542da8f7d22123a7472b84610bae058c06384c1193a33b463a8c51050209741368f53199a19b472641f983f209562d481d70b6a118464e807d04aa3a520fcc3f307ea01f474a8b7b0dca1b7488581f919a619ec66f4b7b83ae14a4382852f0b6a3b6403e8e9519ca19ec66a480b8e0a14bc29481d70b6a3b6425d8d030dba34023cec1d70b6a14a4382852f1db230fc1f085a9186e202c3ce8c3290170fbc3e9cc3509761f2e36e8c3c8f3b01f474a85b506a60d1c7c487979dd209723c0cc3b185a0d4c1a685b3850216ca36dc19d03420b7a352c6dd187d16a60eb85a920f116ce1368ab48607113c8864219a26e085e65a86e9195901f6181807d042e08640eb85b50b6517ae2ee8ca9221e32fa2d9c461195232fc88485dd221d1186382870308c10c0e03e8217043244441818c37185e44cc03e83cb0e0a14bc38185b51dfa116c03e8217068e0d442d94329897a43e2181c07d042e08641a3835106520c0c1f583e719b233342d9c4bb097a0b7c3ce430380fa08641948217195e013c88485dd19e20c0c3ea87691f7e00ac63a84bd08131b9c66c4303a21216dc181432980fa44242ee83290dd61bbc80d432980fa44242ee8217221632da085c7030e02177418286da82131c0c38085dd0da104163818701021501f603e85eb0212041464b831f83ae16d429487050a5e3b6465281f905ab1b746514105808a444403e8c2d0bd6042411183cb009e0944082841b193219d408f84b8820b)) (q (ReplayFast.packedGroup 6 0x1c0c1a6870106a20c2418385cf2271105e0028703068e1bfc1a88416875f040c06e8005068e1c0c37f8351075e105e2cc85a4875f446c6858cb90dc2342210fc5991e89042e0028c93058a0b0c68484bf18f5040e06e84bb19e632e43758d0881bb32e4674810301ba329c0ec810b08c20d4c1a683af043e168c07285f91d2e194c34743af83aa33a2085c7030e0214b4085881d09d9042e67491131972042c081417383b21c1438183e9022b33cc2e980df8b4e164a06ecce91972037464180df199205cc20b87951d36078a06fc34d06a207ec1838115190607ec6748005197214b468584f109a620841158f1a81bb33a465c80dd0b76040a06eccb919d203743ca8e9b03f60d1c1a683af06a633242e480df1a0a0a0413681e307522d620f1c00519260f8c1f48cd719e601447a98c5d03c633fa32bc0050e061c0455a903d1e6517266748cb902071b9c68540df8baa04ec2ea83e307d2335c06f8cf281bb1c1438081031992172c02d80dd0cae0f3c788826318d6341468585d50cc2198c2288cd707c6048476041038b76342c2e481030cae341422c8c6a8edf12f463d47678baa04ea0cdc34d06a21ae40cd413f827e394c1a081b88ebf0d3c1a282da8e57092c7ba40c18dfe1c043a240b5816a0302394c0bd1acd1c961cc817d06421ef213bc23904ed1be60778fc48ddf1d2c19b4277873a09da372c8450fc213ec2b146db8aae1eea342c0c304ad19ee1eb87c08cdf1ccc3954665871a1f122f5c537099b1f2427d84cc850703cc14145e786de1f9a2f0c34d1e090afe00282be8b2f0d4c2cb45d99cd233f22ebc7411b1916d685383b48b530e4c73f4599897e0b6a20ec36d0839165e00282588b2b00141a9834704b1161e74286608a070dbc1d644f381de20aa271c35d1bdd134640b846b0eed130618d86a90d720c3a23dc37b0c46422a22ec6211a6910f61bd84d08873178c37c44118c463eea205c2650f7d0ffe12581b287f70e8478543f98e9618121f0cf9d0b290f761c7830687b31b4489143d79d72158a1dbc4851e550ca62a18e50863f0e4476d42fd86da1d5a16bc5470ad909561258d5884a30e740e3423f8a7e084c7bb421b8cd63db210bc68504b508062bf85870c61040e175826d040101e608180728097012c03c41f9809e00b477741ed8b36179a03cc02d00f1074e15c86b6821f0dbc1e040bb9c824232056c68d04b62c9a048c24f225901f61da83ad06e21d0a022c59b021d010657585e515b900ae2a28728800b024402280051996442403e8f7d008232ac16b8cd30dd21b7c01540418dce1bbc015ccd50b9e3332002c07d0b6a3a541a9834701760104015807d1efa0b5c0e99109000a103420583f903da102c20681f90056442400286ff0e0202b437386ef0e861a046788c370bba11ea0fcc07d000a3df402081d305ae00ac23f8e9d092e0fe4205840d22120d1c1a686ff0e0207b488e80ac83db1c046378caf185e32a485585dd192a140c3b341d5997202b63778cf2805701f474a80ad00fa01040e9809118e644242db80051d3a10341fc8c35197a00ac0278798815b0d4c1a3843f087a0972020c07d012202b42da80410a5214b426440ad8122075420580ad042e32ba056c1d5081602440f68091015907b637581f919bd02b60568cee83ab01f41a385b51d2a0d4c05dcf870f2d02b63768cd88123024403e8f7d068e0d441944091808a442403e8f7d05ae02b42ee80bb01223b8205dd109015a174c022807d1d2a19ec66640ad808a442403e8e950cf602b41fd8ccc815b02b4022807d1d2a19ec66a8f7d05ae1b7466940ad80fa3df416b91090baa173c2ed804500fa3a54002867b1976334c64c8ccd19a21664403404580fa3df41a38351015a1b6c88480450bb611941eb4045808a02ec855804520f602ee05685b500fa14a429681d4808b02b403e85b50a5214b40228411017607561db83d8817702b402284130822336405d8cbf08ca44242da80050e0a1c0c65781ed08723272022c0ad01760114884807d1efa3a54002834d06a23a740ea821b198232fc65486250b9a173c2e98cc3198e0c2464b866d05d62ec210dc163068e0d4429682df0976086c2e785f909da18941f08cb10dce336a10dccaf19b207b464e85dd0dce33c20f6ceb30f9e33c42ea8cec83ab3a74056807d0b6a14b41db8041034208fa05dc3ff16f502b602285b500fa02ec10d804104a202b412a91090b6e001403e8cc1197e31c47c285cd0ba600ac6258cc318ae325a056c25100fa16d410d80411efa0b5c05d804508ca44242db8e9504860014382870303ae07546608cc518e23e142cc802b1896047c33a820503da325c40888131dfa1e947bd8cc305423cc4056826318be31f417d8e2083ab075c2da846104360c7c88485d70cea01f47be825103ae16d408f85290e0a14bc76c821b05ae02ec02284650b6e3a541218005009a138c03b8f7b102607547b6880a84a301f47be821b05ae02ec6188c3d0b521df461b421b817644242da807d0e0a14bc1a6852906a2075c10d8c31185e118476c85d7185a0c2461f82eb0f01086e05d91090436174c2ef85ea8437047c05d807d1d2a090c884821b04aa32fc64b85cd009a1dbc661421b823e02ec02291090b6e001403e82511f0a086c6258ca9192e00a435286e504da331c2ea8cc28437) (ReplayFast.packedGroup 6 0x33ac61b86730b3e047c0168ecd0f161e3c3d287e51ef60a9415083a300ee109c23c855b1e6901de01f80dd068e0f242c2807718ca01a404c8e8d01b101de0028c8d005a047c024826b00ee32741f8806f19b2140479a40ad812203742978529088e017c0568ccd19d630dc62886730852047c5988999025e1a32056c09100be14a4297844701ba001406f80ad187230942148103155623442d88461045902b633a83f3023e02b2081c67500be001408c80ad07e61e7202fc0050206017c6474103849a092c62940ad815a04bc4cb40df879600140058c33189a100403ac7871c7a037c64c81d908c216c403a40df809a1e42048c0dd000a1c1438186ff0b5a350431786350cc619e430b822d01be02440058c33189a334464c811304da1caa048c353069a0a040488005185a32146508141188d024600285bf020602446158c91188a0fcc13680290d4902462cd824b01223092081caa915460fcc1368c3a81bf00146468ccd186e31446768c9d023e092c79740dd800a0d4c1a382571a82165a03accd30dba01d2048c3f3005a081203dc34d214d01d666a81f71931016e1a6805b09d6071202fc24f1889016e025870506a60d3438080750ba2017c02d86891ea1017e2e884590cfa09fc330405b9faa0374002870506a60d1c1a685290dfe1c04113805b0502096403d8c3b19ba334467a805f07e219cc4678091164d01ee002810301be322c64d8c3500f6336a081c00500163264667824d04da199c08140df800a19b406f8c2d185630e4136824d02072bf4461809081bf00141f8811f01be327c647826d0b8a013418e8ec481bf037c2d3907881bf001446788eb049a09b464240dd8806444a048c5ed20f101ee126840e80eb012c03a80af08fa02bc382852f0e02116c2e6858680eb012c3828353069a14a437f870100ea19f42e687430cc209fc228856a80eb012c03187010dfe14bc22d8689065e1d12031c5f90cfa1a247ff405f800a32441268cf480b7168c34187430c5e18b412b84410ad5016617f9112809701640318cf300be332402587010a5a01d402d8ce907d60f8c6208cd7044e20a47c185f921ca124427684fd1829016e025805f1992018c6798059000a324c1a983470a521c0425e8c7b00b6089c62083e719ae014462e8257037a092c0d88a3680b7018c679805f199201642d387010a5a1dcc73d85d31a16329c02d8c8309ea1354574407580c633cc02f8cc9009614b403a80910b9e07dc88d807b194e0bfc2e584ef02061dca048c07500b2018c679805f1992012c2968d0b0b8e037c06e84ed09ea329c081805b80b61dcc0cb85cd188234141f38cd703fe014467f8c5d02260242081c05f1992016c02c806319e6012c0028c93044e310401683e70b4e12f466b8ee918f63174125810307a61e1a081c00519261c0c37f82c903c2074c68440df9a1601d402c806319e6017c664804b01be320c0818ce9021208741138ca718823d8c3b741098096017c664806319e6016403a8d0b01be040c674834d06a21b0456583110ba61dca081cc831a160d341a883eb02e631046538311044e0bbc56540df80b2018c679805f1992012c2758ca70d821e9c3ca8e9b01be33a41f581e31881037e0cc804a80eb018c67984cb00f601d4685407b8e061c042e786d080eb017c664804b099e13546748199190501660318cf300961c0402c84cb00ea329c10e810922462b8203ac06319e6016438287030e0201d468285cd0b4e164c49a84cb0e061c041ec407580be1f3c664405980c633cc02f8cc9009601d403d8d050b8601643ea869d01ba3b5c65340dd8a5a037202cca7907a2329c02c84eb190501ee0318cf300be332402587050e06173403d88b701bd037627581f709e901ee2e6800519261c14380821d044e329c62085cb00b629e401687d50d3a1da41018e3904c6047c330867f19ad01d60318cf300be3324025800519262b6c10e8227194e31042e5805b14f200b43ea869d0ed2080c1e78e391a0a047c1498cd70cfe2fe2031c06319d201d402581f7194e017c664807b1a0a018c67483e9000a324c2cd880680f7017c664806319d21c0c380852d00f6329c40e806300ea33a203dc07507d21d9a030cae10d822b2202fc7050e060184674805f19e617442d38f090a0a208202fc06119d2017c68584bb03e5018e2f0804a80c3017c03085d100c501d63718d0a80c7018c685406180be342c03080638dc633ca030c4f700be342c02587050e0614b42d38f090b26435c1ef84f100c201d47ea8481044e335c1f88c4080c31c0449a86c10306241a02fc5bb2225012e0258cb900be446c68586e10dce342420b8ce880bf32e40028703068e1bfc380835119e60754375911919d23424369857f043d012e030804b199201bc02f8cf303aa44642708ce880bf01840ec804b1992169c230404b80c207643828703022a0f2c0308cb9000a324c02f8c41005a1c0c1a6870106a214b41f6859b00c6320c185804b0ec23a6c40e810b03c9018e0308305223101861738cb9000a324c02f8c41005a0d343808351194e0c2418385bb19921e9c3ca879b1d363dec50a8f4b1a1233a408584e503ca01ec2cd8cf280bf32e41a9834d06a214b406e805d00c2018c02f8c6b04fe329c6648c83060e09ac17486571a1613d426a8b5081bb037408183af1fde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70a057c39d01de070203ac3a110563cfc20f8e52800f0e740034049813e2e9c03a850f0aea27542a3890f0ada1d14024839d051e2d5203ac57513aa243c1d087510ea62c441458074808f011c38940ad88fe15ba048c36f0a8e020404881b8813f0e4c1b7890f012b071c3a88e8c812342740278f3880f7107c7e7407988a2035a03bc739072a1c4a003c1c7000e071203ace8516a901c604481aa80c71cc41bb86ca80c3151438980470e21016e354831b061d016632c86550b25013e04c803b000d012e0e38341037501262a2837d037202040c581c7038a026400340478baa10d473e4029809200a403c4045870e156420c84dc806b150c249856e80631a242fc400b8dae3adc36840098e861812000c04b000200241a3834d075a143c79a40098012000400286ff068e0d4488b8219098e0b6c7a140098016002402580010b4e00143828703006241e42c985d3006a08a42fc40358bd2018a018c58b21e90026005804b00020d341a383ad0062012c000834d068e0eb406086ff0e021d1c05780351036002201ac67d015e3ffa018c5290dfe1c043a28f350d1215aa008c6830c5d002e000804b002200c401a800b18ea00141a8834705b64204657834d0a520eb40dc83a9149606c4044808518a226ec0868c65013200340e2400b8016004201ac005191a32bc00882c318ea002e1a6800a80630014657834706a200d48068030806b001464682c5058633bc2638c74802300146468caf068e0d44118801105ba33bc1628031800a323406e8aa5049a092c0184011800a08c461b8caf008e0114666811f006a26040278c9d0022066c678404f916e14bc230816d0b5633ec675867315bd011e0028231195e0d1c1a68047075a218a022c00504620d341a880450b5e00441844045800a08c46578fab0022327467882eb0089011e61b8cbf07d644aa022c00504620d4c1a681fb008a1a042d98cec808b32bc0e48408806b0fc489540118e060d3438083510b76176c18386d28017063c0e240018096016c000800b002201ec61b4011800a3234016801103ee33c401a8cbf008a33640e485670cc61a1c79a811b19d60e8c126859f0f4501160028c8d005a046c10a4035809e16ba018cc511a8233aa008cc9d000a3234016811b0022184c6764011993a11343408cbf039233641f580108017000402d804b000a1bfc3808047006201c4116800b008a1a043a1848d006901161a9834d05022ae402c8ad1023642bc4c0400b80e200141a9834707da01840e485670cc61a043438f3504b20e8c0058c97008a041a005c105001601dc652400b8b7e01d4227800a80eb013408d8fbc80c30fb41fa800506a60d346458c9b197a013408d844d05023374335826d04362afc126868719b501661a3828905222aa456f86870b2d00c60188303000100c603a803100c20fa402c8c3f0342339202cc03100ea01841f4805b0e02016436a911309ca065489240619862331c380852d00b21b540ca81a109dd00c6025800100ea037402390ed000a0d4c1a6870100c202440188c870b36011404a86810d0e0a046618cc10bfe09b458088c50d821aec321409583921b8c65e4045800a321c37f824d0496330462586871c3d00c6000846507d200c40d0800519160934803403187d20004023809101ba43b4002804519161b74018404580960004023809101ba00140e485670cc61a0479a804507460a7c648404587d2012c0008047012243b42f286dd006207242b386811e6a0e8c14f84bb1a0100c629783470a5214b466f80390b62131c0228ee9037231cc2138c4f0062025408b81b118c6049c4af4091992e0fa464d807789760b5203ac04700b601d403d80050e0230b41168c3115c21afc3608d8480eb001403d8c2d185630fc618859b0276201c89a406180ea30c2027c1f706a60d34296806f1d2e101417d832309e2159c79a4047868e011c02580010dfe1c043ab804e808f01ec1a6804703ee0d347d58061023601dc0e3898101de388203bc3f507da32f466384bb0ee101867d581f7187e30c4030807587d21f4a030c70100c1013e7758f34808f0bec0e2400180f60002022c5290a5a366a005c52f0a5214b41358c668003037402d804b000a01d403b80910002002c6bb8c8d191e30ac643811f009e038401384b88003001438080ad013e2cac554822d008a203c4068e9b1da21ff4000802d008e30c2022c045199e32ec33885bd03d9011633a804503da1af40fb8cc6815b33346758c37197e047c2cf83e703f1024606e87050dfe16b431786791ffd01de06e80050e0a1bfc03b85ad1a8218bc33186790122002c6158c87188a052c6484091849631446268c251896047c0b74077800a01dc06c811f0122323c6758cc10cea05ba048c0d9023e017c01f8005049a19cc6468c87009e12e203ac05b00960014048807501b202b4646824d19d503660028c2b049a30e2056c04b00b6024403a80770cea0fcc08f80ad21f627b2056c34d18521a3203bc2bf199d01d61e5800500ee02b40058c33005a01d43fe40ad824201dc00280dd012219d4056806908b21a34558899f045a177c06080f306463a4a056c07701ba024405680d9184e00141a9834d045a09fc7b78c2c81b343bc38287031dfa16c43ce40ad8cea0fcc08f8b27132e13143464077815a02440028c8d199a) (ReplayFast.packedGroup 6 0xa7c75081450586033c465835f062e0b3a161c29f06fa154c080802105423fb215fc29f06fa154c08080210d2a09ac831841084d70a7c0b982af022a0e7413542af853e045406881d1073a0a3c47642a58d8209d2150c62321d10a7e0b980d1050b42a408081d11df5078e0ec81db03c509fe1c881c884d7239c149892284c30a6c14988e681a338c40684227870e0e1447c41838032008411381130306034a068c10101a2211c113c1db03ae089c089837b04ad089e0ed81d706e2095c00841738dfe05ca068c1010032008406880d304c212ec194421f9142073c4a541ff83fe23ea0f1c39f03c507fe0fc81fe842b122c40d41f9842a07e428483a30b161644720817f0da613c429281d4843b1d146c3421587f607e610a81f90e6a087a0fcc227025e072c10e82150b1e1614317858b0b22390436b8dd903f2213c439886b0d86183400142538a1e3caa113c12f042a072c10e816f074239040e2837302d637640fc886b03362154361864510761fda10fc58b0b22390436b8fa2843b085409781cb1bb221da10dc50f065108660ee81d7201908561d182058a82080e28781d58ada3bac2b541418e6a3e7a097c1411c82162c2c886d307f604ba0a0c12f0a0a12847ac412f9c82222c18c81410b16164436b88990d86376c0ea81d703ba058c16d8373025e0e8c7e682030e8d04be44081d71b1604bc126800283ab16142c886b7110e07546eb4141914a3904445814111321b0c101889d0a6e13ec02d8205110d080e28785411c82162c2c886d70746441c2b58eeb0a8215ac847882a828305fc4528e411116050444e8537040a221c10184f700b63c2c36083a1115105064528509042a14ec0a042158a12080c102c32d10fd080e720888b063222941d188870662075415485b9028a06940448849051e3c2c1ce888283ff221c0e788fe83f321640e5888a83ef240c2c5859103ae24ac36986c11ba609146d641f391b20a2447641e59062399a0f1c6510501074e0ec81db073a1f8a0ddc5f1045905be38083a11cbd04be2c785851ecd0466397873511c2399c46c4113822604bc427829710e5044e42f89230532232a085c10b1186239c14b88f08217042c465829111b9042e144828d1245037629b910081ab02240f1405f849a1c32008c3930032008400880dd0002042c02f83bf215e0352085c0110dfe00041df82ae81bb03742c2859100221bfc35b858f11c2044c684810b0e8218bc46e8cf70c1619cc468847f19a5042e06e85850b22004437f86b7022622b4470870111c6342400088c711b21d0c29b85570bde1f24840882f064638dc16c88c881bb00441a3832b0759023624c8632802305bc00890a702150046085858b0b0a0eb400880dd03ca0dac46388e106de220404680dd83b2075c06e408d83b2076c0ee83b519121cdc33e88d91cb2238c140882f0aae230c71b838d0f821c7c77288c880230eb4085801103b207741b5836f076a07cc306808d10fe0464458408d8c1a164484085a503ee162c2c2801903ae00840dd85f103a6023406841f78b2242042d2801903ae008464481f7110e07540e9808901a107de00c81d70042047c06881d3033607340d041f3914a22fc84081f31912253c0e6808910ed07ce2c5858503cb104c2f841d3849e09346a2410b8022074c0f2836b03c6042c2c2859103ae1adc45681ed849a36aa0f2c3b303a700440ed81dd06aa0eac6ee836f06d607640ee887f116222fc456860d023322f464487371172230472c8557105e38dc16c8fa1116500460e9801103c642bc42640119cbe0dac1b781d306ae0044857832f1099004600c8021076a04640688849109a21dc7bb88390eb614fc42788550b1e16142c881d7210200442d281e5033607b20f2cd890496353208cc11901120ed42c7858503b2076c2c888b1117e1adc3548daf1ba218bc33c82811baa09b44574119876a163c2c5858503b216440ee81e5210221fc45888bf115a3ddc41c875b03e60c5c31788b30e6e04647f8830883e722fc29f88b10b0a16440eb86a90d6e07b66d282c307fd07962c585850112022c2fb41e383b2075c7c941d39cbe0dac1b781d30032008408080d10b1e16140f2862f055e120468681e30cf216d20f1c12103b2045c6a381db0502078c6aa41e5821a048408b8d531a7a11440ec81171a92076c1408d5f03c709b447681cd1105074e00c8021020203442c285910d6e074c0f18117024235846a9848b0375078e2c785850c5e0abc0f0c7411d45074e00c8021020203440e941d58d5222920e9c58f0b0a198c31785910d6e045c14c81131ac107260ed81dd06da0d520ddc9010d5225520d0c8ff0d52253a0cdc8770d5221520c1c62b06f643a20b9c39302df0dc472f40ad8a8602b20b6c36d0032076c0eb80211f1a43a20a5c8fb1246421448b41418652225209dc58f0b0a033c1bc862d21d104be14a829b11b9049e069825a823f02246ee411983b207741ee41158dfe0df472f4113918e1aa4470410b91621aa445f41098d9a1c5a083c08503d208a2082c6510e5901b650386c113a50196032806d1b29040e7a38999133e182c4d040e18fc21eda06fc28504a603e206ec22b1159001600283530b2e095c33c857281b3006c00980d2813f0e4c34b40499de201245e1809f174e243c0e889d5017a02c400680c181e2)) (q (ReplayFast.packedGroup 6 0x374a0ddc0d110be074c47382351206162c2c8891b0dae15540dd872f1ba624aa0ddcfa303ed045601a801101a206ec42f401d8042030c08a801d065e030c0108115003a0044093c36d1e3900762c5858503b2075c77d891f003a42940ec81d703f208aa00ecefb123e049c00e81f9a20e143c3448f2a803b049c0ec8019003a075c116808f1f1e07262458f2a824f162c0ec81d7220e143c3a28f2b07423d44853822c822b030c0ec81d7022a004416a839303920db47948595057e3ce434181230459045601080c3124e223c1b481ad03a6239c08f832d06260c9c47d89030552396441786ab03f100861d18021022a074c09382890009045608a8035110200840e9828911050456061802103a600d408a81bb8a8a05cc0dd4115839e07ca010c285074600844248115039e09c2142c3a301a20a12113c2af070e089c0e9887a855f217c495838d03a6239a0fccdd9125506468648f9e831f0a5400241738a8a126c7a640c382e6030c45688b521b60a24157884c818705cc45a80c3006a3a3c0fc41738022090c00240c39172030c0b988b503a203c44264173917200441c9836d075a0b0c0e290af109a073443f81911cc1030e0618f391169030e0c788b9074607440b9884d0186074c4568289115d063e45c82d5116a07440c78f6485ab076c0eb87a90021063e1d18173038e070c1a0818f03690b4e078804a858714a472f42bd85521daa142c1f905090a86242863284ff144c2bc421986ea08620cdcfa9033509c6423886e84db0e7416a426b884a12c2134c4a30f4109862508fb6847b14dc35488270f91087e2a085f70be6143424b87350ad107fe19286d483bb05140d9413b806a04ea007c501001d04161cf81048093012453241a18ab20f320c1c15f05a505be7e3823c82db0d7c606412f86f6415a08cc32d1fb103561cd9054808f0dc41ca8733008e19ba030c73100c1001608c8005006b09b414f4005806a04640ec81db025e00141a0836d06f219a409340d3862e0b12010c85f109207e40c140059d1e43a431281db03ae095c00c802101a600140e98126800b006401180d507820e44002827e82971d0479440d5a1d2076c0eb82570032008431280d301aa22ba097c035023204ec0a582bf025e05b43ab88ae82db04ec161414b82760db4097cf1f024f220c47381cf03f223b201ac11903b2076c0eb816d024e077413a812f02de248c44781ad053e0afc493835706e61bec29f81ff006a096c05080c7122e052c305882f107236ec6d4875b04ca09a40d982bd0f7d00d614f892703ae076c13a888f1246163c2c286090c5a3ddc4178e37006a247c6ec86db125505be148821f053e07e2097c1d703b604640ee8275024e05b42c281d90b220984136816f025e0e941d381ad039e05cc4a7811f0df60cb419381ff0d6e06844858e591b7a0aa4205882e82df046413681dd02da098448f892704d6075c0ed8275111e43a40b7860912563ddc4178e370f823af4481426d86f60a82131c0c72049098608c812703ba126c41641dd824e05b40ee885f1d1e441c14241dd851e05b4130812703ba21bc0e78e8f109107763208d9703f1049e0b681dd04c2049c147884d04c621240e7886f0c8207e2131c1d9003200740eb8379019e43a40b782a110ce1824341868710f621dc29d9087045a20bc71b87471e4a3e3c81c850710d5049e0b681dd04c207640eb885f01a222d4093837921d205bc3418687045a1d1c0ec8019003a075c79286331f1d049e42f88b50236045c09082610b1600642c881d700420a1439a8e4112561b4c48186c104c61244343812684c7076400c801d03ae349c6d88d57011e09b48298dff065219f47c7426184c60b74491826110bd07760ee829f04d60afa0eec1dd04d70d047d341dd83ae076c13a816d0b1607642c890e904ae05bc15086090d0607741c083990e8e07e4447892b124e240c3698f770d8220bc71b871d04da09c40788d6882e722d40b9887e83bb07640eb81c7024608b445a887f03f205ce0e788b882db076c0eb836d21d2095c0b686230c4a42bc0ee80190042034c2f3817310ee21ec43388590a7640043a0886f0f8221044188fa90f9221520b9c121072607640e483b30cf21a1c668826d193105b61b690e90c1207740b982bf027605b41748f77105e38dc175826b071e1f3442642eb85261d5c45e426b90e609ac43d41dd83b60774380839506a905b60b6887705262552174c84902da0a4c45042dd851e0a4443942d58dfe4252161c1d90032076c0eb827f06da0c7c2ca8257088a3c6210cc32d043109d61bc8684823322b400888cb05860e941d38e850216230c869811f064e0cb446381d903ae022411685e30bde233c85888c90552162c2c886d711aa1b0c27e86f71046209413a883111c604647d142c5855241c2161c0110752232a15fc58f0b0a076c0eb82571f2243a20ddcf5d0b1616140ec81d70112144c0dd429f822a05cc14f88b5117a0a44157c1d3115d0a7e08a858b0b0a07640eb8089045a17c408a848921f507260e480108307073c4374115822a05cc0c1426b9b06216208ac17301a2217c08a8873073a0a4442940d1853e04541cc80d102e60abc48f829f022a0afc47d826b10820e741d088e712561b6c4918ec905850afe7d4829e84d71eb415f86a3055e09ac0b989030552) (ReplayFast.packedGroup 6 0x9c47ae886084270eec29d821319f909c619480451232085475a88fd073e249415f89290a7609c215fc045042a06bc15f427186c60c0a10ac04504e23f0c785839d11d20a4c10a430d85aa256a17fc7410e722562138c27105fe1fc470c887485ff011410ac215124909c61948045054209c47e1891510c224647ae84690a8a089c49442d58a8a1cfc2b64271808a087642590af1121081e299856d008a081c39f88910a7a2462103c271114e14f449f404584360112056c3bd07720bfa022c0ad040e0f340228941127a0e1c1d38215127102b610e8207079a011405685450436250444b8387074e24e42808f5d079d0a7e455830d113502b633183a3040e1d140568207079a01144a083871b0e0e9c49c421d840e0f3402283a3053e198c16a8941070e0e9c49c8e3104390b5614f82a10002198c10383a3065202b420f8745095a3a8214fc547040e011414f89591d16250214fc3cd053e1c1c02282a1070e143c1d38f2505aa124449c8f571de216c477442d5840e0e8c3a28d8712890a7e0d7836705aa255c14f8ea085ab081c1e6849105aa1cec4ad838707510b5624882d486cf011449e893f0e76365a103c3d1043601141b383d10436011414d829710d2081c469436786ce24f21e8c21b008a225c6ec83cf839621a21e6c2a1008a086c49743cb8e76036a0e9c41f0a863ebc07f8fb103a6197424384e90783000429843b3874204521d7c7350c9e1e4c24585270ad23cb42ed8eec8753206c4a383a789fa0c121d2cf0d02fe128475d40458a1e01140e48f2b074a072c4518e8511e60a2c74788de8393143c0e4400786f23a4405b81b90192001a1c7c545071d0e962468874873f151c391438f8e7615b209cc1ed02710d9e39a8d96863b05ac060412d9f4e21b2022c045025a3a14148888480f301e4415412d9c6204b2169ce7103163a8405b8273829e066a096c12d1d0a0a4447b412d808a0a841dd860b0a760d746f7831d106e1f7c215843308d2028444988650a8e0b4a022c1cb008a0e3c4158dd9044e21e403cc73100f23aa2022c1cb0542011449b887d08d2123475e80c12162089c489894912b615147ae81990daa0c643618dc2808b072c29e81ad05420ef41dd86fd008a21942348e41044e216c43c812d10da15641fe833e825b3c340bf8fea808b3a1429e81ad084e0a841de83bb1d7a030409680450c161e241b3855902fe24c2022c16b070e23dc31d817f008a251a096c0c102d603c42468387077215142b584f704e611a409681978bca0fda096c53d07761f5c3ee842d0142065c0964273854214241398930871f0a842348dd910c9089e1dd822686cf0eec234823e808b0ef41dc8559008a1c8436288411222242441884e286a713dc18643518a8a1d12139c5590c7a09cc161431f8a8e0de4748804f03710c761ae853b06050c361c38305877a0ee4182430ba0ce18f2182c6bf0c7a15648334303877611bc30582131bdd0bfe0f687eb09b10bee67e861105df20dc3ef843285db3e9c42542eba162247216ec91905ba2492174c09111550b761dd846f044d0b562a3856e85870ef41dc86bf09b90afe7188890855f0ef41dc86c509b90a7e0ae88a2850b022c096427587aa226a138c53f0a76225a115c60b1eed089e305823e843305140d241f98e7215b20fbc8ab12823bd443e41f3829a1acc36741ed87760ef43bc41e380d220820edc1850389076629b84770f81075e1c78f3d061a08241a786b921120a020eac17d1f8a068c07480ed00bd04fe09f853083a711fc31b41298c02118a023c129006601740128f18800b0014023404f800a013a02cc00500b101d60028074800f00140034061800a018204ac0050129024600280908377001439440b5800a02d20dac00505d9067e002907882df00140b74157800a055a0cec0052005061600281848337001482c400d800a00320c7c00520a1061e0028646827700147e3411f800a411a08ac005204d044e002902a81ab001406a410b800a3cfa07cc00501f1037e00286c881bb001474640d1800a1862061c0050c9102ce002818680bf00147444035800a02ca012c0050ea5008e0028516804300142c9401d800a009200cc1b500230d040e240058186007408a80d1003237642ad801103b6075c13a81d302160014080858503b216443a38023051223d410c80890d6e239411686a90041008e2ad8747000a249c75e83670a6e24ac2c5859103ae1b4c48187c10d8221046d6883100bd0066061801d01a2045400881d9000a090c089801910be0a2c6ae88e6803300440028243006a00640ed8023031e434c43b887b044e0e742ab80df0c721c84420883103360372068c0c3003a004408f891f01a2063c43740d183b6075c13a81d301a1047e061801d0022076c0eb811f04ea074c085849b01e23c8208fc0c3003a004408f848b0276044a08fc0c3003a151c08a80111e4a15bc00282430226047c1a081b9033e07640eb822b04521a240ce8f24823f07640eb8141038a0754782819704510456718801c81a307cc48f40358226078c86a402183b2075c6de8dab1a720014016861303da389c33b8e228023004409d832f00220db487481d903ae413a00ec0c30042007406880350022232c447885f06ca06b408f8327065a240c47d8115123e074c4738235053e06ec1fd892b0aae))) (q (q (ReplayFast.packedGroup 6 0x47c15188ee823f011405c8921000a072c43882910512253446d84950ee9032e3608e468173011400280cb0a7e254429e893b017241844a140b9808a02e402280cb0142254c28a833f108639e408f40cb808a02844a986fd000a06b406581ed0fd63f0c4a1811f808a02844a98393038a39040b582af1219032e02280a112a615647e18942818b072c438407b878a0f1c02c82d7023e01ec7e640a1808a028449080050396089a050c045072a02847d388708173390448640a1808a407c742894d052623ba02ec0050a7e1bec0d683bd07720eec6f9400580ba011444f8e25124203144a8800512760c347788e8f01420872002c04500ba001405c894309fa0efc49940c5808a0174718889e817301740229069113d01fe042817700fe007202ec05d000a13fc27d8893113609d4250850a816702e4065801c815b0f6c277405d80ba001427b80ad1c623d5c2508fa91e863d62056ce3109f6251a02ec0ad03a2001402e8e2f1de205241a382611dea02cc27c80c4815b0014056805d0a9a3894717814f12320d1c0db8074829f07dc0e8892c80bb158402e8e8f1c4a053c0e888cc815b001483480ac829f3a3c7178ef1061621420a4c36710d102b627d80ac818b0efc43240ad815a24e4059c0b3018a21b40e881968167154473a8dc5123a074443681b7029e0c0a056c5610a6e0eec02e88d7015a20dc3ef80b2815b158402e88d70a6e0eec05680b3885a02842a68784815b14dc2ab86fb077a0eec3ed87df1c6e1f0c19a83390e161b7c38f409b813206940a480330039012e250854d0386071c02580b3069a026a02ec6110425001600280ad053e0574834805c803305540bf8f0b1e1a00641a4834101da06e485981ba82ab15340aa8167023a070c0de804a80bb017449c85371d1e3bc405082fb11ad0176383805d1dea21b20aec18b015a0014138815d1d423f0c49442719c62251a0c5c29f015a00140e88271128e062c436427182fe3c2c7868349068209c47508019037221e405e852502860472138c15904e10a7e0568005008a41a44a14271829e042a10ec2ef0c22236a0dec0b10165065e712891c82db1c4c396864f0e9902b60b680ad043905b6022889f02da0744425416d800a42c444d40ad815a09c444840ad800a3f0c44d4005808a0ef41dc81bd113e1554002819711220e4c0b688ab1f4a39040b5888d09b202b43f587f306720ccc19e88310f721b0c17a829f06263834453429f8e161aa4731888882db06f40b683a8815b06f40cb8891000a011444f8555015a1bec45387331c1a339c0cc8c80832f065c0de83a1074e0bb2138c045073d065e0de84cb053d00160de8005032e05f4446827102da22aa0cbc1bd032e2244022889f077a0ee41d790b51cf2210c8788fa511550ebe0de86c3075339044464197837a00141d1821c800b06f4022889f0a6e229c1d388910a6a225c2af88a308ea0ef41dc8005216a1fbc3ec8197077e224a002c045113e14dc45385330d7e001445543a7808a06f41cfc1d1113d06f603483671c620e7c186815d1c4a06f42aa83a910c221a41d3846b10ea390442d816d10fa3e7c1d090c9205e130442b43a78776158c38a8803074e21421d4c555061a0eec0e8891908da158c38a8803119a0e9e3ee83791cee10b20dece2502ba0e7c186804510e224ec02289210a9a06f417786111d1e236a177c3bb05de421a0dec0450142029c0de837911b505b62ac83bd077205b21cfc879127e05740228951073e3ff40e88928873f01144a885350aaa11b41de83b90776028421687db0fd213640b581d1213a24a21b3ce2f1de20c2e1a18341017a02c4185430d808a14dc29d893a8617403c08e8305801a07020c5cea11ce202c40c5827285f70eec17d43038096047607680e9003901a671781b70682045202ece25008a0ee471781b71de20d0c1a080b9201e003400e8fa5038201a402e87471a3e10fc08e8de285ff0e4c08a42e9801a3e9216ec0ed1e0d0b5e16b87a0812b0df404a42d7894a042a150c54b000902561c9809484e3376442542279bb221c210ac16b1f49081e7d28e711d42013c41541d386060ce4182416d87161b141854045808a081c113889103a624b410a891d054224547478eb50a1e38c446688fd05ae3cac494873508ca249427e819702da20c43eb422783a60114103892d0a820854150850f0ec63d741d7832912520b74430420783a6081c16188ab0a8215ec287830d0a1e119488382ff044e09c2161c5410e7215bc1618ec282730ef41dc81388587114479c420783a606bc103873905d1081e2a3856d0a8e12f473041d383a60d9c1038215213a02440b5889b058639e44218e85207222121b3c04506ce0e2c720890486cf011410a891d05420e9c48a4207842a1564048889a83a706b402282a1077a0ee41d483cd0ab21afc1038915073e246427e853f09ae24a473c8843108e24943dd81d311d1081e1e681af035a42740b583670a1e14cc2b5847f040d0f361d48215043624e21d4c215035a14f41cf83a90a82143c2b582d50ada11944a38741044e25121d4c39f06ce05ac84e439f842a01141508915123a13f418143678dfa0ef41dd85590fda0b0a181c6fd077a0ee41dd85590d7e1fe20cbc3b9032d08562808214857f150c248856a84e30ca44a04215842a024410a8547008a) (ReplayFast.packedGroup 6 0x7661478a4683a711d42368a88837b08e413641b9807236020dbc32d0c99061e23589dc82ef2d2c18b8b468213193c3c981090d8e03440b785ed0d15059e0f38e328127024c156831082ab0e1c1c6910482730d2c3a88f1681bb07644b2404b8f821b0418b8414800b0014025837901fa0372025cfb9009500167428fc3000900be3608f230f81001609c800503a2073451e81d1039a0a4c539850503a20fec0e68a771e2a296c3e088410f5a3c2c1a583411e1a05fc0aa81a503520514189832d149607641548a750c46097412c803b03be3c6401782d0800b3c2c1a5834102fe0fec09c8f15000a25844b38965052225c428289750f8221143f088430eb221043d685570d82259c18c818d02ce0cb44b181d906b20aa44b9862304b2077c11082190595059e2ad81a9011e433427f85631b961bd41728747005f1a8c83140058272090c28283fb039e279c78a89cb0f82210c3da88410f5a1e0c2ab86c110ba26a40d6818d1e160e040bf8155034a06a40a28313065a26ec1b082a91ba60b2c0d982cf05e608dc2d0802f03fa1a9c0024155810a052e785834902fe403c0c741399f86432a08fce85000e031439e873f004a02dc08f8c1105262db208fc73d039a2a441498a4281f31d7c2ce82e0818b055405b8007108e3a140db40978326070a02ec41f1d8e061a012ce31000d0086314861b0041001e05b805d000e031459c8299182e2b9c197809705162dc41c88ae7065e140c01240c5800e017417e8ae6812f3224609400780ba02dc5f18295051e2ce45b8800702a9017605b81b9029604e40628391012e3224771805d065e0c940ff81db022e046c0f090a7002a343a04bc0b70372052c09c80c50722084c1978e5d076a140c1a18345023e05dc104809706120a042ea85fd01f211442c180851a1a3fcc852411f818a0e44109832f076a1ce4731811b02ce021479c811f2139059e36a816705322ef410e81bd1729059e36a8b0d02ce2c140dec3171a25031606281ed065e322209cce850271065e5f286c1174504e609c81bc829706e405b819706da10743f3814b1cba076c08b811b07220db43aa841d0fce1b5479c909d214e03d4687803f0019052e0dc8197016e052c17e81d2843b30643608bbc832f3a140cb41f78e6a122c3278f550d22139c79685ef03c5065e05b821f036e06e437d8e411d1e07dc29f8369022e072c5ae8ba30712089410e86c1032e2e141b9832d03ce089c322843b1eed089e0d6882f107238dc3ad871d0366099c0a2833a844b02dc0dc8141036d087e569828f157508765f2828f16e507de537828f148506e605b815503723a140fb416782ce2cea109caad05322b920fbc1f7166a0a2c5b641f79c4a0734517828b148507b60f68b6f05322be20f6c29305162cda0dcc15503720db43ab8ae2837306e40aa80b705fa073450d41db95961b0457441d395760a4c57241b99c4a055605b8155037207440e58a8e837b2be41478b1883732f7c0e68a6e82ab3a1405b813902aa0a3c7478af882ab02dc09c8154836f06dc5ae829b16dd06de147829317c1066e81a8842800f072c0038a92804b0734549401b8a8e3ee41bc80250372006c13941978d520d8c1c68e4117461b0418b82a9054a208c41786f50f9213dc29d82bf17ad01fe2f6807f0c3905261c2814880f71c043d084a504d20e8403d40758aa21c0403a418b96a207645b941678d822c320b2d0dd152905760ae80a7014a28ba0aecb2d01462a120aace8f163103261c9811502b203247fe413f892e18ca003c547000d02ce20f85430002055409f81b9107e02cc07e8f40800b00142be40cb86f2032a0adc4a90f41055620f84ad0651053e1128692820b08e41ce8701020a194432d83551cde1a7c18086d682930e0c5a8400b9fba002a09cc2952171031655d828b155902e61d086ff06e219bc3998f6b04f63f9c7d140b7816e143c79580b9091627f205cc0c50172277a096c39d04a2071408fc17501f1043e287872281730a4405c40cb8a8e02040dc803b07321b640ed40c5816e031439c83b5065e2612062c0b7012202dc04f896d140227fc062905b1381031672c882f0f624274720816b13a20e2c06540b793f602dc4ef8e85135e073c4b68e8f018902de05b811f1336261419783b50e6e27f414680b8816f02e44fd8a01021e277c09689ff016e0316144899a816f073c4b680b7018a270205bc1651c9237f40ad8525016e00340e283490286066a096c1cf1c6225b2087c9fb1402043c4fe828d1336047e1b687571309043e1c98e63138239fc4ff80c583b239044e8406186f6018205cce85135d02862e7821e80bb1d0408740458e5e10f2002c005008a073c0e6805d0172218449680a105d502e602e8005008a07341c980b91f4e21f205cc005008a07340508f0b0259028600280450a7213ec0e9405d9bb23e940b58005008a07340e78539035a21847208fc310b621b436184fb0aaa017409c88790e6638340cc8ce6808b0114050895301722484002811f0ab2250c85880c4823f0524022811f064e22ea08fc045121a047c45d4149808a22ec022811f121a05244388089008a02e449080a112a605f41cc8f0b03520d4c4a14149808a02e449081cb0009047e02280b9124202844a986fd000a06b41de83bb0d82205442087790a7a24ec0e588710112)) (q (ReplayFast.packedGroup 6 0x3d6a09dc55b07f6064440281bb074204ea0ddc3a1022a427c50b413b822a427c09d419187420a1c1ba8e41061905ee0c880ea827707344bf40eb81ce04ec85781a30ab605ec5d490b101821b545f284fb0d8606dc3a58bef1c260664075828d164106de078848f1e422b620bdc1a30162156c2ab838d036e1d2c7d390b1018202f41a48341069a1b540cb817502f61c7c42287e102c6036c5ee81bb08ca15840988e13006a066416f9045084a12da0ddce010ac6122427d8bce836f068c0788fa72162123c0608f2106920d04098817502f609740cb86d50ab6058c0f981250e8e066470085611c25065e35f81968277039c82d813a831f1b0c4ec413b850a14e42ad813b0e960e7c4f389e30c7607c400280c50d7e13ec13984711c82276c36a85111c2504ee1428539035e0e7c4f385570276001406284fb2072210442288310fc2158c4bf832d036e276c172907d0c4a279440c83e082770e7c4f3838d0dfa0a140d6855b132a0d9411a818f018a1afc27d9039108220c43b582a71c821b544bc832d20323ecc84b8747053e000470989dd0f4212ac09d8f5b0375063e0bc817f1e16063c1a48341023225e21cfc1cd050b416c7d4896714ee155c1cf8a6d0a6a11b48738005050a29ba1cfcfa912ce0a4c539901902760f1c0dd4399852629ca142c4fb07ae40e20ddc10b1e05057e8578b20823b1d3c1df800081cf039c08e839f039e0d9c51c411d873e376408e80e7073e073c14290b103760d9c29a8a5914aa057c5284285817a0e7a0afc4fb0d7e057a08ec0e7023a0e7a133c4fb0d7e09ca08ec1cf023906ee1b38a4e823b03c4060848f02ea05ec0988f210376284a073c39f01ce02f40e780b104ce376405881a31476292408e8a4309f608dc23280f11e42284208ec505023908461bb83ae827709a41e2813a81cf0e7c6ec82108127024c0734211834602c405e81cf04220a240958a368423073c05890b1051204ac5168a2f144e14d427d823708ca03c47908a0e83470e641568fc5064205f410882dd0345057e31d846b04e5050e36d8049067e2a4202ec54f00ba418a075c3731f4e03ac1a490fe817b42c407880c102ea05ec14240b19c9237f405e80b10285047608e815f023a05fc04181a4850b120c31b80b51fd20a146c8439f873e0e9c0e889a4875f1acc06d90630e950e9e0e8839f039e3ea44b0439f873e07440e7896305123a3c4c8439f83a20e9c143839f21d6073c1488970873f0a1c1cf43a989f60312186c16d0e9a163418643a79f520e8c0e8855b039e39044b28319073e001400386c3052225c48658191065a1d1c80e439f839e0a244af439b9efa098a0c4c53f0df60d7c054818919fa20bc41c87bf0eb636621c8c2a90712426441e41898c2202a40c48cfc8703348c69083e91a290d3e02183c886072b541818aea860f0d2c1a78327060d0de61ac86c1059a1eac40a42b382560aca19ac1ad06c20aa40c2884082df188c2a5833504da1ac40b743358a961ab4136416f82de04ec210403d8a9600f20cec54b0309047678681790239050e0068525038a070c1a480ed023a06740a14309865a376a0fac08903e90ace18485a906120cd41998ad482a70acc0a9877a86a70a2455e434582d602ba19ecac705522b32184d0af061102e605c882a830b1eb43b5823303090cee2a586a304d90ce635f841520710cd67428309066a0ccc55e433586120a245578333811243f2191c05f0349068e074808902a2068a188c089064e0752186c82b07423e8c06b809d001504ae07580f1017e020c0954309861a2b5418683091e4e2f9c1468b1a861b0c345758e85060503ae7d380c1069605d40bd800d006a03aa186ce85061a0c260448308861b0c345ba828916790c2606080f102ea05ec01a812a81df0cb4715406b847202bc37c839d01de05d40bd806b006a0c22186c29705222bea0c2c37b03090c2e6ec8c1e86130224095415182a2057c00e428589120a12181c29115790c0618b851e834308d40d042fb8bf2386a17cc5d90c79019606080f100ca139c6c88d9485df412467e42ed88ae3f32175c7450ab90af6360831704ee0aa426f41f783c6117a084c4f70871028608487350936193c3c9868f0d22187c05041098e6a04240fb421d8696087213bc3611ba504c60788130807b0dec34a814d007908f61b182bc844b1b0c11e41f1844a3b9a0c2c25920de1a5206fc65104ed024e0f3870106e63f2c11d839b055a40440f881ef01be06147e6809305f1002e2ea800a85af20044018e3710620cfc4c98cfd13ad0b467428a3c80d703bc03580ae859f42bc5f242cba07228f2157c60b1c1d0a963d882f683af0c8c0eb429fa1ee2792079c0f3091e192a13ac5350fc21f1c21842738aae0f5c38d4271871a1bf4856422785160a4c5a2402f871600ba023c0471ef107ce1bb81f2844b089c080822484d31c0c134426d86f6188c34a42678a7214d452042618152265212ec035026108de2ab867a845f27d44fc863b1359089e1138b6105322bda113c29305162c72112c29b1e020a5457e421f8716087a110cdc71c09087e1c689a6843b3a747e082588433088c12c4213865e08ba107c41b0b4e3b4a106c5830bf503e60f380f883fb15fc76a417182e2096a0f6c4051c421c9c106820f0fa107864e68467139d076e14d828f157d) (ReplayFast.packedGroup 6 0x7340e881b11c8213ec09d8a5b0312012c0b58010833707340dd40dd816a155406b813b031a03744c8895f134606442af89a103461f244c9882f02fa38dc4bb903903ae263a0c8c0d7039e265206ec0d7031a02d409d819b0abe075406e81ad032203ec0d187c9105e38dc81c8e411d0a269a0c8c9c71c823a140c840dd92c6390406e41e5831a15544b184cd12e506464eb8191136907562af89c9141a068c72089d8833704ec06b80b502f607544b389bb035a405c72089a90322066a0eac0d7039e06861448e8512c1062e27d80b0828706342aa83870dca18f205ac0b501ae3894075ce8503e102d605a81cd1d0a016472080b50316035c00a84cb03421bf40758a891466291c0248e9906be0e240a182350d8a0aa4420876b0daa3162075c1a1031602d40e98e851c82075429a81e5144613ec07541e58c1e029c1468a3b067e211427d827483ab0a6451641a19d0a28dc54f828d149102d60c580d71d0a390402c81d5035a0d840f281a1016a267c4d9819113a902d674280d71c8206342358225051a02d44c94225816a269a0d0c999045e26b40d089ce83cb282c4d1828d136d07564b8895f051a25820cdc1cf21bd054e4db81531345062e06b8e8502da07c20c4c1bb005e05ea06bcdd901ad057e2aa84cd14cd054e1c482a90aaa0c5c27d86c307220bd4290826e81af42c41b380bd01ae057c0a98e8500b23af45db8bc1161a29840c581ad071a06220a9c15f01ae3a140a981d503ca089475e8059215e066c5854225817a035c0af8e8500b207540f28ebd169e07ce8328e6683cb3af48578ba883ab073c0a9419b835a05540c48b4a82a7035c742805902be066c0a981d503ca21020eac367215e0b2a0cdce8506ce0ab45248289146d057e06b80bd21620d9c0af8e8500b207540f98557039e066a0f9c1ad167630240f98b7283ab28bc52190af051229ba0dbcb1721322d6a0c4c2350311035e85881b701ae07547428ebd177e2e8c5868b510b520a345de40d7836e02f406b81d5044a3a1475e80590a72097427d90af06c206b437e815516162d2c31e80a9046a21043b5878303660b0415d833884bb42bc5d0422583aa06dc1b38e851d7a28ec5338a2714b60a342d4804883ab06dc0e7815386ce3a140a98ebd0449054e75e8a3a81af06dc742825d01ae2f2c5898b570b520a345e440d79f8a0b740be832501d2054c06b81d484bb06dc12e8ebd175109760e781b706ce3af453441b7a1620d9c0af81b70aae09740e78e8500b2066e85781ad1632066c5ae425d854628bc5498a4304ba0a3453785a9152106de0af90b1036e0b3a12ec25d148506de0af81cf04e5057e0af8e8500b20aa4060816b062e41c2017c317055200ba0afc29f02be0a7c74290af16ca06dc13442ad86ce42bc53b429f853e1b1419f88430f6a3a1402c831d0fed0a7e0e78367146e3a141448a48850b130c3db427386ce42c454a4269851a2fba12ec1cf051228ba112c289144d084606280b9000d07fe1b8805683eb29dc19f8a5a8163390405841f3846a0e240c440e18ac6038417a41a389f6068a0dfc6bf0d8629a206ec0dd12e5012e83186a3009506ee4b181d1149506c653a81d112e5068e18b8224833708d413b419184e240fa058c5550162430c0e781d112c905ee0bd8975039e279a0bdc1cd03a229da0a8c19b067d04ee15c80fb9d0a0162045c0f501f6022a098c29712fd03ce32980f2824b0f9c6f240f1852a2ac2075c55508ea0f5c81940e78132007206bc083003903260fa8e42811705440d5405981ce016406b808b019102c61eb833e811742bc09581a316962bdc6ec8b650f822104418808b16c633f4075408b83462d2c0588a3d0a7237645b290b116ba13ec11b84650daa04ec3e088410f061b0457b83650ab60ddc1088b5b0152119c0d98b5901e23e9c0608131028a022c7908349037e04940cc8e128277068c5a58dd916ca1f04420883115ee02c451e855b16c21d2c3fa80db16c503ae05e8b5a81af016407380d7134a03ac0e68a3881d7039c02c80d71c4a2d1a06bd05b135207347d48a3c819342bc5a340b589f608da04ecfa5105603a4006808302ea0e843a88495016a04d202cc0591bb2027202cc09d215e027402c80e71716155c1b38a4b0a7242c45c284fb207221143f0856308ca03c47908ac4813b0164073809d019226ec17e897a8193027402c80e701ae0bf4064813a81af3a3c06b409d80b203ac0bd809d138905ee075805901ce26ec80f80eb00b2039c4dd8fc3016e26444e4838d1c4a258c35f817b138e157c39e8371137e00541d880a903fe35920bdc9911f8602dc17c89bf02db0f1c17f40f99fae3f32075c0eb00b2073407c413b839a284a075ce2501d503e61458a2481d70164073828b160501d61b787fb00e9035e0e68a4a813b024c146899081270a4c1458b0880b303ac1d08fa700b1019e41583a1013a09ec7168fcc80b303ac1d08e6300ce0dcc07380eb07f6156c062817b02c6024c07c84fb00b203944bf405993c6058c1d089e502da1d342c68fd701ae016415882690d5e0b7c4ee862d1e0a0aba07cc3731c5e07341cc40e581b6058c1b9832d01f1024e1b983210125019e07583a11cc6019a06ac1b11af1019e07583a101ce156c0bd901902760ab47e283210e4a408c033810b1f421d3407280d50d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x73406b8011000a02dc017805d06da1f9c02c8095043e41b204ac05900ba00441b687e7001a073406b8005016e00bc02281a313b1017600681cd01ae004400280b7005e01640d7804502f607cc4d4402f81f63a14006805d039a025400882fd072639040e2816b01ae00bc4be409580220bf406b81cd008a263202ec00d039a035c4f2801101ae00340e689a900ba06bc022817b000a02dc2aa8539207213ec42287e10ac611940b790ca80bb011400681af01ae05ec0e689e30c7600340e680d713c601140d7817b0022001405b85390ab61d2c1338337030d00367428011001a035c3838005000e016402e812101590176006804900b20ae406b853700ba210441880b880bb035c02289750e0e00440028007067e146202bca73052628f2006c04901c2025400890750022052c02e809500920404006805714d9003602e810100220014062800d0092155c022853508da158c4008e371c8207d20a5c05d020200141d44095812a0124070ca7500220bf450f409580ba003407080951d0a004483e8101002200142ab81d30296291c5488a89207213ec29a83d682970044080800500b20e4c72081c502d600bc51d8a610296297a04ac09501c1052e31d853504cd03860248a73002203840a582d081c314d40708a6c82970174006863b0202004400280c508ea099a02ec04900ba42bc00882fd12b9017602480d712cd003602e800d008a04040bd801105fa288202ec0d7008a25d471289e680af41f402b8f4100b90386022855b0ddd003607083931e72071407b800d1f720042070c04517e20b4c0084045808a03ea06ac9d709c6273a024ce8f002101166ec816d01aa01240088e4107f63e94062816b0aaa13ec07081d1039e0c6c0c6896505520e0c361814b05ea1ec42a58823008a1bdc33a897081c301240b683fb018a13ec2aa8fa502d603540088e4121860aa436183170a96011483e90c31d0a062429c81cd13ba278c4d4846b01c106264b38a6d147a11b429a80e1871203820b6c20701ab012406b8011000a03540628e8f0092035c720816d03a2073c0d1896482db068c86140d5802205b402480d7039e03520b6c04901ae27940e680d59d1e06c2056c53701a9012674282a100223a3c80f801100b2035c7208fc3000e155417e8049015a073423a85eb143d02b606b80ac809305b40e68a9d034601220b6ca09034627520b2ce59055620ba0afd0bd162d057637f854b216d05560df816482a70a4c14c8aa2829f1afc3618ba882670e3483640c7892a031c31282630736053c09a40ed82aa2d941c48ba8817f04cc09a80e901da02fc006832282a30cec19c40df8112037c4158fa50742390407680e902ea00347e8803503d23aac10b822c82971b0c27d82850fed050e3628150827707bc74a411d8e32065a089c059169103fe28283a481af04ac00840d58aaa133205cc7c912c502d605a824f1a8502d612a8d9e80f738c44f240578902417a008c0d7002201ec02b901f05fe0f0c26880d700f6004402b901f1d0a389417f81611f8608442ad801501fe035405c80b500b239040898fd71d963432089ca8b09f637dc0e686c302bd03fe02b801101ae407c17f81611f86084403d8e25002a02e42ad90910a2212742688d0d0169015e00883a100ae3bc401f811480af00441d08113205e41dc09d837f105603fc1d08f0b07421c047d28e4102ea015a089c0d701d503561e1849c816b160400a813b03ca040c06a8d52815b25f40d1898a80f701ec00840578b1a0adc7c5401181ae004405a80ad1c4a3f0c00a80b7000e047c0ae837100ae1b540e681651ac902b600880d7018a1414250817f015a04ec78680f700be3c540d281a70296021419840b58022035c08e8007018a047c2fa40b185520c5483840118022012e7788e2f0686403c1a0803f0225004606b8011009602c405a814308da0734516414381ae04ec4c8895f02a6064205ac9a308da2cca058c0b1039a02d402580d70022050c07d81539c820e4c17f81c502d60f0c01781e0828702d4058804b01ae004400a81430152119c2658561219a144435f8e410daa356a0a1c0d721c502d605881cd01ae02c40d6813b139205ec1c98e411d0a07144ec816b02a502c6025846501ae004400a813b016202d40a1861505fe021c6864143872625ac4b1846712d2390417f8511038a25940b0808702d60aa40d5831320e102d6008804b016a11b40e88a6c816b035c0d08966816325d42368a8c809702d406b813b0096050c29c80b1031205b40e6855501ae13ec26682371342264c39e81fe831307344d140b18162050a0b6c1cd1321050e0258011016a155406b813b145a257c512853502860e4c73f84cd1469050e0e88a288097035c00880b50aaa012c29c81cd02860e4c0b680fb1cfe062427d85631c820b5a0c4c555099a27da0b6c555027627242668e7f1419050e02580b181ae05ec29c80d70315012e00880b5027602c41c9804b028639fc545816d067e39040af416d9516155437241438aaa0164527860309f61c5452b404b81620e4c05a813b1cfe012a058c0d70022050c0bd81d114da13ec29a80b0828725d40a1896681bb39044e5401182da0042025ca591542068c7208a688023037400881cd08e607441df8a6a802303742aa80d70276066c2f580d7016a037409d819b02f6) (ReplayFast.packedGroup 6 0x145b5418b800a29120c4c00516d9061e0028b74830700145af417b800a302a0b7c005152d05b60028bc282cf00145ff4165800a2faa0acc005183d05460028c20829700145034149800a2de209ac0051681048e0028bfc82330014600410f800a27aa082c005171d03ee0028b6681bf001459240c78a8238ec0638005172e143c2a0856b01fe00145cb8e4117021504287856b023e002452a80df17121ce484e8f39173a1afc0b58559067e210c73c827f089600045c8853109fa3fea06fc1cb1389031e0028577172d028622583c0813302640918e6480cb00145f480fb00ca14045f14065800a031c5f484cb0142123403280de81f700143b68be881bf15bc6ec874481af00141298be8819b03fc40d40c7800a02345f440a1800a03ec5f4409b86823dca02cc00516be072c522401780b2005c08581150692403a00bce41000a031c74782fd013a03340808b7f002e02847d283a107f605ac0628f9f01a21cbc36180bf01363a1c3e482390ca20a0441781fb054903460028a6303962e92066c0052145031e31280cc81373a3c17e801701423e7c0f48085100a08b434180d0802f07a4042801700b20bf40638f0b02fe0d041a582570076141404d40c7800a1c640f4904d0daa031c31180d1807e096a063c7471a75016604e82fd1d1e3c347e2882b00b20d2c0e34059800a040406280a10ab22dfc36a805901be188c1bd825903be152c13686a3018e072c531837914a5031e00286fd174a29c45c3838b066a0cfa04ec00505fa3a3c080809d018e02841fc80d1012e3f1436a904d01ae059c31180df8e8e04346ba40d7869608ec1824097812e03461b9832d2106060c08c85e90562034204bc09706960452063c2fd1d1e02741b9832d020220ac7d28e4102ea031c0828805020e04e404b40c7800a0bf430280e50e9902fe00290a0815f001483f40a1800a2a6c0e58bea813b00141b98f0b069204641a58e8f02023c341fd83f9012f059c8098e548107151c7bf406b806a3a140028b5f0256001475e8ba505662fa437d8b8714e20d840d68b1b008b08d40b24035800a00d4022857705662e4c5478c131cb220bc3d8828916da1be427980af17760164816405ba20e3afc12940459bb215dc01a805b0546001415980451c8200147ef828916ee41b45bc405b85460a240894045800a0a245224035800a00d404b8577052237645a0806b16f100d6063809701ae00d40028045182e306c60980a116710116002804518222cd460a80df15c5011637d831b06b201140d68e59105e1ec407d8c191c820a8c7d28bbd02922dbc0b582a905e20aaa022ca95152202845174035800a025c06b80350aee307459f8c2101be2bb201ac005018e025c087853f0aee0c2c24780050d52016c1d08fa510560274720875102d605d4074801d010600d458786c30089016e0028b4115de022418880bf00b213dc02d410f800a15dc54b8a311536001406f8a1c818f001404b85771bb22e6a04bc0d7018e043c00280970e32198c3a291070295025e002831b06b2198c1c386bf0c7a0a44420884310621d6409a8097167e01ac5bb40978e32025a09ac6a90e1219c4379410f800a043c06b80c70e32198c17540c78e32035c2bb8747026a0014063814b82562cd2063c005070e156431e8841108620c43da80c720da2cfc0358b7701c22bb41888bc4818f0014518800515322a5c3e480c71d0d04d6002810f82562c1a07dc49b04a500d601a813481c306b415e40d7800a1a6c15940b9815a08846e38dcd0dce3872056c6a30ffe371c70386ed1b9d02560049069004902460028ff880f7019c03ac0051fed01a60028ad480cf00144f0899d051226c2024c005200901160028363161e2cbc3fb853b0c7e1eca004ce851c4a00240228e310a8e080a022c1411d1e07c2017d0490e150026004802f1f52044a017cfa9000a00244e18e8f05162c1a008cb4b067e2d92004c011001200bc2a380910e0e080a017c3a1022a056401f883e801300140048e2516be26c47478ff4803700141458b0e8013002414780050159002600880091c4a00145f58e8f071a2c6c17c8044801300140048011057239047d2901f174a05ac5bf838905521b0c17a87b310621bec3e4851b0a763a3c03481b68013004404a800500221c1c15c801b00121d0c34c89e080370014008870705721c047208fa5074205d4024802f00ea0dbc00d8e8f00ce197c2c08355056e1b0c001401b800a0a2c7478b0e802301ec048801b002238c45b182951d1e2bfa03dc005003638c45bb401b8036151c087801b012201ec71880978e8a441a03dc01100360a3c7d2882b063e081c048828b163d01160348bd880370044147801a805f00143cf401b800a38c47128be88023011405c854700f6006c017837d1d420044320838f1fca025a00dc0b9003602440f8407b8172024403d40b9800a38c450240ad85123a3c4ce4095800a0e8c383874d0c0a26c41488a0280bb1afc0c74059800a2f1a024c0051c4a2782022ce31136900be1448e8f1341004639d845c801b1a64002ce850092035c00681d1039e00bc0088005016e011402c81f312c10116017804500b200340e880d70022001405b81cf009225cc4b084fb06360542022c00d03a2035c0e780490c4d00be06b8011001a07440e780451d1e25d2006ce85001a)) (q (ReplayFast.packedGroup 6 0x1540c380710422066c144832d03ae3a3c0354087a02a01c4108818702b201547208087018e0cb40f64087811639040b68301051214fc29d81d702de033c075407180aa0cbc0cd405580aa01c4080817c80e302046ec80bc80ab02f4720816d072a3834281826702de0da404380811cc6031c1548e590d520c5c02a8835028a1ebc3ac8d730336077c0448071021208c2043c1010542021c7e1811e810f02f41ca850302de38341338e63018e396441787b11c8205b404381230712061a091ce4102da1b0c15486a9062e01546dc82f5028a13dc7e44087817a39040b686c3072a140c0b78e0d04ce38d406382a90d520c5c02a8db9028a13dc27e81ab0246021c0da40bd80be089405e8009010202bc1c9807c817b022c0ac805f044a39040b6812b03ae0bbc05e80ea832704ac0eb417d81020254057412582fa064c09281991a2d01c6197807082a3151415240a981521d0439c8c228153054439b8266814f040404a40a38146096405481b08147029c05181b682cf059c1e441a78b8a1d920afc0fd02be028c536417997ea183c594416780861a820b2c5411d49055e0ab8183071a05920abc387070a0522082c1050d52059a07ec0a5014e06fa07bc28b03a10336742827280bf14140668f0d01ee03f402f8f0b06923c54786817902ae05fc7e181a7094e0cc4042810a82f303f407b817f0645055e0bc817f1e1a055c0d241799e1a05e485890151f86042c042820f8482065a064c12b215e3a1406441e1839e0754002875d1cb106660c983e51a51064e0be812507de0f8c68c412587e60fc4092417d870234841fa83eb1bbd05ee07d812282bb143474e4139841e3cb2074c82b01d20ba2075c17b01d6031c75a813901d6416c06340eb82ba03ac040809502f903ae858815d07460ae46038193006a06bc075419382ba0204004817d83962a220aecbdb1f862f6c0ae8e411771057660382a9062e05ec2878541213a15b40b5873920e2303a09ccbdb02f6143c2a08a89039615ac246808081d715dc1b3816e81170a94133408184d20204504808b1e5603ac05b817f02b903ae0408a0901d604e406380e5131104e613480811412022c16a89e30272282c1c3863d10861ed42ac817d12e239044ea86c10fee03840b58faf136505f60408e31141103ae13480811412022c16a80ea8273022c13480810ec62822045c50f04d1020e0968251010a022a040c081220e09a2040c08113c61c1c3a2882b1f4a020c4ea817d13ea14ec0c980c71f5225c40ba8199105e40c47bb86a30271066604089e30106275418c87070e8a3e940be89f51056064c06383fb016e1b0c29d87e903321a8c18784fd13da425c4c441998102020c4ea87070e8a3e940b5817d13ea20ac0c980c707f602dc36182691f5225c40ba81630a1e094c23285410992127c09c823f0a3a136c27e827f13d904e6304810320163f4c09c419393ea14ec0b5808113c609a43e4882f0a821ec43bf87f7016e1ae425082ed1de505f610d826881070204383874502fa3e92040c3930102398c063408184d239044ea8fc3016e38944b883690a7e1aa48838739005e282a031c54500c5013e1ba8081010620ac0278fa4819303240f0829104dd03261468297030501063318577054a42bc7d38dd90256030405e836721620d241a08749053e1604035819302c60324196804105f5064e0c981991d3a0b6a08ec11d029e2f9207dc57701f508262b883510ad503ee1048e8501f508268578291042d06fe1578209050228dc0df8e41144e0a1480a8a23056228d41598a33057e28b429d830085670a147e18a29202a0aca158c2851f8628a480a8a23037e0abc1c782b4850b28bc1048e41144e0aa415c8281146e0a14838816b213a0714514839d006a439c4af42af837e0abc2b38252855f441c0df42099d0a08241588a348413288c10482af145206fc39d82b5852228ca158c2af04120a040df870703921d12104c2af056228cc1048a2885670a4451142b19b1a06fa157d05b144902862a084a10142206a142c3171c82289a140c1bf058628a40df91070e6a28cc104c29114460a6c151895e83bb14fc19f802f10821a8c3c181dd05c103d680a86d481a3390412b40c3820637ec12c81f30c1e09a204ec2930516075a00dc0c31c820a04142831904ea034404e8009004a006c80a8256818701a472082851d0a097404e807480ff0e5c104817d212641cc18382b501ea35fc03f80c283ff0d0c82040c7818e07fa002c00506790ab60028302855700141a942a5800a0aca036c00500d90106002804085430014302429f800a197a142c00516fd09060028240850300148044275800a274a139c005136109be0028afa84db00145bb4269800a280a133c0051839098e0028a9884bb00144f04259800a27ca12bc00516a509560028bae847700145e24237800a2cd2117c00517ed08960028c1084430014609421f800a2fa210bc00517a108460028be6840f00145834203800a270a0ffc005172d07d60028b9883e700144ce41ef800a2cfa0f2c005165d07860028b1a83af001459e41d5800a2b1a0e9c005157907460028aae839f001456641cd800a2bb20dfc005146106ee0028a7c836f001454341b1800a25ba0d1c00515dd06860028a1c833700145754197800a261a0c8c00515b9063e0028a04831b) (ReplayFast.packedGroup 6 0x22e25085c0810f012c03ac0870096198c1498074810f3a145ac407f82f2182c3068b228097012c6ec80870096025403681cb220e1cd4048404b80be3904033804b00da072c04589f100fe1b0418c86d5011e02460408e851ce5023e043838f0c821cec4cb8ddb05123c141ce89aa8117021c720806700960e8c07d808b00fe05cc85880350a1e058c67c8ade8117017c03e408781160a9475e806700fe376408c407f80fe021c045c10f03960254036408780fe0e1c38c83a3010e01b472781cb13de14fc883850f04a61d1419480ff0d0e27a4062898120da00bc17c89bd0d46412c4cb4087812a01fe03f8087074642c4051408787461c643a386c106320b9c85886d50612064203fc7190746016a03ec07d0232175c03f82fd15c101fe60280fb13e20a64595407d80fa01b45ea8119039627c407d8c0502e6016a03ecbfb06ce002203acbd301f6276a036c1bb00da2a042a2807d013e29ac03f8075028204bc7254075837601b4540854500fe09f453d807d013e29ac03a8a8280ff06ec0368a8100fa027c53589690e7601fa03ec06d150206ec07d817314fd01b60368a6b00fa416c526407d80da29ac84e816b00fa29ec0438a831c82034c033408780da29ac16181ba80fb01b453581bb01423ce2036c05f14f601b40dd896900fa2a0c0a0807f853629fa03ec06d00eb39040338969051e28fc14d8295073a094453f8a2b1432071404b816b01622932036cdd903760e8c383805a80cf01b403a807d00ce016c12a407d9bb2019a03ac06704aa03ec0b98bb080db42bc033c2550436019c5cf806d05fa2b22036c067173e09544e68e2514ba027c5d9806d17622eac305846f014a3ce42c080151aa611447428ec31abe2d3431d8bb480db019c5cf85d704a9019e4e681cb012a297200cc01900ce407c0224067a15e09cc002801b853209ba00cc019215e019a00cc1490032062c72c882f1c6e055c31e805f0311006603381490d520d8c75e82570032006c017818880cf09cc0a486a906c602540c5853f00b23f0c0c4802f01a1006e29d8ef50319001682d8e2502563ca417e81a103aa3f0c08f80051c821ccc7d281cf039a05ac361831703c20e2474281d2800b3a1409582fd03a6068c82d81d51c8200141c68f291f86047c0e7833f10861ed43628393038a05ac18b82f4801b390400d83a100ea003408a80671d0a01ea033ce85100a041c0cb401b80ea06c4006825d003601b403e80670cc60a443a5827301ea376a03ec14b04ba022c0368815108220c400d87071cb21d1c1018ddb02c61b540bf903a80eb065c72081b1001a097403e814b00da022c40a8841065a20c41018e59010e01d203ece4104ea003412e81b107f63e9419680b702d6080c3bf87b310620cb4101825d1cb201d4148829704e6181c0f9400d811e06c482d8203001a024429f87c9105e38dc1da87370296022c16c8275032e01f403f82728123023c0068d63031d023e197819680fb40e4035400d836201f4047818f1c1a1ccc195800c811f3e940b58e4104ea3f0c05b808f20b6080a047c3690d860c5c72c86a9105e20d46dc87b10f5e1d6427e82f7059a1bcc08781fb03be065c2f1808f045901f603e8e4104e901f60d8806b029601141c9809104e6416c03e820306260aa483880a982d63eba048c14b032e022c1c586c10e3e210441881ad05fa0cbc0f983650fea09c4332818f2042080a043c291019901c635990c0807b01c4033804500ea021c83a8067020201140388075010e188c10782390079021e2d4808681130624145823680eb01c403380452136005c742807480e3019c0808071039a011411d8fc31c4a0e4c17e829d0442098c73181ef0e6e02a43618559035a07d413b833f0daa0e2c18b8235108609b43da80bc80e302fc004807080cf019c0e68067012202bc3a3818f0112033c1b38262819f087c0d783fb006902260448747065a036c067822881b71d1c0f580e8819f13cc40240af80ce02440c78045015e033c07980cf043e08ec1968319202a088436184f32039033e10f826d02560a240f740af80ce063c05790b1044102be0338091043e063c26580a386ce00d2048c067031e08ec82d81f51f860884048829d0399024618b82a901520c748384067808a019c152909b032d019e1528275008a09741c1801b00ce1cbc0a5806d012206c4045881510861ed405781f300f60e7480a81970daa02f4101832d029a0a94341870f0c42375c00a80a31a9502f60d682a904ee0bcc119824903f63be400140af854a097413a806d012206c41ad801b0706052c0458815108206b437e862321d6080c154819c81230a9404a4067854a0254022847b054a09740d881ad04ea01140f980db040602440a5806d00ce022c1ce82771e16031436a80b1048a091c0b58dad1aca3fcc0e04091854a3a0c03d408b8ab201aa043c09100d101c602f822080d7017c05b405580be0312022c04501020154112800900e202ba02acfc302fa0116043806b0506061c0c98e4102da0154063808b06ce05bc1b481ad0df6011202ac08700d60154196832b05060ab2043c2a31bb2021c0638f3b0b12056404582a51c8205b43a190370d6e1b046d3408780aa0cb419582ac80d73904043880500d5021e279806b83f601541898e4102da0564043822500d60d140a1406b810e))) (q (q (ReplayFast.packedGroup 6 0x12d44ca402f814200bc4c8800d1c82264c18c86c30282020402788350eb2015c84b8976809f0034050807113420504129802f1322013c0df8f7708fe040a050c071074608140064071814600bc4c883770dfe132c173838306321b0c03189a30daa20cc42187b501420e7409681c502d60bd41538355014a01c2050c3a3001a07c44bc873b061100be01789a1005626540068e411326143c1c787630102268c14880b10152263a017c095005e268c0158995037e390472c8993105e1ec410a877e805f00ac4ca838720da02540df402b801a00ac00481bf06c202844d0853f0a82143c0fc89a3005e028e72089928143027c006402b801a1a8c354802b134100e605685810005005e00680170a1a12f425d90d8802f003413c854103f200e426380a1069e025c00b40a1876e003201cc00d0a82028417081ab095e00e4206856a81433a74006815d076d027674f84868127113c79c40918356058417f408d8aca0f02044c0f3162d021e14b899880c71acc031407f9a56032c6f3407b8d7e18f420386f080eb1c3c0a3406980d201d406680d11a5501d668d80bf1bcd01a66978e03019e37aa005c00b0e25019e048806880af02bc06b86f6809304ac002800c804b42bc006401b886e12c200cc0b5019e019a00bc20d017100460048024800b00140e48005002e040474281f10032017c06280111f4a05d472088051056042c04281e9045a094c1d09043090a114407c85f080233a1400b80a700f63a1400b8019020207c4008832d1c82029c02b80490526006c0728bec80371c1c08b801a80933a14053801700ae0064008832d020207c40f38e4100ea045c02440759d0a005c00c810101ca07c2008c075000a390400b8e85014604040f880a700f6015c03f81ad06261d1408b81210a8a021c1498b4716962d94008836105521bf442087dd030a1824315842f16b501fe03a84cb000a390400b8e850146006408081f1014e1b543a2811b021a045c090854500f6053c02b81ad010e0a4c5a38b4b16ca00440bb836105521bf44208d131a9e35ac6e18185010a110403f408796c22e9c0638bef067e156442187b5014101ee14d81cb010d01d688380048037006408081f103ce01241498ba717da006c5f7404996962d8c5b2801b86d2077200cc10103b6038200bc0051c82029c74281011f86416c04f909d000e05ac00b8019053a1ce400d828b0526024c11381bf02662d0a00dc01b053206fc57f8b0115ea036c579401b818e2d540698b7c8033054c55f828b1561005e002909d02d6040404f8fc3000e0e4c82d8e41014e3a1417e836d083a0eb41898017156628445608ac301b62ad200bc293018e2b3c1628af0800b3a1400c8005002e012402282930305005e7428019000a040400b820e80333a14080807b20b60e4c00d8e7f00ea0a2c00c811280eb3a1400d810100f63f0c044905b1c4a09bc0df820703de03dc14e8737026604d200dc045013a006a039c07305320a6c553407381e22b5a02dc11d03960552023cfb101da3eb2020c11100e500d602381cb0a7e0d74383803501e60e8c2a080410a1e016c29180eb1d0a0a444d6405b9c821c1c02089cf04a6441c0b1854113f21d1424b868701fe023c01786a31d3a110a023c047006a1c1c1d18041811a441c02d80410e6a03aa023c047012a390452f4047806a0e8c7d4896b00be031488380470e6a0a6c07540478a1e094c36182e70e0e0e8c36a8745027e046c086811701ae34b46ad80471add00d6079803500ea3ea40db4075839601d201ac0351d1e06da01ac1af03960034858803481e703cc4cc81cb014e06fa079c57703c903b62d38e448017002c3884039807203a62a08d9a81c32b5c4bf8293156d037e0ca909c81b70e2c836404b87e2012a06bc4fd009503461f6804a819f0fac02540cd87d2012a065c3e70095030e1f1804a817f0fd402540bd87e6012a059c3ef009502be2f2804a815b18240614083865a020a01ac3a3006902960f5813a80a7014c0d340a3a20603b2032c06513c900f61e5803c80c7018c01e407d80fa43ca050c38b01c1025e2d3834e80470314011800681230aac0e8408f823e03147148006810f0764539407f82023cdc7478f1880e305a4038403d854a00f203ec1510a8a00f203ac12b0019006600c826c80db017405b406780ce34fc1268d5080cf092c1278d8e80b3106c092804a807b390482d803d001a0a1c7428058807b1c1c01e8293001b0254006404b8096019c03a806d17a501d6033804b042e122c0258067042e3cac02580670a1e085a036c04b00ea019e0368067220d01b6033829d0321019e72080670e7e021c152808f0e0e024401e4067810e01b4720807d0e82198c01e853f06d21cdc08c80671f8608bc017905b020901f603e8c0301f627bc742829316d101f67e180a31c82019c043806d06d214fc04b873900fa0e2c31e906d005e028442088311eee01fc0528b910456094c23f8b8c80ff2c9c10d807e814b0cac39c839301760bf42fc850f0159028e00380fb17f10286043806d0c7a0be442088310fea086c5f94097810e0114047817b01230a64006408f800a037a043ce250096085c059804b010e023c7128bcd17a605045ea848b1d0a211c06b8b590a760d9c4ed828b162a032c03383011f522e0a047c04b1c4a085a043ce25010d) (ReplayFast.packedGroup 6 0xfc073401d832a006e06080ad008a070c0e283410036019c7478fe480373ebc0e181c500360074011801300420264003809b03e1008e03180d2803b001c009801b1f4a1d1200dc0ad01e1004601180410e2d001e0568e41000e01e40028fc301be0ed4022812701461b5400d400f815e03ca003c007064a1f9c0d581a9068e010c09e818104d60072003c025005601dc0078007013e01642598090800f00947e1802700de001c002801080573f0c36a80a901d5003e01282131f86004c03b803100b200ac017800f000a01b2018c0a9012601ca015c09f027202ea012c02b065e01140148024805b00ec78c402b8152004c05d85f88053027c0584001815202b405d80ad008a004c056816320b600a4196800101d23a7425790c70229000674e80a9004e020c0108001005a108c12d802a805b009c295802b1d5a3f4a014c013015202b401380830042416c0b18e430052021401b803304be00aa014c0ad002602a40418021029a416c1d98744800f03140648006803702940538077007100661308966802700f402740118daa0174007c04d01f1000e00780030026032c06780ad1be9003e009801100063784025800e802700440018d1b1a4a030c007c0ad00fd000e0088003001e01a40388e1b01a237c2007c0ad0022000c0078051005e004c74e8097004a3d2405480830062006412d832f001603f40444013815a0044001800f00a200bc03080a1086e17e401a852d003606ac111801904b60444005400f80a2354406780ad1ab1000e008801300d234ac68d802f0006173c07740038152000c00784cf011d009604b81aa8037006c04b401380e234da008c011002600a40128061010e107c0ad80b9005a3a9407681f6804b0044012802999d6169c0cf40258022012422480e100d63a74227844d00de009401480468093004c008804901c200940548df90a62012c2548e0280933a74009801108aa114c02f806f004a37e40258e03097612f4023cda31ae238546db8e171afa014c71f82c8805b01246fc4013802234bc2d3802d0792004c02f8820805b30e420f87a1095215240f180468023004461c80ad1a5602cc692802d1a6601ae2248eac805b02b43748d2a805311242584011817a02fc05680271bea01ac0378db3089e021c2268d6d1d3a382c0088d9f01c61e543cd8e9b005a3dec3fe8029048600546ac406b817e02f40568df519b602a4787404d809a34740668d30809b033c05f8dec808317347a74035811a14c401a8082804302b40104027805e031a010ce9d0b5a350402680f5004e031c0178020804f02941d581710b01008607a85ad004207f405587451b3a022c0dc8137034a010402640219d0a02a407a80750946009c01081f0804f3a7409b8d811a8206e47a480f5013a031c03580b50e1e16b407280f7004e01bc2ee820b00b603e66968e0701a237a207bcf4f0ba6009a07ac687018d02762d680f50e1e039404e40f581160272026c137037206aa020cdc11f99009e2db8027034a05ac0d58313064e1b5402d8d7b1a5a36847088ce319c236d46ad804d0b42396c02040f381ae381a035c02f00d5027606b811e80d700040358e85037201c409b81a5013a06ac6a085ad1f0e3904079844b1d5a03d42c080a503e103d607a83ab06e60cc207ac1ff02e20b8c052833081e716b40948f41038e0874318409d889e02747a081c7043a080202dc05b00d903c6054808281df00f47a7408b8152022a03cc02f009d003603c800c811b02340064047808e0032074c0e9001903ae0fc800c81cb059c00640e182ca003206dc2090019034e13f800c81930b54006407780ee0032007c00f0019031e795800c817715e400640b99f5a003205ac763001902c6319800c815b143c00640a98a820032053c7410019029639f800c81471ce400640a18922003204fc4850019021e23f800c810715b400640738ad60032038c567001901ae2b2800c80cf151c00640638a8a0032030c5430019013e129800c8093012c70140458652003201cc06d007100f6245800c806b00342868000805f123400640259042004c740400d804a001400680c906660112012c0251d0a01240334025800a0092015c073001604c404040238b4e39b200bc02313ba00ac4df832b002d00ae0068e41139e008c4ee806b13f20e2c7e180b7013e27dc712906d12d5008e1d1802313f200ac4df805f018a00bc4fb8e41139e0c54154804f20e202a44d6402f804627e41d1805f018a00ac4df83870dfa390400489cf12d60c5415486c5067e02c40d68841108605ac11e87b5038a0bcc1ce8265135900ae006802f006a02dc2849015071e00aa01ac00d1c82273c01189f9005e1b0418c883310861d64287803d02c6020402b80ef130500ae01589ac805f27dc00683a3006a090c85f850f0106260a011c023005d013e006829105120204320899880470e840068071009e266403089f71f4a05ac03189bf1e16008c72c883b0efd01c6006896b02823e94040882b063e021a031c06313ee013c035803513b901ae161800c809f003402782c313b9013e02782970101013e0a0800c805f39044e7400b801601aa015c2910101002e0178995005626441b584cb001a013c1ca87391d863ce413d800a809f268c35f804f005e26540068393013e02ec28783290071013e0068541005e)) (q (ReplayFast.packedGroup 4 0x640d9400f80f2000c000838b01b9003603c80548017004c05680030e32036a001c00700f200044f3800d000600a403c80d700a9000e03c8013000201940408025002e182c0568029015e002c01080031052380a005c01300223822000c079002602041d180ad00021c641c380db00160c64360805f016e18f400a8842801701e41d1805500020e1c31e801300f239040128081108220c406a800f05220a5c4d3800b12fa04b40de81e903fd000672080011d0a009a000c001002601e40408e85052226da00ac759003500060098079063202040068fa507f605ac05b86c3002a00044e387f70f62208c05480d300ad006e04f8056802b004c03c83fb016e1b0c7d2816b0632009400b808109c620bc41a82910f621d643bf8057000201e44d283c30259003e03c8025012a003c415801f01b2008a007c079000200ac1d18095015a009400d801d001e070c01681a4801f01e404a8025003e0364011801300f239040bf86d50746025402d80b7000200ac00d8331015a036c01280150102071c7a0834b005e384c04f80210432003a00dc01300f202b406d8e41012a006c05b805b0daa3724017c09f01ad00ae03c8319063639044dc4027802601e40408291134d00960568044803705fc056801a803301e40af8019002d006e00d81a88047) (ReplayFast.packedGroup 2 0xa001c0098079000600040128017010200340048967001e002c032906b0455002e0098079001e009400b8001001a00244b3853d001602b4001808100c6020c35f809f0042035c057863d00f6210442186a30f061d64814807d00ae0d5c1bd89bb058e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29094 : (runProg 6 (evenMask 217) (s29094,get4 s29094 0) p29094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h64 h76 h79 h80 h88 h98 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4893,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1849,Z5782,Z1849,Z1849⟩,⟨(R u113 Z2708 113),(R Z7817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4130,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),Z5155,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2059 103),(R Z6291 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2874⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1401,Z5430,Z1401,Z1401⟩,⟨(R u106 Z2269 106),Z6692,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z546 76),(R Z4789 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,Z5594,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7312,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,(R Z5087 u20 20),Z1029,Z1029⟩,⟨(R u109 Z1905 109),Z5868,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z7846,Z2774,Z2774⟩⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5192,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6436,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2942⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4535,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u76 Z1442 76),Z5463,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2307 45),Z6856,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z611 76),Z4811,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5654,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2531 49),Z7550,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,Z5106,Z1091,Z1091⟩,⟨Z1966,(R Z6028 u64 64),Z1966,Z1966⟩,(R Z2810 u39 39)⟩,⟨⟨Z286,(R Z4310 u20 20),Z286,Z286⟩,⟨Z1317,(R Z5338 u20 20),Z1317,Z1317⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6584,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u65 Z447 65),Z4619,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5502,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6951,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3310⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4832,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u98 Z1750 98),Z5697,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2586 49),Z7706,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z5132,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6140,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2835⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4362,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1357,(R Z5381 u20 20),Z1357,Z1357⟩,⟨Z2223,Z6645,Z2223,Z2223⟩,(R u60 Z3056 60)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4754,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u29 Z1506 29),Z5538,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2453 16),Z7028,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3352⟩,⟨⟨(R Z904 u20 20),Z4854,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨Z2626,Z7771,Z2626,Z2626⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,Z4899,Z967,Z967⟩,⟨(R u98 Z1855 98),Z5806,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2734,(R Z7822 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z184 76),Z4139,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1203 24),Z5161,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2063 103),Z6372,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2883⟩,⟨⟨(R u24 Z359 24),Z4479,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1408,Z5439,Z1408,Z1408⟩,⟨(R u76 Z2275 76),(R Z6708 u64 64),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z555 79),(R Z4795 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1564 29),Z5604,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7517,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z5091,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,Z5968,Z1940,Z1940⟩,⟨Z2778,(R Z7852 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z267,Z4186,Z267,Z267⟩,⟨(R u29 Z1255 29),(R Z5317 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6500,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,(R u60 Z2959 60)⟩,⟨⟨Z392,Z4547,Z392,Z392⟩,⟨Z1450,Z5471,Z1450,Z1450⟩,⟨(R u109 Z2316 109),Z6863,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4815,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5662,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2552 113),(R Z7560 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3978,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1099 24),Z5114,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2004 103),Z6060,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2817⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨Z1327,(R Z5353 u20 20),Z1327,Z1327⟩,⟨(R u106 Z2185 106),(R Z6600 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3038⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4691,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6966,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3314⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4837,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5704,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2590 49),Z7716,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1153 24),Z5137,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2042,Z6160,Z2042,Z2042⟩,Z2846⟩,⟨⟨(R u79 Z328 79),Z4379,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1368,(R Z5407 u20 20),Z1368,Z1368⟩,⟨Z2230,(R Z6652 u64 64),Z2230,Z2230⟩,(R u60 Z3066 60)⟩,⟨⟨(R u106 Z505 106),Z4758,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1510 29),Z5549,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u111 111),Z7105,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3359⟩,⟨⟨Z921,Z4859,Z921,Z921⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨Z2661,Z7780,Z2661,Z2661⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z5074 u20 20),Z985,Z985⟩,⟨(R u98 Z1859 98),Z5853,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2754,Z7830,Z2754,Z2754⟩⟩,⟨⟨Z190,Z4147,Z190,Z190⟩,⟨(R u24 Z1210 24),Z5179,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2070,Z6388,Z2070,Z2070⟩,(R Z2891 u88 88)⟩,⟨⟨(R u16 Z364 16),Z4507,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1412,Z5450,Z1412,Z1412⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6798,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3205⟩,⟨⟨(R u76 Z594 76),Z4800,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1581 93),Z5613,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z7539,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z5097,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,Z5996,Z1948,Z1948⟩,Z2783⟩,⟨⟨Z275,(R Z4262 u20 20),Z275,Z275⟩,⟨(R u93 Z1287 93),(R Z5323 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6516,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4567,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1461 u124 124),Z5477,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6872,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3293⟩,⟨⟨(R u16 Z682 16),Z4821,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),Z5668,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7610,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5121,Z1114,Z1114⟩,⟨(R u103 Z2013 103),Z6080,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2822⟩,⟨⟨Z294,Z4334,Z294,Z294⟩,⟨Z1331,(R Z5363 u20 20),Z1331,Z1331⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,(R Z3046 u124 124)⟩,⟨⟨(R u76 Z488 76),Z4703,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1495 93),Z5526,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z7004,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨(R u16 Z797 16),Z4843,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z7724,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,⟨(R u24 Z1158 24),Z5143,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2047,Z6200,Z2047,Z2047⟩,(R u24 Z2853 24)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4406,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1381,(R Z5414 u20 20),Z1381,Z1381⟩,⟨(R Z2238 u111 111),Z6668,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z536 u12 12),Z4764,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),Z5575,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7158,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3376⟩,⟨⟨Z927,Z4867,Z927,Z927⟩,⟨Z1836,Z5752,Z1836,Z1836⟩,⟨(R Z2675 u124 124),(R Z7790 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z5078 u20 20),Z1019,Z1019⟩,⟨Z1864,Z5859,Z1864,Z1864⟩,⟨Z2764,Z7835,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1217 24),Z5185,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2074,Z6420,Z2074,Z2074⟩,(R u113 Z2921 113)⟩,⟨⟨(R u24 Z369 24),Z4519,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u60 Z1420 60),Z5458,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),Z6850,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨(R u76 Z601 76),Z4804,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5645,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2524 49),Z7543,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3878,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1070 93),Z5102,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1956 98),Z6012,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2787⟩,⟨⟨Z282,(R Z4294 u20 20),Z282,Z282⟩,⟨Z1307,(R Z5330 u20 20),Z1307,Z1307⟩,⟨(R u106 Z2175 106),(R Z6532 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2999⟩,⟨⟨(R u1 Z408 1),Z4599,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),Z5497,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R Z6882 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3300⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4826,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z7625,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z5126,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),Z6093,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z298,Z4350,Z298,Z298⟩,⟨Z1353,(R Z5372 u20 20),Z1353,Z1353⟩,⟨Z2211,Z6632,Z2211,Z2211⟩,(R Z3050 u124 124)⟩,⟨⟨(R u76 Z496 76),Z4719,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1501 29),Z5532,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z7017,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),Z5720,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),(R Z7731 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4043,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1167,Z5148,Z1167,Z1167⟩,⟨(R Z2054 u39 39),Z6220,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2868⟩,⟨⟨(R u103 Z342 103),Z4418,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨Z2247,Z6681,Z2247,Z2247⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u76 Z542 76),(R Z4785 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1534 93),Z5580,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z7267,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3405⟩,⟨⟨Z934,Z4875,Z934,Z934⟩,⟨(R u98 Z1845 98),Z5775,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2679 u124 124),Z7803,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),Z4894,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1852,Z5784,Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z7818,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4134,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1197 u88 88),Z5156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2060 103),(R Z6292 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2877⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u106 Z2270 106),Z6696,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z548 76),(R Z4790 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),Z5598,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z7390,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z5088,Z1030,Z1030⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5871,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z7847 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z261,Z4175,Z261,Z261⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5313 u20 20),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6440,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2946⟩,⟨⟨Z380,Z4538,Z380,Z380⟩,⟨Z1444,Z5464,Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4812,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z7552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3883,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R u98 Z1968 98),Z6036,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z2811 u39 39)⟩,⟨⟨Z287,Z4314,Z287,Z287⟩,⟨Z1321,(R Z5339 u20 20),Z1321,Z1321⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6588,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z455 u77 77),Z4675,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),Z5504,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6952,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4833,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5698,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u49 Z2587 49),Z7710,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨(R (R u103 Z2029 103) u111 111),Z6144,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2840⟩,⟨⟨(R Z323 u39 39),Z4366,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,(R Z5403 u20 20),Z1358,Z1358⟩,⟨Z2224,Z6647,Z2224,Z2224⟩,(R u60 Z3060 60)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4755,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u29 Z1507 29),Z5540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z7029,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3353⟩,⟨⟨(R Z906 u20 20),Z4855,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨Z2628,(R Z7775 u64 64),Z2628,Z2628⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z4900,Z971,Z971⟩,⟨(R u98 Z1856 98),Z5807,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2748,Z7823,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z185 76),Z4142,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1204 24),Z5163,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2064 103),Z6376,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2888 u88 88)⟩,⟨⟨Z360,Z4494,Z360,Z360⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R u76 Z2277 76),(R Z6712 u64 64),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z556 79),(R Z4797 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1566 29),Z5607,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z7520,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),Z5092,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1945 u34 34),Z5976,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2780⟩,⟨⟨Z269,Z4187,Z269,Z269⟩,⟨(R u29 Z1266 29),(R Z5318 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2165 106),Z6504,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4550,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),Z5472,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2322 109),Z6864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4816,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1645,Z5663,Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R Z7565 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3979,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),Z5116,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2007 103),Z6068,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨Z1328,(R Z5357 u20 20),Z1328,Z1328⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,Z3041⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4694,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6986,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z791 16),Z4838,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z7717 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1154 24),Z5138,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2044,(R Z6168 u64 64),Z2044,Z2044⟩,(R u24 Z2847 24)⟩,⟨⟨(R u103 Z330 103),Z4382,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1369,(R Z5408 u20 20),Z1369,Z1369⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,(R u60 Z3067 60)⟩,⟨⟨Z512,Z4759,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5554,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7126,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3370⟩,⟨⟨Z923,Z4863,Z923,Z923⟩,⟨Z1827,Z5746,Z1827,Z1827⟩,⟨Z2664,Z7782,Z2664,Z2664⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5075 u20 20),Z986,Z986⟩,⟨(R u98 Z1860 98),Z5855,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2757,(R Z7832 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z194,Z4151,Z194,Z194⟩,⟨(R u24 Z1211 24),Z5181,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2071,(R Z6400 u64 64),Z2071,Z2071⟩,(R Z2892 u88 88)⟩,⟨⟨(R u24 Z365 24),Z4511,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u76 Z2286 76),Z6837,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3207⟩,⟨⟨(R u76 Z595 76),Z4801,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5638,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7540,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5098,Z1042,Z1042⟩,⟨(R Z1949 u34 34),Z6000,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2784⟩,⟨⟨Z276,(R Z4266 u20 20),Z276,Z276⟩,⟨(R u93 Z1292 93),(R Z5327 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2172 106),Z6520,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u106 Z2991 106)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4571,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1471 29),Z5480,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z6875,Z2329,Z2329⟩,Z3294⟩,⟨⟨Z696,Z4822,Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),Z5670,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7613,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1120,Z5122,Z1120,Z1120⟩,⟨(R u103 Z2015 103),Z6084,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z295,Z4335,Z295,Z295⟩,⟨Z1342,(R Z5367 u20 20),Z1342,Z1342⟩,⟨Z2199,Z6620,Z2199,Z2199⟩,(R Z3047 u124 124)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4707,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u93 Z1497 93),Z5527,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z7011,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z5713,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z7725,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4034,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1160,Z5144,Z1160,Z1160⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,(R u24 Z2856 24)⟩,⟨⟨(R u103 Z336 103),Z4407,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1382,Z5418,Z1382,Z1382⟩,⟨(R Z2240 u111 111),(R Z6672 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4766,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1531 93),Z5576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7165,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩,⟨⟨Z930,Z4871,Z930,Z930⟩,⟨Z1837,Z5757,Z1837,Z1837⟩,⟨(R Z2676 u124 124),Z7797,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5082 u20 20),Z1023,Z1023⟩,⟨Z1869,Z5862,Z1869,Z1869⟩,⟨Z2769,(R Z7836 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1221 24),Z5186,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2076,Z6424,Z2076,Z2076⟩,(R u113 Z2927 113)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4530,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z6851,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z605 76),Z4807,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z7544,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z5103,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1957 98),Z6016,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2796⟩,⟨⟨Z283,(R Z4295 u20 20),Z283,Z283⟩,⟨Z1310,(R Z5334 u20 20),Z1310,Z1310⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6572,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R u60 Z3000 60)⟩,⟨⟨Z429,Z4603,Z429,Z429⟩,⟨(R u29 Z1477 29),Z5498,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z6883 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3304⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4827,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7626 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z5127,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6096,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2831⟩,⟨⟨Z299,Z4351,Z299,Z299⟩,⟨Z1354,(R Z5376 u20 20),Z1354,Z1354⟩,⟨Z2212,Z6636,Z2212,Z2212⟩,Z3051⟩,⟨⟨(R u76 Z497 76),Z4731,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1503 29),Z5533,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z7020,Z2435,Z2435⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),Z5721,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),(R Z7732 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4046,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1190,Z5151,Z1190,Z1190⟩,⟨(R Z2055 u39 39),(R Z6232 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2869⟩,⟨⟨(R u79 Z343 79),Z4426,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u60 Z2248 60),Z6683,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4786 u20 20),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1535 93),Z5582,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z7276,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3413⟩,⟨⟨Z936,Z4889,Z936,Z936⟩,⟨(R u98 Z1846 98),Z5778,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2680 u124 124),Z7806,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z960 u20 20),Z4896,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z7820,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4135,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),Z5159,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2061 103),Z6352,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2878⟩,⟨⟨(R u24 Z356 24),Z4471,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1406,Z5437,Z1406,Z1406⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6700 u64 64),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z550 79),(R Z4793 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1555 29),Z5602,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z7493,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3859,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5956,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R Z7848 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z262,Z4182,Z262,Z262⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5314 u20 20),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6444,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z383,Z4539,Z383,Z383⟩,⟨(R u76 Z1445 76),Z5468,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),Z6858,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3242⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4813,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5658,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u113 Z2550 113),Z7558,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3885,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1096 24),Z5110,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1969 98),Z6048,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z2812 u39 39)⟩,⟨⟨Z288,Z4315,Z288,Z288⟩,⟨Z1322,(R Z5341 u20 20),Z1322,Z1322⟩,⟨(R u106 Z2181 106),Z6592,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3018⟩,⟨⟨Z459,Z4679,Z459,Z459⟩,⟨(R u93 Z1486 93),Z5505,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4834,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5700,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2588 49),Z7712,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4011,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1149 24),Z5134,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2030,Z6148,Z2030,Z2030⟩,Z2841⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4370,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1359,(R Z5404 u20 20),Z1359,Z1359⟩,⟨Z2225,Z6648,Z2225,Z2225⟩,(R u60 Z3061 60)⟩,⟨⟨Z502,Z4756,Z502,Z502⟩,⟨(R u29 Z1508 29),Z5541,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,(R Z7036 u64 64),Z2475,Z2475⟩,Z3355⟩,⟨⟨(R Z907 u20 20),Z4857,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,Z5742,Z1824,Z1824⟩,⟨(R u60 Z2645 60),Z7776,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z4903,Z983,Z983⟩,⟨(R u98 Z1857 98),Z5809,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2749,Z7825,Z2749,Z2749⟩⟩,⟨⟨Z186,Z4143,Z186,Z186⟩,⟨(R u24 Z1205 24),Z5164,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2065 103),Z6380,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4495,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1410,Z5448,Z1410,Z1410⟩,⟨(R u106 Z2279 106),Z6723,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 Z557 79),(R Z4798 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1568 29),Z5608,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z7531,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z5093,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1946 u34 34),Z5980,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2781⟩,⟨⟨Z270,(R Z4254 u20 20),Z270,Z270⟩,⟨(R u93 Z1281 93),(R Z5321 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2166 106),Z6508,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z401 u80 80),Z4551,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u76 Z1453 76),Z5475,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2323 109),Z6867,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4817,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5666,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7566 u64 64),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),Z5117,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2009 103),Z6072,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2820⟩,⟨⟨Z292,Z4327,Z292,Z292⟩,⟨Z1329,(R Z5358 u20 20),Z1329,Z1329⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,Z3042⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4695,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u93 Z1492 93),Z5522,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6987,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z792 16),Z4839,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1787 u39 39),Z5708,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z7720,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),Z5139,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2045,Z6184,Z2045,Z2045⟩,(R u24 Z2850 24)⟩,⟨⟨(R u79 Z331 79),Z4402,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z5410 u20 20),Z1370,Z1370⟩,⟨(R Z2236 u111 111),Z6660,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4762,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7153,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3373⟩,⟨⟨Z924,Z4864,Z924,Z924⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨Z2667,Z7785,Z2667,Z2667⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R Z5076 u20 20),Z988,Z988⟩,⟨Z1861,Z5856,Z1861,Z1861⟩,⟨Z2762,Z7833,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1215 24),Z5182,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2072,Z6408,Z2072,Z2072⟩,Z2893⟩,⟨⟨Z366,Z4515,Z366,Z366⟩,⟨Z1414,Z5454,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6848,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3208⟩,⟨⟨(R u76 Z599 76),Z4802,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1583 93),Z5639,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z7541,Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z5100,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u34 34),Z6004,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2785⟩,⟨⟨Z277,(R Z4270 u20 20),Z277,Z277⟩,⟨(R u93 Z1293 93),(R Z5328 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 (R u98 Z2173 98) 106),Z6524,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,(R u106 Z2992 106)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4586,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1472 29),Z5494,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6876,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3298⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4824,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5671,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7616,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5123,Z1140,Z1140⟩,⟨(R u103 Z2016 103),Z6088,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2827 103)⟩,⟨⟨Z296,Z4346,Z296,Z296⟩,⟨Z1347,(R Z5368 u20 20),Z1347,Z1347⟩,⟨Z2209,Z6624,Z2209,Z2209⟩,(R Z3048 u124 124)⟩,⟨⟨(R u106 Z492 106),Z4714,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5528,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),Z7012,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4845,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),Z5716,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z7727,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4035,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1161,Z5146,Z1161,Z1161⟩,⟨Z2050,Z6212,Z2050,Z2050⟩,(R u24 Z2859 24)⟩,⟨⟨(R u79 Z340 79),Z4414,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,Z5419,Z1383,Z1383⟩,⟨(R Z2241 u111 111),Z6676,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4767,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1532 93),Z5577,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),(R Z7172 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩,⟨⟨Z932,Z4872,Z932,Z932⟩,⟨Z1838,Z5759,Z1838,Z1838⟩,⟨Z2677,Z7798,Z2677,Z2677⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,(R Z5083 u20 20),Z1024,Z1024⟩,⟨(R u45 Z1880 45),Z5864,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2772,Z7840,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5188,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2082,Z6428,Z2082,Z2082⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z371 16),Z4531,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5460,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2303 45),Z6854,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z606 76),Z4808,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5649,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2527 49),(R Z7545 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z5104,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1962 98),Z6020,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R Z2808 u39 39)⟩,⟨⟨Z284,(R Z4298 u20 20),Z284,Z284⟩,⟨Z1315,(R Z5335 u20 20),Z1315,Z1315⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6576,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u65 Z434 65),Z4607,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1478 29),Z5499,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2338 45),Z6896,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3305⟩,⟨⟨(R Z722 u77 77),Z4828,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7631 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4005,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z5128,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6100 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u103 Z2832 103)⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1355,(R Z5377 u20 20),Z1355,Z1355⟩,⟨Z2215,Z6640,Z2215,Z2215⟩,(R u60 Z3054 60)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4752 u20 20),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u29 Z1504 29),Z5536,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2444 16),Z7025,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,Z5723,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z7769,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4047,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨(R u103 Z2057 103),Z6260,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2871⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4427,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1395,Z5427,Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z6684,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4787 u20 20),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1536 93),Z5583,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z7278,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨Z954,Z4890,Z954,Z954⟩,⟨(R u98 Z1847 98),Z5779,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2681,Z7810,Z2681,Z2681⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z962,Z4897,Z962,Z962⟩,⟨Z1854,Z5803,Z1854,Z1854⟩,⟨Z2731,Z7821,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z182 76),Z4138,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1199 u88 88),Z5160,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2062 103),Z6368,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2880⟩,⟨⟨(R u16 Z358 16),Z4474,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨Z2273,Z6704,Z2273,Z2273⟩,Z3158⟩,⟨⟨(R u79 Z551 79),(R Z4794 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7514,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z1035,Z5090,Z1035,Z1035⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨Z2777,(R Z7850 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z263,Z4183,Z263,Z263⟩,⟨Z1254,(R Z5316 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2950 60)⟩,⟨⟨Z386,Z4546,Z386,Z386⟩,⟨(R u76 Z1447 76),Z5469,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2315 109),Z6861,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4814,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5659,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7559,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u24 Z1098 24),Z5111,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,(R u103 Z2816 103)⟩,⟨⟨Z289,Z4318,Z289,Z289⟩,⟨Z1323,(R Z5347 u20 20),Z1323,Z1323⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6596,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3037⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4687,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u93 Z1488 93),Z5510,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6963,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4836,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5701,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2589 49),Z7715,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),Z5136,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2041,Z6156,Z2041,Z2041⟩,(R u24 Z2844 24)⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4378,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1360,(R Z5406 u20 20),Z1360,Z1360⟩,⟨Z2229,(R Z6651 u64 64),Z2229,Z2229⟩,(R u60 Z3062 60)⟩,⟨⟨(R u106 Z503 106),Z4757,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1509 29),Z5546,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2478,Z7087,Z2478,Z2478⟩,Z3357⟩,⟨⟨Z920,Z4858,Z920,Z920⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z7777,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,(R Z5073 u20 20),Z984,Z984⟩,⟨(R u98 Z1858 98),Z5813,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2750,(R Z7826 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u76 Z187 76),Z4146,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1209 24),Z5178,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2066 103),Z6384,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u24 Z363 24),Z4498,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1411,Z5449,Z1411,Z1411⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6729,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3195⟩,⟨⟨(R u76 Z593 76),Z4799,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1580 93),Z5612,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z7534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),Z5096,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1947 u34 34),Z5988,(R Z1947 u34 34),(R Z1947 u34 34)⟩,Z2782⟩,⟨⟨Z273,(R Z4258 u20 20),Z273,Z273⟩,⟨(R u93 Z1286 93),(R Z5322 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6512,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z402 u88 88),Z4555,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u76 Z1456 76),Z5476,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2325 109),Z6869,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3292⟩,⟨⟨Z671,Z4820,Z671,Z671⟩,⟨(R Z1654 u88 88),Z5667,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),Z7585,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1111 24),Z5118,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2010 103),Z6076,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u103 Z2821 103)⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨Z1330,(R Z5359 u20 20),Z1330,Z1330⟩,⟨Z2197,Z6612,Z2197,Z2197⟩,Z3043⟩,⟨⟨(R u76 Z486 76),Z4702,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6990,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R u16 Z793 16),Z4840,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1788 u39 39),Z5711,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z7721,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1157 24),Z5142,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2046,Z6192,Z2046,Z2046⟩,Z2852⟩,⟨⟨(R u79 Z334 79),Z4403,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1380,(R Z5411 u20 20),Z1380,Z1380⟩,⟨(R Z2237 u111 111),Z6664,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4763,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1529 93),Z5573,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7156,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3375⟩,⟨⟨Z926,Z4866,Z926,Z926⟩,⟨Z1835,Z5749,Z1835,Z1835⟩,⟨Z2673,Z7789,Z2673,Z2673⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R Z5077 u20 20),Z1017,Z1017⟩,⟨Z1863,Z5858,Z1863,Z1863⟩,⟨Z2763,Z7834,Z2763,Z2763⟩⟩,⟨⟨Z218,Z4155,Z218,Z218⟩,⟨(R u24 Z1216 24),Z5183,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2073,Z6416,Z2073,Z2073⟩,(R u49 Z2895 49)⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4518,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u60 Z1417 60),Z5455,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6849,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨(R u76 Z600 76),Z4803,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1590 93),Z5643,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z7542,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z5101,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u98 Z1951 98),Z6008,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2786⟩,⟨⟨Z281,(R Z4274 u20 20),Z281,Z281⟩,⟨Z1304,(R Z5329 u20 20),Z1304,Z1304⟩,⟨(R u106 Z2174 106),Z6528,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z2994 u124 124)⟩,⟨⟨Z406,Z4587,Z406,Z406⟩,⟨(R u29 Z1473 29),Z5495,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z6877 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3299⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4825,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5674,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,Z7618,Z2575,Z2575⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z5125,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2019 103),Z6092,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2828⟩,⟨⟨Z297,Z4347,Z297,Z297⟩,⟨Z1348,(R Z5369 u20 20),Z1348,Z1348⟩,⟨Z2210,(R Z6628 u64 64),Z2210,Z2210⟩,(R Z3049 u124 124)⟩,⟨⟨(R u106 Z495 106),Z4715,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,Z5531,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z7014,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4847,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1797 103),Z5719,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),Z7730,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3653⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4042,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1165,Z5147,Z1165,Z1165⟩,⟨(R Z2053 u39 39),Z6216,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2867⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4415,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u76 Z541 76),(R Z4784 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),Z5579,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z7207,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3385⟩,⟨⟨Z933,Z4874,Z933,Z933⟩,⟨(R Z1839 u34 34),Z5774,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2678 u124 124),Z7801,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5086 u20 20),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5865,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z7844,Z2773,Z2773⟩⟩,⟨⟨(R Z244 u77 77),Z4171,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5189,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,(R u113 Z2934 113)⟩,⟨⟨(R u24 Z372 24),Z4534,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1441,Z5462,Z1441,Z1441⟩,⟨(R u45 Z2305 45),(R Z6855 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z607 76),Z4809,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1594 93),Z5653,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z7547,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3881,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1083 93),Z5105,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1963 98),Z6024,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2809⟩,⟨⟨Z285,(R Z4306 u20 20),Z285,Z285⟩,⟨Z1316,(R Z5336 u20 20),Z1316,Z1316⟩,⟨(R u106 Z2178 106),Z6580,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u65 Z441 65),Z4615,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),Z5501,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6950,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3306⟩,⟨⟨(R u79 Z767 79),Z4829,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5696,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2579 49),Z7705,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5129,Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u111 111),Z6136,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z321 u15 15),Z4355,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1356,(R Z5378 u20 20),Z1356,Z1356⟩,⟨Z2217,Z6644,Z2217,Z2217⟩,(R u60 Z3055 60)⟩,⟨⟨(R u76 Z499 76),Z4753,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2450 16),Z7027,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3351⟩,⟨⟨Z883,Z4853,Z883,Z883⟩,⟨(R Z1815 u97 97),Z5738,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),Z7770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4126 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1195 u88 88),Z5153,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2058 103),Z6272,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2872⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4450,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1396,Z5429,Z1396,Z1396⟩,⟨(R u60 Z2259 60),(R Z6688 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4788 u20 20),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1552,Z5593,Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z7285,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3422⟩,⟨⟨(R Z957 u20 20),Z4892,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1848 98),Z5781,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2682 49),Z7813,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29094 ok29094)
