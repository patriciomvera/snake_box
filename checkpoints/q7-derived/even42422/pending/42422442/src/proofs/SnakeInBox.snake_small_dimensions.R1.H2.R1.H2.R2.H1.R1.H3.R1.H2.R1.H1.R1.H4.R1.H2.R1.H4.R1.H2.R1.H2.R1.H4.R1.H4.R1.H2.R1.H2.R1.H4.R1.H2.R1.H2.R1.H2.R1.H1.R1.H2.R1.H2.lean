import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 9150395803058917769260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15839297676) (lf 81373390077966) (lf 15839297676) (lf 15839297676)) (lf 16443662515)) (node (node (lf 7305658333200028598407) (lf 963870386754863158) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 9150539922645040398388) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120885333) (lf 135249997512726) (lf 8120885333) (lf 8120885333)) (lf 136905775554793)) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 9298240000213807661152) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925315) (lf 2097208) (lf 1925315) (lf 1925315)) (lf 3244303)) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 15570526312) (lf 12953575583) (lf 12953575583)) (lf 16175145129) (lf 3260741))) (node (node (node (lf 1204363) (lf 819744752982736926) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 9150548925446248644652) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 1153055654555844622) (lf 1728595) (lf 1728595)) (lf 136905641320629)) (node (node (lf 11342585993) (lf 12886237248) (lf 11342585993) (lf 11342585993)) (node (lf 16308936883) (lf 8265096208204882935862) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 127554355527716) (lf 1827027) (lf 1827027)) (lf 141304224719085)) (node (node (lf 12013723795) (lf 9150449830861283524624) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 10403020812) (lf 516147) (lf 516147)) (node (lf 15638241477) (lf 2097232) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 1843359) (lf 136350046027806) (lf 1843359) (lf 1843359)) (node (lf 581699) (lf 108862053597240) (lf 581699) (lf 581699)) (lf 132507057873069) (lf 3178841))) (node (node (node (lf 9463472261) (lf 1134999476013858856) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726246480931749908) (lf 9932570644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298276040563618382004)) (node (node (lf 95117487743115) (lf 1117015863829921888) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593222676) (lf 8855401031261475225664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810645) (lf 9076680879959936892964) (lf 1810645) (lf 1810645)) (lf 141303956250849)) (node (node (lf 14295670933) (lf 6641584558137745408030) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 16845553686) (lf 2056371) (lf 2056371)) (node (lf 7449927719) (lf 1108013059601662008) (lf 7449927719) (lf 7449927719)) (lf 3391789)) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 78074452492296) (lf 14295801989) (lf 14295801989)) (lf 13503521126143666995246) (lf 3195235))) (node (node (node (lf 2617368583) (lf 1135014320159031342) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 123156980039726) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839052823) (lf 8707601875600417259542) (lf 5839052823) (lf 5839052823)) (lf 1117028513516142774)) (node (node (lf 9731956875) (lf 16912449603) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 9150593983432754987092) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589668572) (lf 91264834273318) (lf 140752589668572) (lf 140752589668572)) (lf 3293443)) (node (node (lf 14429708439) (lf 95668115193886) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 91269867438118) (lf 12953559221) (lf 12953559221)) (lf 13282196226605860044900) (lf 3309881)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 15637995717) (lf 135249057988616) (lf 15637995717) (lf 15637995717)) (lf 1657386792662171728) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 1008895936393117712) (lf 548871) (lf 548871)) (node (lf 31338833174565) (lf 9150404810258172526636) (lf 31338833174565) (lf 31338833174565)) (node (lf 14966907023) (lf 747675608838094862) (lf 14966907023) (lf 14966907023)) (lf 9224480056519836713138)) (node (node (lf 9740061023700435124228) (lf 1135007172595253302) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 9150593965840568942644) (lf 131403384938639) (lf 131403384938639)) (node (lf 189124053745748) (lf 8707754997987748134934) (lf 189124053745748) (lf 189124053745748)) (lf 140754200477940)) (node (node (lf 1225023080250851340) (lf 95667175669776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 17181474884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 1279072875734794252) (lf 9298113863140357341214) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 864796144030826654) (lf 15973179502) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449976939) (lf 3211591))) (node (node (node (lf 1597587) (lf 1116982328389730334) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 9298167914032467279916) (lf 92919873962120) (lf 92919873962120)) (node (lf 16309199059) (lf 9002686729286012026900) (lf 16309199059) (lf 16309199059)) (lf 139104933028069)) (node (node (lf 1006739467) (lf 963886881576763476) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 9298167919530025418806) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 135250937036836) (lf 1728667) (lf 1728667)) (lf 141304224653501)) (node (node (lf 1220629) (lf 8265096187314162008080) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025017898) (lf 747682759824424974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15906676901) (lf 135255500439656) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 1843393) (lf 9150359772062875484200) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 17181925432) (lf 1630403) (lf 1630403)) (lf 139104396091621) (lf 3342681))) (node (node (node (lf 10000375941) (lf 819749701120606252) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7896161322331974303790) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 127553281785876) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 9731940485) (lf 15033720928) (lf 9731940485) (lf 9731940485)) (node (lf 134702859460773) (lf 9150593972437638709312) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510338135) (lf 9003056033251550101540) (lf 6510338135) (lf 6510338135)) (lf 1157563659344281792)) (node (node (lf 30238650327059) (lf 9150341752166807830558) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 1130531059885998102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040927463) (lf 1108019656671526968) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 99517413531813) (lf 9150449844055423057960) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762288046086) (lf 90169080578056) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 16175194343) (lf 3260777))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 136351119769646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 118211661586583) (lf 7305658333195195957270) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398)) (node (node (lf 96217938927759) (lf 7084261372214724771856) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 131955623329876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942147) (lf 8560181054193896308774) (lf 942147) (lf 942147)) (lf 3514795)) (node (node (lf 100615985488019) (lf 8264952079822667284510) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 1130512369261789222) (lf 16980091061) (lf 16980091061)) (lf 13282196226605860028456) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 9298275998224501112872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15570878660) (lf 1153049057083326472) (lf 15570878660) (lf 15570878660)) (lf 141303419363561) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 1134986279256350736) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 8265006130714777223212) (lf 57728185999399) (lf 57728185999399)) (node (lf 14899789966) (lf 129751902421006) (lf 14899789966) (lf 14899789966)) (lf 68727597867093)) (node (node (lf 9731907719) (lf 954868685058244672) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 131953475846196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1007709) (lf 91270471270436) (lf 1007709) (lf 1007709)) (lf 1024123)) (node (node (lf 9731940489) (lf 9150395787665754980368) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258181) (lf 130855172161606) (lf 7047258181) (lf 7047258181)) (lf 3326231)) (node (node (lf 1288081174635470870) (lf 117658348077086) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 16846323828) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040943787) (lf 3342663))) (node (node (node (lf 2483101701) (lf 774711505823563816) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580040) (lf 9298276000423524368428) (lf 127554691580040) (lf 127554691580040)) (node (lf 16309182611) (lf 7231862348601457147924) (lf 16309182611) (lf 16309182611)) (lf 136905641205941)) (node (node (lf 765696608578928779) (lf 1135023665269669972) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 31339638464533) (lf 136351656640566) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 1044925280483213348) (lf 8389402717) (lf 8389402717)) (lf 9445872513899808129212)) (node (node (lf 5704425477) (lf 117657408552976) (lf 5704425477) (lf 5704425477)) (node (lf 1548443) (lf 747682760227078164) (lf 1548443) (lf 1548443)) (node (lf 9003074085041038983332) (lf 17181868148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326245)) (node (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 1459212463387459588) (lf 140754334302278) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104396091565) (lf 3539291))) (node (node (node (lf 13221666949) (lf 1116987276527599660) (lf 13221666949) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 116559910174766) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 990909030104334484) (lf 1044916484390191124) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775538391)) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 131954281152576) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843423) (lf 107763280150566) (lf 1843423) (lf 1843423)) (lf 9482761497348356702400)) (node (node (lf 10256632915856606773254) (lf 7822194193255813709854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532541) (lf 11007123492) (lf 532541) (lf 532541)) (node (lf 16577847527) (lf 9076843028238220197958) (lf 16577847527) (lf 16577847527)) (lf 3391797)) (node (node (lf 125906229469349) (lf 8855392010868080934952) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761479) (lf 8707610875103090622472) (lf 1761479) (lf 1761479)) (lf 16040911023) (lf 3309933))) (node (node (node (lf 11208302727) (lf 1080962877555081268) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 100067638165556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116066455) (lf 10066788374) (lf 135804116066455) (lf 135804116066455)) (lf 8121147497)) (node (node (lf 11745222795) (lf 86871082516496) (lf 11745222795) (lf 11745222795)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990885) (lf 13153894456) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 7896026205551422750854) (lf 7896026205547059920926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1007672) (lf 4362592311) (lf 4362592311)) (lf 16712016103) (lf 3440961)) (node (node (lf 127005338443943) (lf 7895990184446622285868) (lf 127005338443943) (lf 127005338443943)) (node (lf 15570878600) (lf 91268860657676) (lf 15570878600) (lf 15570878600)) (lf 132507124990184) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 7896161321232462676012) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 1107963581578018830) (lf 62128917192721) (lf 62128917192721)) (lf 68727329169461)) (node (node (lf 92918464454789) (lf 1116998271643877440) (lf 92918464454789) (lf 92918464454789)) (node (lf 3691421747) (lf 7896071254737473241142) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 11006312484) (lf 1827037) (lf 1827037)) (lf 2072701)) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 85221278416904) (lf 516157) (lf 516157)) (node (lf 7852564517) (lf 15838576720) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 12819095695) (lf 9150666011339979096094) (lf 12819095695) (lf 12819095695)) (node (lf 17248559295) (lf 2097307) (lf 17248559295) (lf 17248559295)) (lf 68727060930605) (lf 3244369))) (node (node (node (lf 4630618117) (lf 864783491727163427) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 9297969756748374245422) (lf 7181033515) (lf 7181033515)) (node (lf 7852433477) (lf 91269397528596) (lf 7852433477) (lf 7852433477)) (lf 139104664330421)) (node (node (lf 1140957189) (lf 14362632278) (lf 1140957189) (lf 1140957189)) (node (lf 93089501971846011145191444) (lf 8855392024062220468288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1024093) (lf 140748494667812) (lf 1024093) (lf 1024093)) (lf 141304224751809)) (node (node (lf 14295408787) (lf 131951059927056) (lf 14295408787) (lf 14295408787)) (node (lf 1564827) (lf 140747421474836) (lf 1564827) (lf 1564827)) (node (lf 7047274567) (lf 1098987168514752568) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 1368227) (lf 9150395800859894513704) (lf 1368227) (lf 1368227)) (node (lf 1876165) (lf 140754334695542) (lf 1876165) (lf 1876165)) (lf 15906676909) (lf 3490145))) (node (node (node (lf 1543577607) (lf 810743601377476654) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 117659421818926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 6125057705276382412822) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 25840603750411) (lf 16644333688) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 8855401042256591503444) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 134151559610406) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 12282159251) (lf 94568603549726) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 1130537657895387172) (lf 8389107765) (lf 8389107765)) (lf 16577781927) (lf 3424567)) (node (node (lf 8412526040113757855906) (lf 8265105207707556298792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 127552476479496) (lf 14430036103) (lf 14430036103)) (lf 62129856946257) (lf 3457393))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 9298023803242437673012) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108003719927611542) (lf 127553416003606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528306077753)) (node (node (lf 11745353871) (lf 92368640737296) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220161190) (lf 9298276023513268551766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 15838576696) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1220745) (lf 7896071241543333707806) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 13288824902) (lf 4228309023) (lf 4228309023)) (lf 16712016101) (lf 3547567)) (node (node (lf 127005875364007) (lf 7084360466799689891884) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 130851279847436) (lf 14832672909) (lf 14832672909)) (lf 7986913395) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 810737552788455440) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 9297969755648862617644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15839494284) (lf 82472901722126) (lf 15839494284) (lf 15839494284)) (lf 16577880275)) (node (node (lf 1122313) (lf 963877534855512118) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 116560312827956) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967255) (lf 17181098006) (lf 8120967255) (lf 8120967255)) (lf 141303956300009)) (node (node (lf 44531361898505) (lf 6641611572038928285712) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772813353) (lf 131956428636256) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925283) (lf 108864805060676) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 156134677839884) (lf 7896161313535881281566) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292335) (lf 16846225512) (lf 12819292335) (lf 12819292335)) (lf 16712016041) (lf 3293509))) (node (node (node (lf 1335435) (lf 954870333990141982) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 9298122878036193493036) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 6051207677487115059220) (lf 5839167571) (lf 5839167571)) (lf 139104664576213)) (node (node (lf 1187977) (lf 12885450816) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 129753378816036) (lf 2056415) (lf 2056415)) (lf 141304224719069)) (node (node (lf 14161207443) (lf 9298023783451228373008) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 16845471756) (lf 516139) (lf 516139)) (node (lf 15638241445) (lf 129757942218856) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 15100797073) (lf 138549069316126) (lf 15100797073) (lf 15100797073)) (node (lf 614467) (lf 138001997414456) (lf 614467) (lf 614467)) (lf 16980484331) (lf 3211609))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 8265006131814288850990) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 107762072190996) (lf 134704470319301) (lf 134704470319301)) (lf 9150688575524852891828)) (node (node (lf 9731940491) (lf 1117015865977405536) (lf 9731940491) (lf 9731940491)) (node (lf 99517816152213) (lf 9150548936441364922432) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353237) (lf 1153029267752779812) (lf 16980353237) (lf 16980353237)) (lf 141303956250817)) (node (node (lf 117110136283269) (lf 7822176178857304195102) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 85222217941014) (lf 1400987) (lf 1400987)) (node (lf 7986798663) (lf 140753058463800) (lf 7986798663) (lf 7986798663)) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 7822284270745919422504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1152999579059339272) (lf 1630279) (lf 1630279)) (lf 13503521126143666995246) (lf 3178857))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 9150666020136072118318) (lf 130304812884133) (lf 130304812884133)) (node (lf 7986667543) (lf 9002749780780306956310) (lf 7986667543) (lf 7986667543)) (lf 1117028513516011702)) (node (node (lf 87420906365063) (lf 16913031292) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 9298167936022699835476) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 1044926379994841126) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 12282159239) (lf 7084360459103108497438) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 137999849816102) (lf 12953559213) (lf 12953559213)) (lf 13282160193960349040680) (lf 3359035)) (node (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277897) (lf 17180983304) (lf 13356277897) (lf 13356277897)) (lf 1657386792662138960) (lf 3309943)))) (node (node (node (node (lf 548883) (lf 1008913528579162128) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 9297978762848117375020) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040648847) (lf 9529917454) (lf 16040648847) (lf 16040648847)) (lf 2007157)) (node (node (lf 1188972292462395396) (lf 12215148598) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 855780147877691534) (lf 9298167918430513791028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 189124053827670) (lf 1044917583902015510) (lf 189124053827670) (lf 189124053827670)) (lf 136905708437736)) (node (node (lf 79724190736521) (lf 7822230214356251344912) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136297) (lf 9298276037806919712880) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 13288210502) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 16846274670) (lf 1581121) (lf 1581121)) (lf 7315742795) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 10940039198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 123156845821996) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295916691) (lf 6125057704176870785044) (lf 14295916691) (lf 14295916691)) (lf 139104933028053)) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967398977690) (lf 17181212708) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 9445872513900345131228)) (node (node (lf 3556941843) (lf 8855391997673941401616) (lf 3556941843) (lf 3556941843)) (node (lf 1564861) (lf 10403037198) (lf 1564861) (lf 1564861)) (node (lf 16443547845) (lf 17181769832) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 123158188507280) (lf 9297933724652820332584) (lf 123158188507280) (lf 123158188507280)) (node (lf 1728707) (lf 140750642700356) (lf 1728707) (lf 1728707)) (lf 16175177957) (lf 3359067))) (node (node (node (lf 11074117765) (lf 864785697394393132) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 8265096203806836424750) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 134150351650836) (lf 121510330671253) (lf 121510330671253)) (lf 66528440148023)) (node (node (lf 11611021453) (lf 15033172035) (lf 11611021453) (lf 11611021453)) (node (lf 134702322458773) (lf 9298167925027583557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338079) (lf 9076843009546522525732) (lf 6510338079) (lf 6510338079)) (lf 1157563659344150720)) (node (node (lf 47830836371475) (lf 9297915704756752678942) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 1130538756467507222) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 140753863868472) (lf 16577798375) (lf 16577798375)) (lf 3162419)) (node (node (lf 95119098552453) (lf 9298023796645367906344) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468229558381068294) (lf 8707601867903835865096) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 132507192058031) (lf 3309929))) (node (node (node (lf 79187223900077411688054791) (lf 864790095440904244) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1062944631225090188) (lf 138550143057966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116164759) (lf 747680006884605974) (lf 135804116164759) (lf 135804116164759)) (lf 2039929)) (node (node (lf 11745239183) (lf 7822131135164449013776) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 9298276022413756923988) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 8781695105466144456742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 118209782145171) (lf 9150395795362336374814) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 1044926383417786406) (lf 16980091053) (lf 16980091053)) (lf 136905372803303) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13289160840) (lf 78074720927756) (lf 13289160840) (lf 13289160840)) (lf 141303419347177) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 9150449846254446313516) (lf 57727112241161) (lf 57727112241161)) (node (lf 15973531790) (lf 135249460641806) (lf 15973531790) (lf 15973531790)) (lf 68727597867061)) (node (node (lf 11342520455) (lf 1008911880586788928) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664227982) (lf 9298276004821570879540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778323) (lf 7305658340891777351716) (lf 778323) (lf 778323)) (lf 2072827)) (node (node (lf 79724123619464) (lf 9297969740255699828752) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524816023593) (lf 747682759421771784) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 1288081174635470862) (lf 9150593953745941037086) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 16510050422) (lf 175926223028284) (lf 175926223028284)) (lf 1126030764565946538) (lf 3162443))) (node (node (node (lf 4630585349) (lf 783718705078321192) (lf 4630585349) (lf 4630585349)) (node (lf 127554691563656) (lf 136350985551916) (lf 127554691563656) (lf 127554691563656)) (node (lf 8929188018558074372242) (lf 7305649324896429572116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905641074869)) (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 138550679928886) (lf 64325255864357) (lf 64325255864357)) (node (lf 794717) (lf 1062939679261130788) (lf 794717) (lf 794717)) (lf 9335178535360133824700)) (node (node (lf 5704687637) (lf 9150593946049359642640) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 10403086356) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 17181884534) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 352291) (lf 7084360464600666636328) (lf 352291) (lf 352291)) (node (lf 1459221259480481796) (lf 1130533264412213352) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177901) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1135001672419213347) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 8855401021365870575662) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098999269653364884) (lf 8560181044298291658772) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775538359)) (node (node (lf 17043571204107) (lf 16107044931) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098977826827436180) (lf 9298276011418640646208) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827031) (lf 108862791794726) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 10256777031044682629126) (lf 7895981169550786134046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 16845668388) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 1099005860212703312) (lf 16040911047) (lf 16040911047)) (lf 3424565)) (node (node (lf 99517413499013) (lf 9150539916047970631720) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892551) (lf 1153012773199069192) (lf 1892551) (lf 1892551)) (lf 1080995317913796782) (lf 3162479))) (node (node (node (lf 13355786375) (lf 1116991674574110772) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 107762206408726) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440295481)) (node (node (lf 96217938911367) (lf 6641584550441164013584) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 9150666042126304673878) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876163) (lf 13288128568) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 1237141) (lf 9150404802561591132190) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 2056248) (lf 4362592303) (lf 4362592303)) (lf 136904835915945) (lf 3473729)) (node (node (lf 100616656707719) (lf 8264925065921484406828) (lf 100616656707719) (lf 100616656707719)) (node (lf 15570862216) (lf 9395699724) (lf 15570862216) (lf 15570862216)) (lf 140753663541484) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 8265096202707324796972) (lf 57728185999369) (lf 57728185999369)) (node (lf 184725470445649) (lf 140747018272782) (lf 184725470445649) (lf 184725470445649)) (lf 112434528969722038816768052)) (node (node (lf 9731907717) (lf 1135012670153392192) (lf 9731907717) (lf 9731907717)) (node (lf 92487031301390908245950482) (lf 8265006136212335362102) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 107763145932836) (lf 1810643) (lf 1810643)) (lf 14020088513050675216444)) (node (node (lf 10134659219) (lf 7822284257551779889168) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 137997836550152) (lf 499763) (lf 499763)) (node (lf 6778560549) (lf 15972810832) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 9298239963929923944478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 2097403) (lf 17248559293) (lf 17248559293)) (lf 13429734148749317144620) (lf 3260753))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 5704818709) (lf 7305658332095684329492) (lf 5704818709) (lf 5704818709)) (lf 134705544077493)) (node (node (lf 3020038157) (lf 14362001475) (lf 3020038157) (lf 3020038157)) (node (lf 93091568025198314593337380) (lf 9150539929242110165056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101305045) (lf 8560172045895129923620) (lf 15101305045) (lf 15101305045)) (lf 141304224686305)) (node (node (lf 117110136283283) (lf 9298275985030361579536) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 1130493676490096662) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 127550328799288) (lf 7047274535) (lf 7047274535)) (lf 3408169)) (node (node (lf 1400995) (lf 9297969753449839362088) (lf 1400995) (lf 1400995)) (node (lf 1613957) (lf 5534653800828964536328) (lf 1613957) (lf 1613957)) (lf 16980484269) (lf 3514795))) (node (node (node (lf 2617319431) (lf 954870335063883822) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 8855446057362144362542) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151127) (lf 90170020102166) (lf 5839151127) (lf 5839151127)) (lf 135805995245751)) (node (node (lf 9961448974183116652550) (lf 16643981379) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 9150548947436481200212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348688) (lf 135251071254566) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 14429642899) (lf 7822203200455068467230) (lf 14429642899) (lf 14429642899)) (node (lf 499757) (lf 1130538757407031332) (lf 499757) (lf 499757)) (lf 15503777959) (lf 3211577)) (node (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 129751499767816) (lf 15503909063) (lf 15503909063)) (lf 62129856913489) (lf 3482023))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 105565196386356) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1108007568553853078) (lf 129752439291926) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131065)) (node (node (lf 6420178585566483398790) (lf 6641602564839673528336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220161174) (lf 136353804124246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 15972810808) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 10067542152) (lf 8855301933377975222302) (lf 10067542152) (lf 10067542152)) (node (lf 4228243487) (lf 16845946950) (lf 4228243487) (lf 4228243487)) (lf 15638241449) (lf 3178821)) (node (node (lf 127005338427527) (lf 7822230229749414133804) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906414733) (lf 134149814779916) (lf 15906414733) (lf 15906414733)) (lf 7852679219) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 819744752043212816) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137633420) (lf 90169483231246) (lf 129757137633420) (lf 129757137633420)) (lf 16577880243)) (node (node (lf 22541129293831) (lf 1080963977066709046) (lf 22541129293831) (lf 22541129293831)) (node (lf 105015105872015) (lf 9150548929844295155764) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120967253) (lf 1044917583901818902) (lf 8120967253) (lf 8120967253)) (lf 141303956283625)) (node (node (lf 44531361882121) (lf 7822203192758487072784) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 9298276029010826690656) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 13153992772) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 156136825651220) (lf 8855392005370522796062) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292319) (lf 15838961772) (lf 12819292319) (lf 12819292319)) (lf 9150666052579048063144) (lf 3342661))) (node (node (node (lf 1597579) (lf 1008913529518686238) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 117659287601196) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151123) (lf 6124994653782087483412) (lf 5839151123) (lf 5839151123)) (lf 139104664576181)) (node (node (lf 1384585) (lf 13087801408) (lf 1384585) (lf 1384585)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 130852890460196) (lf 1826971) (lf 1826971)) (lf 141304224719037)) (node (node (lf 14161436819) (lf 105562780467216) (lf 14161436819) (lf 14161436819)) (node (lf 1007679) (lf 85221546852364) (lf 1007679) (lf 1007679)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 1581201) (lf 7822194198753371848744) (lf 1581201) (lf 1581201)) (node (lf 680003) (lf 127553751547960) (lf 680003) (lf 680003)) (lf 139104127639725) (lf 3277145))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 9298023799943902789678) (lf 15771984011) (lf 15771984011)) (node (lf 117112149942421) (lf 108861583835156) (lf 117112149942421) (lf 117112149942421)) (lf 9298262528114529304756)) (node (node (lf 11610988683) (lf 1135030264486920288) (lf 11610988683) (lf 11610988683)) (node (lf 134702322573477) (lf 9298122889031309770816) (lf 134702322573477) (lf 134702322573477)) (node (lf 2072797) (lf 8560181053094384680996) (lf 2072797) (lf 2072797)) (lf 141303419248833)) (node (node (lf 954862087049461892) (lf 8264898036627138740254) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 137998776074262) (lf 2056363) (lf 2056363)) (node (lf 7986798631) (lf 1099008059235991608) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 88255274378863047984037892) (lf 8265006128515753967656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 6124994647185017716744) (lf 56630687883271) (lf 56630687883271)) (lf 16175194347) (lf 3211625))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 131953073193006) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 91269531746326) (lf 65426780905495) (lf 65426780905495)) (lf 9150697582724241866934)) (node (node (lf 96216999387271) (lf 6198817656675055681552) (lf 96216999387271) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 123159530176596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 1062940778772758566) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 14429642887) (lf 7822230222052832739358) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 882796796832153638) (lf 16980123837) (lf 16980123837)) (lf 13282196222757368004648) (lf 3391803)) (node (node (lf 56628540153895) (lf 9298239969427482083368) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995657) (lf 1062924286098341896) (lf 15637995657) (lf 15637995657)) (lf 132507192107241) (lf 3342711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845455) (lf 9530114062) (lf 16040845455) (lf 16040845455)) (lf 68727329415253)) (node (node (lf 1188972292932182022) (lf 12214362166) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1071961176664260774) (lf 123157382692916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 189124053827668) (lf 9003056025554968707094) (lf 189124053827668) (lf 189124053827668)) (lf 140754200477928)) (node (node (lf 9731956877) (lf 8264952072126085890064) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542185) (lf 136355548954736) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 127556637229126) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 1288063580368977934) (lf 9150548917749667250206) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 16375832692) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 3260743))) (node (node (node (lf 872488965) (lf 10603749406) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 9150666019036560490540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 90169885884436) (lf 16309215443) (lf 16309215443)) (lf 139104933028021)) (node (node (lf 11476770955) (lf 1117009266760155220) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 131953610063926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 882795691481956388) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 5704425491) (lf 9298113855443775946768) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 85221681070094) (lf 1548467) (lf 1548467)) (node (lf 16443547813) (lf 130857722298476) (lf 16443547813) (lf 16443547813)) (lf 3260709)) (node (node (lf 1335331) (lf 94569274638376) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (lf 132507057823917) (lf 3391835))) (node (node (node (lf 13221601413) (lf 954857689941966892) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 9150539919346505515054) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 17181081620) (lf 134704470204565) (lf 134704470204565)) (lf 13798705064518622167126)) (node (node (lf 11610988677) (lf 15033983072) (lf 11610988677) (lf 11610988677)) (node (lf 846776247694688404) (lf 123158187999296) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376054815) (lf 1153049058962374692) (lf 6376054815) (lf 6376054815)) (lf 1157563658807279808)) (node (node (lf 47830836371463) (lf 92369580261406) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575925) (lf 747687708499165220) (lf 4362575925) (lf 4362575925)) (node (lf 15638257863) (lf 140753998102584) (lf 15638257863) (lf 15638257863)) (lf 3277107)) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 91268592222216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 3178861))) (node (node (node (lf 9597689991) (lf 954862087988478004) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 7896026217641687826484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804653068487) (lf 8560036930209727168534) (lf 135804653068487) (lf 135804653068487)) (lf 8121147509)) (node (node (lf 96217938911371) (lf 9150296708473952649232) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 136353669906516) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 9003056034351061729318) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 100615985488007) (lf 9297969747952281223198) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 1130538757541249062) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16175145191) (lf 3375425)) (node (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556637982856) (lf 81373255860236) (lf 127556637982856) (lf 127556637982856)) (lf 1153054011731837160) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 9298023798844391161900) (lf 31338833158153) (lf 31338833158153)) (node (lf 15973728398) (lf 17181032462) (lf 15973728398) (lf 15973728398)) (lf 66528305913909)) (node (node (lf 1122439) (lf 1008913531800387648) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 136351522422836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1007711) (lf 8707610890496253411364) (lf 1007711) (lf 1007711)) (lf 2056435)) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750364200) (lf 10402988040) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852630117) (lf 17181491270) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 10671546511) (lf 9298167906335885885470) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 16509788278) (lf 175926223028280) (lf 175926223028280)) (lf 1941613) (lf 3244363))) (node (node (node (lf 1409392645) (lf 810740302842593320) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 8560027921910960783380) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 1140957195) (lf 14228676692) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864341) (lf 7896161332227578953792) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369941) (lf 1098968476816965668) (lf 8389369941) (lf 8389369941)) (lf 141304224751857)) (node (node (lf 10182981059645083369476) (lf 9298167898639304491024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 16845537300) (lf 1564851) (lf 1564851)) (node (lf 7449944167) (lf 891820483057057848) (lf 7449944167) (lf 7449944167)) (lf 3260711)) (node (node (lf 417827) (lf 7822230227550390878248) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 140754334580840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980484325) (lf 3375457))) (node (node (node (lf 1105927) (lf 1135001675037114412) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 9150548926545760272430) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098995421161226388) (lf 9002902902068126203924) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775440087)) (node (node (lf 17043571204103) (lf 16107724912) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857884217955877012) (lf 136352327729216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038111) (lf 11140726822) (lf 14967038111) (lf 14967038111)) (lf 3187075)) (node (node (lf 10256777044238822162438) (lf 8264916051025648255006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 137999715598372) (lf 4094074925) (lf 4094074925)) (node (lf 16040911015) (lf 1108013059601662032) (lf 16040911015) (lf 16040911015)) (lf 3506485)) (node (node (lf 125906229502117) (lf 9298113868637915480104) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630343) (lf 9127264264) (lf 1630343) (lf 1630343)) (lf 1974385) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1135006073083625524) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 8265006135112823734324) (lf 61026049810447) (lf 61026049810447)) (node (lf 999917328870719638) (lf 108861718052886) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147449)) (node (node (lf 10671480967) (lf 9150341744470226436112) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 9298239994716249522262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 655416) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 10134659209) (lf 100066161770526) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 13154607172) (lf 4362592287) (lf 4362592287)) (lf 15638257833) (lf 3506497)) (node (node (lf 127005875314855) (lf 9297942734051098345516) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486246156182241290) (lf 9395896332) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 140753663541480) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 756694358199435294) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 8855392013067104190508) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184724396580880) (lf 1153049057485979662) (lf 184724396580880) (lf 184724396580880)) (lf 139104933028083)) (node (node (lf 11342520453) (lf 1135014321366990912) (lf 11342520453) (lf 11342520453)) (node (lf 12282405043) (lf 9150449851752004452406) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 108862657576996) (lf 2056413) (lf 2056413)) (lf 14020088513050138345532)) (node (node (lf 12013707411) (lf 8265006115321614434320) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 1044920334828765192) (lf 499755) (lf 499755)) (node (lf 15906709733) (lf 16375513168) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 1302673) (lf 131951999451166) (lf 1302673) (lf 1302673)) (node (lf 140750441922748) (lf 107762541953080) (lf 140750441922748) (lf 140750441922748)) (lf 139104396091627) (lf 3293521))) (node (node (node (lf 4630683653) (lf 1080956280485314600) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 7896026214343152943150) (lf 11611234443) (lf 11611234443)) (node (lf 7852433429) (lf 8560036929110215540756) (lf 7852433429) (lf 7852433429)) (lf 9298276040563618513108)) (node (node (lf 3020005381) (lf 14362894422) (lf 3020005381) (lf 3020005381)) (node (lf 93091568025198314593337364) (lf 9298113881832055013440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843421) (lf 8781532974780047196196) (lf 1843421) (lf 1843421)) (lf 141304224686273)) (node (node (lf 12147925125) (lf 136349106503696) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 1130494776001740822) (lf 1466539) (lf 1466539)) (node (lf 7986864231) (lf 134148203872312) (lf 7986864231) (lf 7986864231)) (lf 3457321)) (node (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 76974940848136) (lf 14295801989) (lf 14295801989)) (lf 9298240007368016167084) (lf 3539297))) (node (node (node (lf 4764803079) (lf 1080971124630487086) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 9150593962542034059310) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376054807) (lf 7231862349700968775702) (lf 6376054807) (lf 6376054807)) (lf 135805189939383)) (node (node (lf 87420906365067) (lf 16644595832) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 117661971955796) (lf 65424767508519) (lf 65424767508519)) (node (lf 17248821471) (lf 17181229094) (lf 17248821471) (lf 17248821471)) (lf 3260675)) (node (node (lf 10671546503) (lf 9150368773764572102686) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 11141341222) (lf 8389107757) (lf 8389107757)) (lf 1908841) (lf 3227961)) (node (node (lf 8412526037914533249156) (lf 8855446054063609479208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 130851011411976) (lf 14430036103) (lf 14430036103)) (lf 62129722695761) (lf 3195253))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 7896161325630509187124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 130851950936086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121032761)) (node (node (lf 1187857) (lf 9150359758868735950864) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 138552827412566) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 16375513144) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 1302683) (lf 9150449838557864919070) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1269840) (lf 12953575607) (lf 12953575607)) (lf 16712081641) (lf 3195205)) (node (node (lf 6715398561535624495238) (lf 8264952087519248678956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15839494340) (lf 135249326424076) (lf 15839494340) (lf 15839494340)) (lf 16577896691) (lf 94568939282476))))) (node (node (node (node (node (lf 286727) (lf 864780748316999696) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 16040845511) (lf 91268994875406) (lf 16040845511) (lf 16040845511)) (lf 16309182643)) (node (node (lf 1188959098322862084) (lf 1116992774085738550) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131404458746023) (lf 117659824472116) (lf 131404458746023) (lf 131404458746023)) (node (lf 189122443133012) (lf 8560181045397803286550) (lf 189122443133012) (lf 189122443133012)) (lf 1153058410315284712)) (node (node (lf 1224988445433233416) (lf 9150368766067990708240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 136354475212896) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 127556503011396) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 156136825651212) (lf 9150539910550412492830) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819226783) (lf 16846258284) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 3162439))) (node (node (node (lf 1335443) (lf 1080971123556745246) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 9150593961442522431532) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 82473304375316) (lf 14430150867) (lf 14430150867)) (lf 134706483601589)) (node (node (lf 1138699) (lf 963886879429279828) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 9150593966940080570422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 134151425392676) (lf 2056403) (lf 2056403)) (lf 141304224653533)) (node (node (lf 7748434236364146507923) (lf 7896161305839299887120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 1130537656284774412) (lf 417835) (lf 417835)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 1843345) (lf 8264916056523206393896) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 138005219033144) (lf 1614019) (lf 1614019)) (lf 15906726061) (lf 3293529))) (node (node (node (lf 13221568645) (lf 810742501865848876) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704470319253) (lf 9932767252) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040562678857908)) (node (node (lf 95117487743109) (lf 15033172003) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 9002902910864219226148) (lf 1826911) (lf 1826911)) (lf 1157563659344281824)) (node (node (lf 1237015) (lf 8855193846986918133790) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 1130512368188047382) (lf 2056347) (lf 2056347)) (node (lf 6912794663) (lf 140753326932024) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 88255274414891845003001860) (lf 8855301938875533361192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1468229559387742274) (lf 7305586267904576503816) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 132507192090799) (lf 3228009))) (node (node (node (lf 4764917767) (lf 13087653934) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 9298276001523035996206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164807) (lf 747680005273993238) (lf 135804116164807) (lf 135804116164807)) (lf 1117028512710705334)) (node (node (lf 9731956871) (lf 6641539514444890226704) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 9150666041026793046100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843843) (lf 140748628885542) (lf 843843) (lf 843843)) (lf 3482023)) (node (node (lf 14429905047) (lf 7896017198347805163550) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 891803996086911014) (lf 12685058221) (lf 12685058221)) (lf 13282196226605860044840) (lf 3473723)) (node (node (lf 56628003266567) (lf 131952670539816) (lf 56628003266567) (lf 56628003266567)) (node (lf 15637979273) (lf 140746615619592) (lf 15637979273) (lf 15637979273)) (lf 141303419363565) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 1116982327450206224) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 7896071249239915102252) (lf 31338833174537) (lf 31338833174537)) (node (lf 15973728454) (lf 127552879132686) (lf 15973728454) (lf 15973728454)) (lf 68727329415221)) (node (node (lf 1188972292932182020) (lf 13087719478) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1071952929991475342) (lf 9150666023434607001652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778333) (lf 9076843001849941131286) (lf 778333) (lf 778333)) (lf 140754200461544)) (node (node (lf 9731956873) (lf 8855247882485865283600) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 129755660517446) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 1288081172555022350) (lf 9298122870339612098590) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 16375570548) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726059) (lf 3293511))) (node (node (node (lf 1409359877) (lf 13087522846) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 131952938975276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 738671706507608084) (lf 14430134419) (lf 14430134419)) (lf 136905641205973)) (node (node (lf 11476787339) (lf 1135023662652096547) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 9298276005921082507318) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 891802890870915108) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345000124)) (node (node (lf 3556941829) (lf 116557896908816) (lf 3556941829) (lf 3556941829)) (node (lf 1548459) (lf 1098963530759962638) (lf 1548459) (lf 1548459)) (node (lf 15369543845) (lf 17181802604) (lf 15369543845) (lf 15369543845)) (lf 3309861)) (node (node (lf 303139) (lf 8264925063722461151272) (lf 303139) (lf 303139)) (node (lf 1459221260487139394) (lf 1130538759688732742) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16980517101) (lf 3490139))) (node (node (node (lf 11074183301) (lf 1116987273641295907) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 9298113871936450363438) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 891794094777892884) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 113038991888536552793096246)) (node (node (lf 774698310208405636) (lf 1135039060579942512) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574692) (lf 9150666030031676768320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101321431) (lf 11140530214) (lf 15101321431) (lf 15101321431)) (lf 1157561459784024256)) (node (node (lf 47832447049751) (lf 7084324430306089467934) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1130494776941264932) (lf 4362575917) (lf 4362575917)) (node (lf 15638257831) (lf 9003056051943247773766) (lf 15638257831) (lf 15638257831)) (lf 3375413)) (node (node (lf 99517145063557) (lf 8265096200508301541416) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7305658325498614562824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040943791) (lf 3260781))) (node (node (node (lf 10134560903) (lf 1008913530995081268) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 8264961099116549947444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976533143) (lf 8707610882799672016918) (lf 122609976533143) (lf 122609976533143)) (lf 66528440393785)) (node (node (lf 10671480971) (lf 9297870661063897497616) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418967) (lf 138552693194836) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925349) (lf 1153049059096592422) (lf 1925349) (lf 1925349)) (lf 3490055)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1269816) (lf 1564735) (lf 1564735)) (lf 132506789404841) (lf 3408193)) (node (node (lf 96218610196615) (lf 6641611587432091074604) (lf 96218610196615) (lf 96218610196615)) (node (lf 127556637982856) (lf 90169349013516) (lf 127556637982856) (lf 127556637982856)) (lf 1153054011731837160) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 130856783495310) (lf 1098956382189060110) (lf 130856783495310) (lf 130856783495310)) (lf 68727329300533)) (node (node (lf 9731907717) (lf 1080969474624847936) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 12765696389844770111562) (lf 1153012775078117412) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2056427)) (node (node (lf 1543675923) (lf 8855256889685120040976) (lf 1543675923) (lf 1543675923)) (node (lf 11511308769138242404392) (lf 16845438984) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852564549) (lf 15570108496) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 14966579351) (lf 123155906297886) (lf 14966579351) (lf 14966579351)) (node (lf 175926223011896) (lf 16846340214) (lf 175926223011896) (lf 175926223011896)) (lf 68727060930667) (lf 3178833))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 8264952088618760306734) (lf 3154485291) (lf 3154485291)) (node (lf 7852499029) (lf 9076536755975767752724) (lf 7852499029) (lf 7852499029)) (lf 139104664461493)) (node (node (lf 3020005387) (lf 1117010363385823267) (lf 3020005387) (lf 3020005387)) (node (lf 64324987297813) (lf 8265096213702441074752) (lf 64324987297813) (lf 64324987297813)) (node (lf 761941) (lf 1107975676205924388) (lf 761941) (lf 761941)) (lf 141304224751841)) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 85222083723284) (lf 1564843) (lf 1564843)) (node (lf 7986815079) (lf 1044943972181000248) (lf 7986815079) (lf 7986815079)) (lf 3309863)) (node (node (lf 1351843) (lf 8264952085320225423400) (lf 1351843) (lf 1351843)) (node (lf 1745093) (lf 140754334679156) (lf 1745093) (lf 1745093)) (lf 139104127590573) (lf 3408225))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 9298122879135705120814) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1098999269653250196) (lf 9003056024455457079316) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905775440055)) (node (node (lf 25840603766799) (lf 1135043456478969976) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319459988) (lf 138551351017536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975)) (lf 3195139)) (node (node (lf 10671546515) (lf 9150359766565317345310) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 1130512369127571492) (lf 499765) (lf 499765)) (node (lf 16577781959) (lf 9076897090125446414440) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 9127460872) (lf 15503909063) (lf 15503909063)) (lf 62129856946281) (lf 3342703))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 10066984982) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131113)) (node (node (lf 11745222791) (lf 9297915697060171284496) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 131955757547606) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925351) (lf 15570108472) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 1237129) (lf 7822284265248361283614) (lf 1237129) (lf 1237129)) (node (lf 4228309039) (lf 16845930564) (lf 4228309039) (lf 4228309039)) (lf 16175145189) (lf 3522881)) (node (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 127552744914956) (lf 15906611397) (lf 15906611397)) (lf 140753663525096) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 810737553727979550) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 116559775957036) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756624) (lf 9076897040647423164430) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 136905641320661)) (node (node (lf 1122437) (lf 12885426211) (lf 1122437) (lf 1122437)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 11006509092) (lf 1810587) (lf 1810587)) (lf 114852565098911132447113276)) (node (node (lf 14161191059) (lf 8855301925681393827856) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 1130538755527983112) (lf 1007677) (lf 1007677)) (node (lf 16443580645) (lf 16509747280) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 1581215) (lf 9298275992726942973982) (lf 1581215) (lf 1581215)) (node (lf 565315) (lf 138001863180344) (lf 565315) (lf 565315)) (lf 16175177963) (lf 3424597))) (node (node (node (lf 4630814725) (lf 1116985077504344104) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 8264961095818015064110) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 9002758786880050085908) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618513076)) (node (node (lf 9887652990688889487364) (lf 1080987068958376032) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 116561118134336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16980386013) (lf 9002893903664964468772) (lf 16980386013) (lf 16980386013)) (lf 141304224555201)) (node (node (lf 14295408773) (lf 138548129792016) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 10403102742) (lf 1466523) (lf 1466523)) (node (lf 7449927751) (lf 1099005860212703288) (lf 7449927751) (lf 7449927751)) (lf 3375405)) (node (node (lf 1351717) (lf 8264961092519480180776) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 9076428662987640897544) (lf 15369674949) (lf 15369674949)) (lf 1957999) (lf 3162467))) (node (node (node (lf 1543626759) (lf 1135002771930857507) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125901) (lf 9298167915131978907694) (lf 130303739125901) (lf 130303739125901)) (node (lf 7986667591) (lf 8560027923010472411158) (lf 7986667591) (lf 7986667591)) (lf 1117028513516142806)) (node (node (lf 96216999387275) (lf 16912769148) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 8855446078252865290324) (lf 65424767508503) (lf 65424767508503)) (node (lf 17248821469) (lf 891803990382542886) (lf 17248821469) (lf 17248821469)) (lf 3285391)) (node (node (lf 12282224791) (lf 9297942726354516951070) (lf 12282224791) (lf 12282224791)) (node (lf 1024061) (lf 16845684774) (lf 1024061) (lf 1024061)) (lf 66528037642281) (lf 3277113)) (node (node (lf 8412526040113556504708) (lf 9150593959243499175976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 134149546344456) (lf 15503777927) (lf 15503777927)) (lf 1657386792662171752) (lf 3309941))) (node (node (node (lf 13356032135) (lf 864791194952532022) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 8265096207105371308084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 134150485868566) (lf 6510272597) (lf 6510272597)) (lf 141303956300021)) (node (node (lf 9346855575561) (lf 9297933711458680799248) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 9150666047623862812768) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 16509747256) (lf 1990891) (lf 1990891)) (lf 3162383)) (node (node (lf 1269907) (lf 9298023791147809767454) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 2056272) (lf 12953575599) (lf 12953575599)) (lf 136905372803241) (lf 3227973)) (node (node (lf 8486322024707362447522) (lf 8855247897879028072492) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14765555852) (lf 17181016076) (lf 14765555852) (lf 14765555852)) (lf 16443662547) (lf 756694357259911184))))))
set_option maxRecDepth 524288 in
private def p30612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe453c835d13f12fe61a9834d069e280a0ebc1b70096075a323cbf717ea176c5fc46418c8e13c432047438fb61d0a722c5390ac9390e11b827c9c8314bc0ef4445888a12aa71fc0ab019d38f62fe863e840b0e141c382049aa70e0c17b4d3d8a0e00aa69dcd3d1aa634ea71dc4ed1c7313bc2e94d3b9a7a34ea6a9c67b1aa534f633e86771a79346e2fe8d909a3302ac07d46678d261b2a331c66309f2199a2ebcd191a36175c68b4e37837238d62ac82049c670dfc6eb47598fce1d626f7c4290c111f763f587dc9bd337a46f74e31837608f40154e1980ba3862717c2dd03d538b600e85089c57151c1e5c3a10795352633b867d1a9138a614e83489c4f06e42aa85089c4b1ccc3784e2389a21042710c06d1c05387e3f586f29c3b1ccc3e1479d8f661e7270dce0f0f2d38661d083cb01121e1e3c387e90de1385e11d828a8f3f1f9c3cf4e158a121a5430184aa9c2715242c2438f86e60e3a708c35107210ece1cf83b2878f0e841e34e0f8fd21e1a706c49f07fd07160d781c49c131a547044e0b873e14441d94e098bfe12aa703c2b10a2600ec0e34e058a221592701c23b015e03ea700c6390d5d37fe0b084d5033537f626083b707fd37ee2be85f68a7b0dcc29e4df98c6a188c2844df786a612c426487b989b60e4c3dc87bb0ee937ce34984c30c561aca36cc43d03091ac626286b08daf003436c86d69bcf00240008de69b8311c46e04def99ee19d46944de98cfa19c467f4ddd8a260712002c005020a37ca6e5c6a11b690016082805d000a342a224c443089212aa6e3c4d90355370617a8de89b4702bc14080fa8ebf0a941a447318982100a36fc6330d15170614e82f8800b00146f7453d86a60e4a003c72b0eb500160dc8731020a021402b8c0d000a34142e082f505e20bac68f8cf516fa2dfc1d4805502e6059c0ac8c470cea102c20483e11a36345c29e8007193e14bc0298df1015e0d243d28da30baa17c42b382630f92077c36f82a90ebe0c526d1cb7d16fe34841cd86cd0d92137c34584ab0bfe368a3d2c36906d6077a2e0c105000a341402b8c0d0ab606e4042808300aa3734101828907c233d468d827316fa2dfc1d485c11a2d1b5636f87a509110016082855b03721cc4042808300aa00146e6820105ea347c67a83ad02e6311c33a83f31b963772002c10500ae30340ca8b7d16fe06e4398808501fa020c14082851b8e0bd40f682eb19ea347c1a483ad02e6311c21d867507e6372c64f8523000a0aa40ec8363035613646e04005800a000436a83149b97146c004800108760ac41da8dcb062937d63ea875e8e6304143988df380b231da398c10500ba1cc46854df1874e06dc029802a9813109c2554707858a0b241a440078562001a36ac1350e0e1d6a003c007000214d433e85130da91cc616c810501fa016c02b80550e623734604819501f600841e881708e631cc46f7c10500b633523efc4c109551cc63988105010a015c0418c0d1a0a1f7c1f08d169b5736ac09a47078fd61c1a3efc2891a362df45bf8cf505b201540dc855b040609cc1d4855d0b8319f429a823300a61024078802b024612ac1fb85c11a311f4e1b081aa8dc71b8c3ef46d58aca071c39587c48b8314342eb85890aca1f0c36a87d30b8137b63d1872b8fd61caa6f4c5fd0cc9047608e83488e630b646f446e58dca1cc2058c181016137ae07e81aa9bd3041402c8c771b8f0414042817300b6017402b8055001200140008c0d1a1633546238cf5081606e42ad843b1a36080c6f48d170446327c28d82b11b8e0ed26f4c0090002144429a867d0aca36941da4de7891236b41da4de58f92378e3ea87a49b6f0ad4540471f9b6e1c7a6f0c5530ab60a326efc1cb0055374e6e9871e9bbb088c64f46ed8e3e1bb43da84da9bb715641014dd9837208126ebc23b0521375607c82909ba71fec3da4dd1827204fc0154dcf898211426dccdb909b537360dc855b0409372e3be87eb0eb5372625e83fe9b8f04d43c087098faa1c226e2c5fd0c7936ae6d587069b871a4c3584dc1801200042468dad076136fe3f5877c9b7b156c1014dbb8e2a1eda3a0c7f10e8136e63f787b69b6f1fec3f6472f8f061ecc3974db5898a10126d9c3631b1936c62c183f29b5f12246d6c77d1b571fac3d14da98ea61f9c38b4da78b061a326d2c77d0fd61f126d1c4430865368630983590d35367e2c685bc9b3b1d4c3f387f29b3708ec1464d99847616e40e682689b2f13b43304d958dd21fda6c9c0b30b2a36326c8c5510cc11f660a183c108ad1b9e37387d89aef0d6c6bb4d8986ae36226c7c1bb037a0d226c6c23b04d9362e349836b0b761aca3bbc6910eed362634884b90c261a6a6c3c76f0e2b1fc438a4d859ade0e3a6c1c1c906ce099a6c0c76f0ea31fc43a84d7f875612aa6bec0cd03a609ba6bdc1290c16114a6bcc59904ad35de25c85990d3935d614e8d7384760d9c1a44d71897206126b7c7ef0edd1dde25c869a8e671fa439946eb8dd61dda3dfc6d50f7e13aa3a4c7db0e911d163fd87449adb046c0154d6b884e114a3f7c7f10fdd35a61ba83931acf064c6b2c76d1ac71fec38f47278f761c9a6b0c36704d1357e1b98d5d86a20e4c05d87038eea061c374c6e90e35042605d818702120e5e38a87f10e050e561cb83190729356e25983510309356626583750321) (ReplayFast.packedGroup 6 0x17942c24cc18a3a1612493cc9f1982120c24289270fc21fc422841538a8e0e8403081b1022e00f436b80d302a5330e3fd866b0cfa19dc6578cb50aae3a1a244c43b091133067158e1b083932ee28f854b0d021612656cde30f1930c6731845f1861317638a8d5a986f14342ee856098631e346f1848a8f0701943c1477d8ed21c4a387c77d1d5507ae0f58cbb1996317c7598c3505c63a0a0f5c53b0e1e14443e081eb18460b8c61b470f98ba330461882e308c61c3a332c53b195a1f0c39981790a7619943c18c5d0f82308a65fc6031d5132f62ed8ca51952329c6178caa995b15942b3850f0a22176c65f8cbd198630be2fe867f1d511996658853b195a30bc7288eab0f82155c3bd866b0cee1ccc65a8e990bfa0b643324eb9897a0ff275bc13b024d3ad628786790ac900e601c8e0a9af335e464c4eb388c6332a758c46319513a8626b8385033515a62b480da9cdb00f472a4e5f8f1a0b5c7394d7985b635e2728ccad185e32c43fd87c09c8b152c3408e869c0306e42aa820300560a8c09347e98fd232622b4c7010db5159e2b484e30acd377662d846107921e3416b8e73185932de29384028ff71fec65b867119611eee33987ba9b7b04045f74da18a22158a6bcce2b1cbe39926bbc68f0bfa1a323fdc6750cfa332a3f8c4a108211fa6650821119211f9e2aa82008fc3126420847db8e1200323ecc4b30db11f566bf8ea082a7019c0a947bb8a7636f2084c35b0211112e2a8844a879b01a41e647b386ba35e23d8c3a71ca11ebe1d08e448f5b06bc6ee47ab8d2638023d3c4c10fb11a7e348869e838706bc0e141c7835e071a1d7c39f075d0ec61cf83b083d306c40f447998d2235da3bcc6911b411a6e348869a879f0e841e7469d8d221a723b5c67f1cd91ca63bc87288e3b1de438e47678f761d9a035c7bb00d51bee3b586fa8dc31ecc37047958f661e9a3c7c7b30f1d1cf63ed873c8ea71f9c3a947658fe21d92377c7f10ddd1da63fd87688eaf1fec3ab46dd8faa1b721fac7e107e91e4e3f087988e9b1fa43a6429b8fd20a6a369c7e90da5125e3d884968ed31eac24b47678f5e125a3b2c7ad092d0fd63ca83f48e9b1e4c1fa43298ed20ca23a5c76706511bbe3b2832885371d2c14d46dd8e9a0a6a035c6ef00d5003636e800c8db71b6c00646d38da60032370c6e10019395e35085251cad3abe27f85bc9ccb01a4732420583720812720c1b71c8137be34a8dee9c5701a47154dff82fa37fa358c6930d61381e10b8e068f4b06dc3d24da380ee368a093c17f024d182634a8608848f06ec1234201837208020ffc1b903fd077e0db81de83bb06dc0ee41d9836e07620edc1b703b507f60dc81fc8b271a5c2c946af8d261aba356c6930d591aae34986aa854f06f41534433875610ca0cdc17d03351ace34986b28eef0d7c3bb4ddb80f6376a6e6c07f1b99362e2628d8a9c3b055c01542718d9e18ac36641eb8a7606c470e81ea84d709ac19782708e6b17342f8470f80ca06c4739870f0e6939de1cf85111ced3ab626984149d5700f47274d75870635d238dc71b06521eec3b447398ed61ce23c1c2110f053aa62a8865e9d4f16342074da58b1a14223e0c03d1c0a369472747118f821c4270ece1d0ac9376e0dc82f51bb53a0674081549d4b135c2074e4f873e14447274ea39b0e0e3273cc3a11cf13a8670484ab024610ca74fc11f09553a7626286cc8897396c32f44458896111274dc1b104ee07a21dac39f07693a660d881ea8f0706c429d87829d2f0da41a44e9581fe022271ac07b03720bd471a4e6d8a4a39b2749c53907953a46017808a9d1f03c40154e8d8a723962236ce1f0115119e23684668faf102425545178982114a21fc517087e186a37fc7e90dfd170e2e187390ed61f5a3b1c7fb0ec60ca2745c117087600f409a4e8989a21382743c5fd0cbd0f3623083a1041e151c1e682db1cc929e60dc8a7888af196417e445588aa126c22b47eb80d21faa742c36304cd3a0e08b843b02aa1224740c7110ed61ea273fc65908f10f3672f83cc9cfb0cf41454e7b865e0a2a73cc461079939de01e843b022e0ed40aa877b0e171fa4385478385b607aa327c78f0f06193a3f5ce631cbe023e0d8808e8efb1df421d87eb0f46123273ac5890b3539ce08b81549ce313ec27e802a9cbf397c3c74e2f87f212aa233c46709551f9626984aa8fc70bb417983488f831dac3f244eb8fd61f0427547838f661f8a101c1b904051b8e37187828a8b06c402d808f8a8a38ba046c08d0002023a737c39f00660ed2736c5fd0d4218f2735c7150e4139a612183489c3f387c3be4e6780663952732c1b10a8e07aa731c3a10a86117c1e64e619b7e1e2272fc7b30e6d39762a88d911cb713fc2e94e598796383c3e14e578b7a13fc31e4e55873e145c21c83b48f231bec3b5879107950f261d083c888f713440d5447988f2128423d4e53884e11da728c5fd0a561422727c43b0769392e72581549c9b00cc0454e4785c6391a0a9c3a1079a054c725c2d70f1939162a1846507991be6722805d0f96022c17fc7b30df10bf617e833505fd381e0d78e069c9318f415086409c8f06c439a4dbd83620b7410881eb1c3a159a380c7e10e011cd629d806503d51c3e39a82d78faa1c3a0a1c1cf02860b4e16b832d05a52fe626983d108e529e603f8dbc93f3)) (q (ReplayFast.packedGroup 6 0x2c8402181b703722d445ae80370a26085c29d85650f8a1f0c6df8f9d07662de41f18b7480873e645c08b6f008619f40bf818100560e9c1d48b7516f214440bc817716662cfc2308dae8087011c022804316ea2d4459982171d793e961d383a907dd3e8e1e084509f4314dc33885649f3f14442898b7500a62d427cdc05300a22d447038b329a7b05fc0c085051a793e660bf849f03023e647cd802b074e0ffa7cdcb21036e2d4401b81b91f36081c5be8e0d1f1a0f9c5bc8b1500ba3e7408286f101113e6e7cd8b15093e0f9c1ff4f9d83722d740348547036e2d440bf817d0e66383c33283cf167e11640b882d916de08247324f9b964206dc5a8803703722d74198834304ce082c02d8831017602243788e0d1c1e0f847158b789ce305fc0c08e709f330eec7064f97842a2dba7cac54f04013e4e24f84029f2305fc0c081db036e13cc0154f8f86ea0e427c6c3e307c208b23d5c4c306d21eaa36ac45f0daa398a7c5c55b00fe3b927c4c1ed04613e1e0a0817a9f0b167c2d585089f070eac1d484748ee30dc417283910eb21dc27c0c69709553dfe0dd81b905153df61dd83f29ef70edc1fe4f79884e11427bbc24105213dd61d383fc8b3b16a42ce85089ee7189431b85089ee313245634f6f83da354c118833d0bd20a327b6c4b31ed136ee2598f69063b36ec26d42598ada0f5c1f4425584b20c7412a4f6b89a6105a7b4c35b0176061a7b3c4cb13013d961c086ce9ec707b41474f6187ba00aa79dc0a11e753d7e1a78f409e2f0cbc19581ef1e2d0a4e0f98228851f0a4c19b828e9ebb134c0ad84769eb717341484f598b5e0ff27abc1ed05f93d560df82529ea715640ff4f51885e049a7a7c07703f93d3653c84129e970aac3b142c186aa070418882c09e0f04a47834e5b89f2396a7a4c11f1e8f180c21941d98a5207627a2c32705753d0e14c830505753d0611b82569b3b18646ce4f3f83de00aa79ec5cd01d6105279dc57f04653ce61ef84129e6f1adc79ac62d0d5d3cce07080b09e6307dc6a945a18b5a16842844f2f8c161dda796c7f91de5112e17b82f902ce112a795c3590c321a6a793c1c9053e0b32063c0c71e4d3ca60e482cc9e4f03040154f25853a0b42791c55f19ed3c866b7869c9b3b0d646ce869a9e3f1d643914f1d8aaa07fa77bc1bf1ded3c6e21581269e33082c66b4f1781ca0a2a78ac2671e2714a40ee4f1186be12e42ca869c9e1f07247858f0d8d4209a2785c1c9059d3c2621384749e0f182c1684f05866a0b42781c07700553c061ee816508f13bfe70486429dfb02cc0df82668eab0d6430c8133057a1d543a986e90fe6062434f8efb816616541364d9d9b3a0af277cc33d04d13bde059826a9deb12d4308869a9de718443bb4c69829e0ba25e7c52d03b12f1e0f6828a978b31a45e3806900ce2f125e3cc69179e01945e34c6980b2016c02e8c688f0f016c2a3808b0f0e0f3a6d7c43b007a36bc1da4ef18a463bbe02281da9ddb3b6415980069c9f147c7274d6d80ea35b274bc6430c7a0a7474b478b80ee1e2a002c00501151d1e3a3827c9c9f15242f486850b0911b62368e549c3f00bc7488e1f1c9d1c1e00880af0e0e0772380c0770e013bae29d867d1c093ba602581da83870ac40e14ee784460772772c52f00a63aca771c76f07213b860168e189dbf047c2194e9589fe13bc321472d805a015c74a4005800a02320e3c72d038d3aee1118eba9dbb043471f4edb8f261bd276cc2b30a32071a76bc51b07653b5629f802d020a3862769c14105a1389614e82fa800f001c18a472d8e5a04d20f4c54100b6040c13b80891c4a07a2768c07b1d751bf62ad8200817f1b4c37e80be9cc30f2c73083b29d9f14b40ee4ecd853a0e0c17d4ecb893211da764c3671b193b1e06584009d8b05046b54ec382b6049a760c52303b53afe21387e49d7b00fc28d8ebd05621e1437281c69d7b10ec1da4ebb8a9e148c759c203040207746ba81da9cf314bc0ee4e5f8a5e076a36ac6d50f19380626984728e5b1c243964ddd8b6617c2493c3ff0fcf1264207478b851215546ec470185121f9a332c0671cf1054e30e850880c730140a98701044a01c42a7820305b205e40bb866500c6377212fc25f0b1e249a3c0c37d07391c063c08063193e0f0c1f487011b7a328424485390796383c3e18c3707f6328a380c7010f02018c0a9878b0aaa01c4052817902ee080c61a8c5f05b2118472f83c88f173acc3c047018f020f0c1f48eb30f02054c2aa80630a720f2c3c58701008e0e9c1e18071014a05e40bb820104e6036c05387f11c013ace1e184129d33176c6524e8b853a0b32741c559040139de1528dee8f0332740a980a514f2156c16c83e30f0232823fdc2430a111e063fd8179193e05dc3c04cbd894210523c0cc9b1932316c616851100be3aac73b87811b7e118c75887090f8a32ac74582b5194e32f461785610a6a3292728c20519851fee33e86770ff535e625284109987135c0cd45918b22249e05682468ff719ac3fd8e871969122633e8c9882a7054c60241eb8d0632aa0a9cc9102ee330c64f8c5b02f207ac1f383e5014638ac64d87890f1a378c2308c2d02a6249c2444cc3993e05dc0bc81eb0ccb0f9464e41eb8fd207ac62d8d79192107ae64887e903d6330c65041eb80c232741f181eb0cca3282665c5490a3a) (ReplayFast.packedGroup 6 0x109c22981291ae13f0630586331f821a6a7e5c1bf04a93f2632986570a113f1e2e285c90a113f1646688c91f87171c2f64fc1896a2b927dfc1c904653ef61b381d51f7708ec1344fb987a211e22e3c5c70b961422383c1810e0d2c961108b249da3088c7684f5d885e3d72149c09305253bae1088eea9e170d9c78541c38076070a14dc1b505351b760da86dc87eb0e8c1fa474d87461d327d9c4d108293eb62688e589c3f0da470f4b9d86be2e727d0c4bd080507a62a881e89e5712d47954ee78a463b9a3d7c0670f5d35263388d489dc3135c7704f9f87523eca72fc0531cbd3bc61138ef09c83014c7204f459e8a0942783c35f09721c543f781851e0e1dda7ccc369028218e41684f9783da354a781c6530cae3e1277cc4b71ed13b861c380f9033532de65b83fe9d7b0a7c6d24ea183e2172c6cd4e6182de3a8272cc4bd09c1391e18383948f0f02a401a8786978f0e0c5e34e2d82be0e1417b4e1f8c5a1ab26dcc33d065a07241344da5851a0a440558f029b430d9c77c82ce974b0d9c0e48ef91e152e861a98ef4973b12e40c34b898b6609b25c2c18716fb1c743fc869c96eb01dc71b4b6196c210525b5c4b309b52d9e2dd86b096cb1bb40c94b619a3201e42074b4d8c4214225a1c3f709552cce2928042876b00cc288853901161be437986f11b7e383c1da84811b492cc62ac82028a371304604403f807e146c1da4b2989823afa592c0710ab23b92590c62105a102260bf818101111eb62ad840e8f0b0edc1f943b38c561aba01cc039162a2d0c7dc8b85012a00dc1fd83b30302099406743b396a22dd401f83b2838b00fc28d81c48e5f01e47cc472d80ee03ea372c01f1c590f2e25287ad0ba500e601c8b850f0a0f2c5c486e5164a00da372cb850e5a1b943c284a507f62dd41d9810d08210ece58c8b850302033c124826516a2146c1d943cb970a1cb45be86e50f0a2de402e8b19030214fc76a8e1907962c8407e878907f6033c6df8b7504ca3b5c5a8472d805a1cb459043b387661cbc0e24b258a922e6425281e90f5b03dc208478587aa1e123c8c5e50ba51e161d486e51f662d7402d8b19170a05fc0c0803700561cb41fd81b716ea2d4404586f31b7e3b5a372c00f006e0124599804b16a201345ba8b191d7a2dba116c0cd0b7900e601c8b80811306dc025802a80732df401c86e516c20224026804916322dd4599822d1656015c70f422d96322e142058b890a6a176c6d087ad0f8902265b086e5075200e458c8b851f661e140448b3102fe060402a805b005606dc5a6408980722d843c286e507523ecc0418b19037e08b4592808900ae2ca23c2cb85030203f406787850e5e1e42594cb2901112c965928b84965305fc0c0805500b600ac594810d0ffd2d8601c872d17091b963728038966f396475a46e596322e145bc805d0dca1cb4598c089164b1bcc3d6cdbf0f230fec7058b748f0b2c645c2824904ca1eb45a846e580ba2e1439680fd16322e140c08791019e0fec124826516ea382c5a887850dca1eb23c8c04d16ea3e7c29c8e608e5b00cc1fd8b74807300e45bc803700aa01bc58c8b810a723b8429c87911f5a2c920f4c58d0bce174a01cc339006e01e41a1807f051601f400e8b19170a2d745958b8116422cfc5be853b005a07a43968b890de61bc417f858d0aa636fc39987cb0072391c5ba8b930f622e3428785630baa174a58ecdb90d392c664408b8496272e0410d8b6e9103220410384a51626229c01b8b15163201fc03b841096332d741078b6e914f012c4534b1391022c547cb8b508dc72cc458e8b1304222c6221fc6e3087d2cc65988ba504262d82598c21b041e2daa453c52904ca076a440c17702f23e847dc84a509522cdc1f383e508ea22045bc8b3f0952127c228818102fe01c40dc802b08c222a4599843b16e9220625284a908ea0ce419f82f7167e229c16d8b7908c202540bf81811102220c01548a78952127c228817f03022cc45b388a716c92d0e0888091006d2cde59b8b4302fe129424f84a903020f9c1f28451173a11d45d088a78876118445488a7012a00aa7d0cfa11f73003c02080369f432e047d08b5d04222dba7d0c17f030206e40388fa100560ea41f44fb782fe0604280850300553ed62d980ce8a27113428941c78a320adc0e34fb382fe06040dc807f00553ec624f8181019e3ebe02683fc9f5b086c0464f9b82fe06047cd4f91809e3e427d5c4b906be1a7237ec07f0df928f63a1877292e305f40d547db871606aa3c3c7db026901ce230878680df00dc1a184a5067212a45908fab165603fc58a806f00e201cc59f828b16f211d42308b5d167e0ce419f817d16de0bdc16d897101ae28f27d5c06d00f201dc03a8b1516f22d7459f83cd16dd3ea61d4840e9f4f059c32c82fa9f4305fc0c083a7008e00aa7cec5cd05193e6e0db804500553e661a18339030205f407d840b05193e4e07581129cab088c2c24e0582ce05ea6d7c40b0225001601680049b4b01741e7451385960512021c58d1c4d00de7c98b211f322e045b7867d006e2c54016821b000a1bcc17f8dbf0e561f2c02183a707522dd45bc85391c09010e33e804316ea144472a8eeb1c0a3e845c68b5d0a6614d45c985250bfa06e46d28b88808705fc0c08df11f362d4401585130372159429d8b5c806f3e645c08b6f0cfa))) (q (q (ReplayFast.packedGroup 6 0x5f40af8e2d070a0d2417d8559047e1b9410050ab827a0b32854cb0906d2429e2d786b0a1432c1c5559073061242841ca876f0e2a2c2451583690b5e3be42628ae50c721aca852c5b10d61428e4f081e314bd42868398309072a1dbc38a8351161216c46c584c50c72100c57280b3213f12dc0c3505d973a16cc82e509d87c2104a7aecf5d0055426e0b8817aa1333f5458150978b061a3a7c4c1771f110f661ec84789d7b0cd419e8ebca12b135c2e6908aa127126c20245ef8afe17ba831c141053e418a848c1bf05a5423e1ba9040a11b1dbc1c9508b81f21052844c1bd201d421e1b88ea2a10b2e7405985b31d91420e0b08ee0a10302cc5c2507f8fde1c5425c8b9d0d3a02cc2ca8ec8a0fb25c46ba4efb8fde1c541b384b91e0e2e7434e833d1df541ee34b823f069141e61b381d50c620b3a170cd630e8a0b843b1507781ae265a83ac353207938760ae8e1ca0e3135c83850738d32079615481e4a0e340c420a506f8b3208dc129506d86ce0d2416681d31c6141ae0ea863105a541a67e28954a0cf3f144f950659f8a281a831c1571e3540c607a9030a0c30e3482fcd65032127664a2904d13b141760598730a0b70dec0c94e8f81ee3a3a82cc17f053e35ca82bc2cd0c164156094905389720d7c825818481e7102c1f440ed81e603b2828c1d3027a0b4a827cc0b1e9e333a826c0d706f61832825cd950eed41163a18718954f2a9c82289de954f0c4c1838aa69ef30edc7bc50499e0e1c82823c63d05a1411618489bea08740fc0d550419b0e0e4a81fc15f1dc140f66b28392a0770b4c72f8454a073164c2845037828e05ea81ac367067a0b0c13350339f821dda818c0ef005540be816833d1e0d40b636c826ca0573cbc3455029853a3c1a813c235069140961e68d1495ff2bfc7ea8a26a0470cf419783430ff503b6076802aa04307440528232a03f13d4279833d065e090416882cf009e407609b802aa0370a84304443f887e39b280cc2cf05a2405e02781daa02b0dc41c950138d3a14c629887f8a02303e46eb500f853e00aa806c3671ae6363c150850885c309e4170818ca0134024389500b8b2a2df61ae84b916fa3f12804cd630325401e1a4823504ad401605987151739400e1468ff90521400624f8fb108053ffe02683f28ff7363c3fd83489ffb012c7604ffb809638fa7fac3731fe93fe603b82029fef361c1ca4ff586e228fa7f9c2a1069113ae27582d49fe30f541f54fed8692363c11f85089fcb180c2844fd780e207f2123c0af048d3f4e3198fd89ef713047bd4fd18852113a7e0c60b1fb1391e066802a974b0dc46c246d981662e72306c4cd03250b9e1ba819283cb2b345848a8d06a607941738b071fda1fbc77a84c115c90b9e58481e5095a127c24e8acd06a60b9c2ca869d0fea1fe43a186eb0db215f43068e4713c614f41c98a6106460dc47e88aab145607b412981bf04551b661738b09159a1b347e98b0285cf2c240f2849f093a2b341a986d905ce3f92298c6eb07250b9e5668fc10afa0d4c7e88ba50726278c3b6876f0eae14c43458aab0c920c1c17346d9959a2c245818fd7095a127c24e83531fa20e4c3b787150fde1a6c26086d915c93fbe1c283489fd708fc2c94fd186e60dc45308d75155507965848acd03ca2c1c7f58fd11fdb1dbc7f64fd18b2a2b341a98fd09fd72b3458383531fd63fb61a983950a7a0e4c189830914c20dd44f18aab03da265c14e8e2c9fd71dbc3f78ef51ef62b927f4c14f1fcf13340c84fdf876e3d560a0845483cb2c24566835303ca15f47ef85950c1a12e434e87f50ff21d0c3758e4713c614f41c98a6106460dc4555829d03da3c2c1158f551455391e2be88cd1192391c5558f030d153f7e56683531f823f7c5d28fe5945614c4555837107261dbc38a8fc49fc707441194fdf9fbe2b327f0c45715e13f7e4f18fc10afa1a2c324853115560dc472383070eda1dbc3ab871505ce3f365158fc589723da2173c8cd11920d9c7838297066a0cf415082e703c2078c5308fbd0b8e0a32298cfc10afa1a2c1a988cd11920a7432984b91f8a28ac05d8f691abe1c6438a8a610e861dbc1c9832304a206fc1678531065e3f242e385929f8b0a741a983671e0e0b3c3b781d507263f341ba817d132d3f062be83530c6218847e087f90dd614f41c98a6106de0dd41b88fc5132e2aac33f8fdd853a057c17d4fdb9cbe076c02283f28a630ee42984fd9876e11520f2cb09159a1b3458181e51fa718347e98fd794563f563cc84b91b2a3da27e9cacd0b2a0d4c34786890a3a160c4f18b191f9a2aac723876f1fa31fbc7e7c4b90d393f361b388cd11920a747e48f070d2e1dbc6ba8d478a7a2982306c353119a232431986310c423f0457287f70ff21ba4375853d072629841b7837506e2265c555817d053a161c34b8d751df228aa2c3c5091f9207e417c44eb867a09ba0f2cfd316062b3434785830ae215e44f184eb03ca0d9c7e744eb959a0dbc1b9837506e23f4453041e58d1219243358353119a232c46388c907261db43b787570e2a3c1c14b82a1053a14245558669060e0b9c22c81e50916161c7e68d471a961e8c57285150c1a13aa7e9cacd06a618c47e087f90dd614f41c98a6106de0dd41b88fd1932e2aac0be815f053a2c0c46688c905f63f2434b8d751f9f28ac2cc8d2e9f9b) (ReplayFast.packedGroup 6 0x6e41e58fbd119a391c34a86970a110f2e1e583671de71b1c1ce4c1d969a02141e5819f06ce0e7411d8b090d8e1734719900301a21564583899715560de483f90850e421c740c681930ff2051c0a784c71de62bc47298ae4879702145a681b9079607dc0fc8c1d0d2e14047234c1d853a41e41b38c1d05f605cc16886211e5f23342844c1d919a30721e5c08506ce0e743618b4d047629e479782910aaa080c11d9137003e173c372869507964032797cb4d010a0d9c1ce86c304763fe47978ff90a9e13ec0dc8e8f053e04dc82c84a7024e05dc89789e29e5f13dc276836721f52d368248367010a0e748818d9b16122d34797513786ce07542dc82689e5f17343634b4d84760a2c6cd8f2f13c623344648b5d20b23a3c2e785d103a604f45a64f2f84760a2c0688d9b02ee05e48359135132e23344648aab06f23cbc6b18193099a173c2e8840b15e214243288478a0ff0d7c83f5135853a0bda881c0850476440a898cbe300da30525c2c35f09722e12895c7f90d3d021604281e493b340c46614085961220940428b09033e27625e0cbc117d6041460651078932105a4ecc9d914c141b6883858493b30d9c1ce910b22560a7489882fb13c615641008077003e1bf40dc89d920da441c2c291338bd2104a883c367220d41b683b8b15978241b460549d9853a0d9c60e86590d0641ec4ec8b1396262c52898c29d22160d9c03d817302ce056410082cd13b213ec2a781d31c6239c41a4912f962e44b65b9821b170544ae0f081ff1e9e153c53089e320ee4202885cfd700e20a74885512997822ef40808bd6a24318f416750819782413c836c21b181d02160429049839236ae0528228904b07241b3835f104a3c2c166860b02521ddc6ca8d70904b12e41af833d1b72360c2ca9080810b2984042882516112d766d58b72904b067c07e829d05ee05dc17c8367073a058c0b9816702b20b341688c2f13b21c1c5b98ccf19f609dc87f470783aa03f46d5870720922d74603906d01ae2092824c20f178209dc5ee47078e0e03ea6d5cb5f041e2c5a4ecd04913b102166d5808514c13cbe25c835f06ce1c4c3f68d71173a3cbc34e812901660b442ca833d04d902161b3839d15560aa404289e32233078c88c8ccea223380c68c826c887f051c88440858cd6278c8888bcd199e021410d8cd70d061a1466d8cd905be30c42fc8c6519a605cc1f08c39087e33426d5c19f1b5601b48908a609b5736ac530512787a21042892c1e908f136ae0cf8dab2241448e0f1830b199d44864f1911120ee301a6d5c0fd033e03ec1b38e211a32099c0ea826d02f205dc1ce82a91b5616cc363511f87a2447a6d5c66b13c644446328c3917e22d7c08b80350e0e336421e8dab0919447e269840ea20f075428f82ce983b0a748834bc394c241dc5e18c1d0436306a88ec1290599446e2a58660a2330c2c5834f2d86be35c438e8f2ca22f2ca40b85115886612aa889cb9d072e041a888c1e31555443e2788584a21b0b0c1a4510b840215640bb82faa21304a40bd5107a0f23f2277dc35f1df544167e58acca20703e4145510183aa1612723cd7520b20604723806e8e5b06043968b2aa1ff2dbc87f8c0aa0db0d9c1a4906d027a38c287fc34921fb01d470150fb83a609a411682669eb703447ad50f999ba3d3c60a50f780e23a0a80ad01517cd43d60bc82cc9c6f08cc11580711c6d3f2e1c58fca9bab08ec6ea4fbd8b5a3ef26eac3871ba905be32c816f05f543ce0df821ca1db3c7487650f18fe211d2877cf531b9a07f403d8478a1db37347a78412a1d713046b550a3a1462aa2874c3530d35439e0a381909bab17346ea50e58b621ad470f50e382e63b82870c5bb04d1437e1628d8a871f361c1c74fc38b2a3f0a86ec1f10519436e319903aa1b318cc86bc14105a541ce2a88668969b41ac5a682d2a02b3f5c6734fcba0e6079486b8a2b069e0da431680bb1f961dbc80a8aab053a0b4416790b9037e1c643a1825106460e4a80ac62d14563f2c3b7834f20293f2e05d834f06d21c543a084c521723f2a86bd07321a6079286ac57d07e141061a88373096e41040c250d38c5a362a868c4c50d5d433e31881d105a543362d9826aa19718843454f5f9ebe0d3c3a0908ca1930f4c1f54f398ba200ac7478f38a18f1acc7b990b78486164a856c18d0326053c2638af121530f4420750a187a20faa83ecd6301ae0b8424a8192a0e741cc85680fd216e0a74854838316120da47cc90a120fa28ac572835101763be44b8871906921d0c11a8257215f165435850a1a1421b3a854d0b7053a07947cc90a9215d4316390904ca18713346b450c1809a033a4ecc9d9135d42fe3518d7f1ee542de85b9073214242a43678b090f562aac5158ae506e20d441c68d871df142f60e782cca177073c16950b9825205040c28183096e02ec50d50b795560c2458350b58b7636e27e5c6b305a616547e550b38c723f62854d0a120e60d9c58486cf16cd428683990a1215142c61f08400a15b1a4c58450a1a1420a748398667160e0d44856907d16123e645158ae51df21c543b78393072a0dd4189899713c607b4716507d81fa41f2856d073053a42b45848f99215f29845158ae5096e357a856d07306a20a7407e836716123e645308ae506e612dc1c9876f0e2a06140948d8b059a189431b81c90356)) (q (ReplayFast.packedGroup 6 0x3e4480f834893bb15bc14e910f04fa0dfc1b0839d010a1b0c89b82d1059e04f40b981791e623e5c6a982fb1e8240647c88ec1203e1f8c8978b870b3227725fec5cf0ba21422337d1290cdd230e21384c1076e113a2b7c56f221e4264584466f86fe0d8471f90bd052115be584827d221e42e42e6836104fa0dfc1ce86c32096182c7e58207010a03f44618e3f00de182c05d8b7d17e62c8c2ca9027054217c42b7866117fa19bc58350b986c209f41bf910f226e17345be8595217145968948bf4a17309f485c833d051a400c2a785f0a17309f404290b9203208d42769002a2c744e4147416982da05a4015516181f23b845e0807b0515457e2a7868a918b0d8413e837f118a0e727b7c28f1eee07dc01548c58d860a7413e837f06c2412c30582d102e605e40a08f6f22bd230e1b0837f1efe0a441478f77067a0b44094813d026e050446188c51e7e2782461d15f03de00ac4618f2d1155457e4e7861113bd3fce34a8ff2a253012402582d2a17b0cf412080cf009242f25e0cbc105212fd671f80cf003209047bb8bc18516155410140ffa2522f0407f810317e9457621784aaa2b70d3c1c951599ac61d140c68279028e455e0f082f6a29f0b4488c8e090c7905be1c2816e9dd3446477482cca2330b3429682d0832f065c3ea509f882a171484f4fef853a3fba7a0c2cf0a524062665c4c50b5e1aca13ecccb06d209f4530910f06b602ec11b914f22320a5c14e912b0ec612447b487190e8645547a05027a04e44628aac59522a713143595045a08a095a85dc1e105f13f2e09e90ba99973f2c66551518b2a1cc28a7c35b0e261cfc0c19091a122094288cc35b059e0b440df81292231453605d914b846e094288cd119030542460949090a293100c8a3c3fd20fb013471f4ccb84fa021483e8acb14862844348835d1f8a02ec11b87130e321d0c12881bf05a604f409b9147059e0cac449889501fa332a8a3c297053a1d8c1bb8a9aa28b15f4347507d86c229840cf827d010a43ec887835b046e42e414e907ca17302ec1ad8085059e0b440df9119217141f65848fcd132e41f4389427d84fa44128a1cd19001e38fa8a0cd6f0eed44fe26083fca27b18c43108fc6a277135c20a427d833e09f2895c377155509f6895910f14c218e41b090fb2102265c06b823706b602ec5818ae5096e3be408487130e321d143a1827d0bb2095a83ed07d155544e62ac8660a26f182c82547b3945608dc05d8fc50e321d0c3d98b02a257182c8878b092097412c7e2511d8afe17da88cd04504a1443e0428a2aa21705cc1665103842e335a880c71d225543fe05d9112a1f70dec4cb50f98a4a147c2f650e1817628a286fc0bb1455427e20a85c90a123e14834c52b07f94146253849d08a13cbe52f89f320ce02ec791c7190e8609524aac0d7132a41a44aa835f0e3202ec11b874304a1332e66581aa9e330d4484f449f893e328478c8bd8893f127c109821919213c3e2b685f09ce30f4423a4e478162174401581fb052936e60df911c999705cc4ec4b8180da01c41454b1589ae35fa45fc1631e610b1619e82c504d1112e07f8bd4810b441404283670896072445f823b21c122fe1b380850896072445f839d162a0a7478582cd1e1e189431b81bb047e05cc89a81f51e5d2c56042844b0b7607241b38db904d23684166823f0c4a18dc0bc82290466153c3728dd8917f0d9c19a83371e1e2d9a371cbe319ba082c655449f979208345e6444b93c60214225823b06ce0dfc1ce8f230d7a1ae4349905919960a746ba80390b2a09a40db81d5093e2c540fb8e47118622fc2af8b80893f127c3714ccb810a112c11d836706fe0e7479186bd0d721a4c82c8e71199606f415090510aaa080c00f91370086437c134505184760dfc719900309f63a3a791c36703a63c348284ccb8476366c87a8ccb160e3c8c5814ccb86ce384c66581d504d143d6583830b155539c682c823b06ce0d2401c806f0b2a09a406681b703aa39c43718b1516251b8e6cd8e130dc539c624f80711ce2080a24fc0390b2a127c0c0823b051601b47ba802aa10b15542e9444b833e112a83fc3670c6e16dc356506da0f6174a58ac54f20d920962a785848897112c4cb470783fe3c747eb854f17ba33ec10d8d248897278c83f8825010a1a4c1b38b670d720e64555829d14c223244668b071606035c2af844b221643d4100908500ee0b3c8808b1488970a741b380fd226a112c0b9817721fe058c0ac82cd0e0e0b4287ac5590a9e37a2842c63706ce3dcc2c28b8120f520964128084a0ff41fc4f150818d7a429a83fc2d920fe07840ff8f4f1fae153c84080d714c141fe83f9084a14b152c8878660a10b4464530507fa1a60212412c3670d7a4292042c085104a0dfc1c38dea966311e40388b30a0f30d7c6b848259f9620945664b4d87a6104a412c08506fa0cdc19a8367169a20940e48d8304d20b346e683fb02f20faa412c08506fa209455550498b6617ca81cc42d0ca2188480d4ff98b4240e25c4cb9d01662e22412c08507020e644f18825182a41dc5304825810a0e641be80d1104a29825a6c085066a2d341b381c921ea08a260ec6850d8d2d36042837d13c62aac1cc8d0119ba083c16d8be302ee320a412c1e321f102168828b09104a02121e5c2d30a3a05e41194085969a021460e81f903ee) (ReplayFast.packedGroup 6 0xdf404287270f662a2c52f8a29132a0d5c791823701ae0dec39f874322b2358c14b8193092a1d2a3d9c7b313e63cbc2cc8a5a8e4f2c2400c837d06c60e741e590c714c20d7c87d86c71ea635c45ce90770166364c194c35f09721a4439087270fde1a743bb8595055e09b411a83289ea743ec389871d1ac61fe47958d93932e255606b904d0326063457884c7028e2b9432c8e528eab1c7c3bc43cb80320df404283cb0eaa2a2c52f8a291b260d5c0e082371e460c4439f8b050d86067c1ce899512aa0cb41bd91588eab067c1e587551a021b0c83390c68eab0f2c00c8f530d861d527a9c37d073a0cb453090fb14563f344cb82370e26035c8ac4f23838245321e5c3cb16112aa60b38aa189a6394a1e5d0c706c600641be839d0d861d540cf837d06c60e743618085160e184c6c48cfd0fee1ba45ce80b30b6603f4136826b047a3b3c007804501f60f2a3aad0c703ff0c44583401993c600643aa80fd035607fc197832b22c109d679185950b9a17ca0ffc019069602143aa870703fe2a2c52f8aa921462b2c1bb838d04ea1db20ffc019010a1d541b6834b03fe421a13ec38d1ade36220ffc4b9010a1c1c13e81ff15363fd41c6876f0e2a1fbc5ce90770d3a02cc550859522f2459413541ff810a1c1c13e86cb14c2078c66782751ea607fc3f6854f205509f6042827d14dd421e3aa917aa0cb18bc347475580320e6c8c48d008033278c04287550e0e41946c98755003203f48c981aaa0ef0d5c25b81330309419604287550e0e006483b8a6f15360d6425c83950ede1c543f79065173a3cac34e823b01662a842ca91949b3b12e40998d9ca0ef1d5407e81ab0032464c042870706be3f348438acc947f0d7c25c87150fde28fa3aac7551611364e5458a2921c22f0e0e08bf303ae32623aacaab17860064863819f1b2645ac25c8303053208ec5c487551ac62dbc5b9899715ca3fa45948af09fd30de47f44d9386fe1b0c1818d9320cf28ac5838fd78c26412a6c9cb7316de021411d8349160e184c2e68cfd20061804276863e97130d7c25c87130fda28fe5ce8d930d39006600c8b0884eb0ddc5b8904f01a209d200cd0770d220214383801914de28fc54d835909723fd41c88d5f0eda1dbc50387150fde35c45ce87770d3a0abc05985950ec608d41364019810a1c1c887827d05320d64042870701fa2e240f1904f199e03447eb81ff03fa3c741e5854f0032003c6ee80ce97131a445218ff507221db43b787630e2a08d45c4906684fb02143838a75146e3fd41a9839103c61dbc8278ccf0e2a03447eb827d173941de555819f231229840f19077209d46568bc826f22cb0f041df81dc9787278c0428bc322c9464e11d9191870e45825e1d1011785461e2a586689e4702ec7918fc49e5f02147978a36978702145e19164a02b014c73c4f2f93e607047974bc397862aaa78fc7150fde35c415a87769787067c8c38bc285d3053c26682e91e3e06425e1ca6103c64054673808303fe3d3c5e1518f871a360415d518d8532462e11b835d1f8a0ddc348871aa3132aac8c3c08506062a328c2c51f0c7d45f61a99141a2820e328bdc08522cb3404383c70714de0c3454d470786060c1c53a427583c60c0c14c8c0b199e1c1c13a8762a20b0c34680510186fe0e7287acda90579431e0428a8ca17b18bc2844bc38a9e2f0a856c0b3204f12e41af91011739401e1368269019a3b3a7d7c04b00920b325facaab15bf2c1c3258af08cdf0d3c12943cb97e609f62258c0a810b021488241e586d23d04359404f85a2013c167408583ca09f41bf836917ea0e74349808501fa3ebc2ca86a100723f2c6c783cb0cde28ac46690df15be409a337c59500720dfc33790bd215638fc7f9804305150f2e0e883ca9f5f079413e808501fa13147d781bd067a401c1d38db52157009400b80cea00f0da435986370c4a2ff414681f1218d3ebe0f283690d2609f404280fd17ee3ebc26284029f5f42f4067818106912fde0e790aa97eb09f41bf81e506d21a4c04280fd22fa2fd414e8f9922fe3ebc51589e321be2b941ad8ef90e321d0c5fb85951632401a5fbc08521be278c8bd81e506d21314359863717e62fdc5de4faf853a3ba409e8173019e354c17d818104821f8a5fad17d010a09f41bf81e501fa42b44f190df21ea2fcc8b28bf5098a1a847d74bf7841e086c5f8882517ed460e1b486392303130c35950ad810a067c0f2836904fa1eac26286b10b6a168c3578625132e28ac46488cd15562b941bc85091df21c4c5fe8d63215a03445a6517f82f245da8bec1e521a30da431686b921a145ee13e837f03ca1af41b4839ca2f31304202517795fe011416651758b9a10525e9c21117a545ce1eb83f0a2e30dc41c6516f8a46147c169516d9de20b4a878c3d121e145ae84c8a2aa1e3134c8784f4d9e9a0a3a8b4c42722cf0edc6e7510f8d9a340285cc5250b79407e12080b09f2306ec0dc828c9edf3a3c7b74adf867a0a7c56f4f3f99f232641278bf29cd308645ea4aff859a44640ed4adf9d1e0a2c0588f3e8adf14a42de41e58ade07924eec29d0c6218842c348c58d2e39a22b7cb0913ba23142b7829d221e0d840428aff1f22182c30882d102823f5456f4f91a096443a462c56f053a443c13e837f06c202144628207226e0b44167901902e605e42918f31225e)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac13480b3046a45940c34db594c20e148a8819f2346199c0be80190d960dac6c780851fea2b3454690ff06a20e343b7871520ee36d457251a78b0246961e883f09813135460451a38032464c8cf51a18d26130c21387d708e9467e8a8819f14c202147fa8a8d160e2b3487f8b0906a209f28cec62b1b15095e6b887770252095a8c7c2990602463a8cdc71520ed466683b8d951e5545460cf8019010a45445308a8d159a3fd41a8836b0b7637cc5728393232f361c83b519584e2362a8c9c36b16cd46360af8cc2a2a3067c0428b0914c22a3456684b906be14f43b787150fde2e7483b869d01664544572518b839602741195189836e06e411543b389860eca8bdc6b9073943d609990f49f87072c066826a9b6b05f434984d7098a12ac6bf8d8b0b7610ac2218fc31b69421e361839c9f870334062816913b11d1e15182fa857f0c3c1c8401994560afc07e81ab010a2a34843917b0e8e02ec1ad877107261dbc38a818302520e1c0be84d71dc203e40a380188ee30dc4555401986b6006434983930ede1c547e18ef9098a08d41938d7f231240ac3b851898e8e006414a85d10b9e23245728df908aa114c1df84290a111dc61ad81e10ee22aaa8bdc2bf159945ae052817aa2cb124437750dd8bfa19846c890dc8ae715cc2148668a227131488951598b0217da87fcacd061e2c1a879c4cd15e1421e15f80fd035640fc3a34bed8c16421a15fc9e300321d1c8ac8085151a02ec35c808501fa0afc5f68dcb95560c145834bed81fa021405d82bf0d721a4c5f98bed188204cc5b78aab15ca2ca43318adf19fd2fb607e817900922f5471f8c0b020633d215fc6b921e62fcc5f681ed057e2c1a5f6c2b1056a2fbc5fd8e411b950afe1ad818317da1c6438b81790e861d4c11482ab0cf606fc15f50f383da43cc5e390ff1c7d43ce0f6833d04823e5c067817721e545862fe8660a2b31d1c00c914d86ca44028a4d0f503051d1e3a38a2aa2570d9435751138b6a18a43554153898a1ac435785a30b6a054a3a3c085151a1d1c53050678a9a14223a3c23720ce43ec7e18721132e035c826874715e216fc88f510f8b021e12833d067145543fe04e90f3809608a2870c4c50b5e100a863c4c50b5e4522851c62b0d551d1e11b8fc30e8d42663b7915aa10f16543554fc381761c547e184911ed1419e0428a8d033e298405d8355046e3fd48438f6909223f0c83350879fea1c54833c76f07262b327fac37315993f368958a609f870d6c38a87410dde060c156c2ad04a13c8e6b28fe8803300645844a078b0608c24b4cfcd178d095e3058d6a803328ac5038019049703f43ed4019940e006412b80fd213206ac7fa8fc3010a3f1438e87f912d21c5c3a980bb06be431c5558b0705320de430983051e46409c12582ba9f873f1438e87f901761b0c86388c9119a3f0c7958ae49f8715fc346868f0c1617f43178fc3204d3fd68638aab0532462c53042e586f21d5c6b182e5031a0784068828a9f9b0cf47cb425784ae2b327b1c5cd1ec5095e7e2916b0e321d0c05d835f04ae3f147c4c4b90e96431a12bc01906fa15fc3618257073a0cb45308d479f123e5a503cb09033e00648b58085151a419c0428a8d1a8e3f347fa8a07060228427fad02b212a3fd2815c30115553fd654d918d14853f366a38fcd0ede0e545158ff5212a290a7fac35f225608dc1c68f2305322a6a78fc35f1e3d351e2bf8d471f9b0d7c25c87150fde3f145ce90770d3a286c7adc0b322a13cbe1518f969a8f1dbc6a38f2f1455351e6a38acc9e9710ac21482a69e5f07b47e287190e8602ec1ae822b046206fc041825121fe08d4191c0d1178d0aae19382ab04a1095e11b832304ad3c8e1ae86910e363f126c9c7570ec608d477080f9028e0a2c4d7c1e105c9006607e801903fe06aa00cc01913c212e44d38f690e2a1dbc38c87430e2602ec3488085136e0d5c0cf89c5207e26bc1b98237071a3d2c12841ff83fe278a4cac5291329296e0fb828a93e70bac145473d85460d220ffc1ff16111cee15283cb8c3e37ba10ec0cd018a00ac6e882a302b23c6a0ffc1ff043a45aa13fc0b31bf908761e5821d073607fc00c86c706fa09fa2d6c17907e509fe11d808506be23244668a8d04fe1fdc3748d71173a41dc09480b315ca01bc6c682670b4e16e40ee83c1008a1154828817b0c3e0d2417585090ba2366a13fca8d06be12e411d869d1e5616545728d8d04d2130406681dd077e0ff210ec21d161109d65ff81d7195508760ff801906fa0e741b1916a83ff2c2400c83cb03fe021413a86c30e76087210fc71d0ff21eca10ec019079607fc13a85ad0d860df45ea817902ee310410e833d04fd08760428d5303c23f3438c871d0e7a1fe410e821f0eee19dc15b8a888b5b1b0c04285ad0e771ecc3fb86e9173a041467a45ad873628fc39d823b06fa02145ea89f301a2444c0598d8d04ce16b44ca49f3847638cc14585e703c243cc1344995808a07724b4c9691b12264a3d9ca8d1b122c1a13ac019079634040ffc08504ea1b0c0ff8a8c84eb0df41ce832f06c6431c18887b3144e070413a47b384fe085410d87b3173a04142be8d168f671c643a18a2b21be09542be83238b2a17da13fcf5b21fe28aa13dc27f064609ea3a5c71d0ff21de458347278cb2059c22b86fd08f10f2e0cf83cb0032) (ReplayFast.packedGroup 6 0x5ea890c99f090a2622298c3530a6243a287fc1c9045143d628384f52241437e5d083531b0943762658d68a17b1bac1ca50bb890611fc55d5047a232411a47fc34f06a623fa851ce6b1fd1006e00d800f0289417630f90bca05b1054255842917f93fd66c3915a9fcb130c8514fe186ea265a7e7c1c1195538e670985491c7108761af87150fde2e747e780b304393e2630a874e94ff14746cf421f94fe087c5454a7f8c2629fa610cda30fc5306e60d867b18411b963a586e50a113d8672081df0a520ff2383c707137e26dc18089c485df1774690412185de04827a2c021003603ea797cd7f1fca12aa372c6e5004a03ea77ec5b70c521ab2708c1c119312fb615982b1189504860908bec9ae3073c04e822897db181415342e986f20ba212ac1591e5d07663198ed280333bf44f18255132e0064566837517da464c0428a8d061a28ac0e081d897db00640ffcefd17da278a00cc1ff232602145468019145507fe77e81fe84ab3bf44f1819f04aa464c5f6c085151a2b34186834d16120e548cc876f15ca1c543f78d710eee09d60948fc084ab02145468efd13c628ac0e090df04e9076686f8085151a28ac1aa8e110ede1d043a884c504aa2fb47a241d783b2075c720917894ff184453f40199dfa006404281c103fe0d946558bcf979e07643564f5d83f20bf27a9c2990e9d0ece1b283b29dfb081c00c42bd869a0af270ac76d22b5372e1a6834f13f936d61a683929b3310b42554d938ca210b42394d818aae3852634c23706aa1bba34fc3590d3d09e639087250dde1d2414b90bb04f12e26704864484fb0c3c13e406f839601ba5b8cd6522e12a861b5834892ab048c25548c98a56190a3d9c57f04611d3e1ab874e8eb314ac74b474fa1ea41da3a5c023003a03ea396c327052e455c13c42e582be0bf215dc3630739087e30a8ae2843b1654135406f819a099a00cc019010a01bc4f18a8d06ae087456682bb06d60b9487f872d15560a642dd821f1b0245c2396c21d010a2a3400c806f13c60b9487f82bb06d62b341ab88c9119a08ec5e38adf01a240fc4cb837507221db46b18193098e1d62172c2bb159a0214546874b0e26358c1728aab0ee20c0439642e5959a08ec0f68bc7207e03444cb837505c91d2e1b58085151a41dc5b88ae48e5b021454683571d450aee07e82bb03550b960c9818d099a051c7f042bb810a2a345848acd207e2aac18082990ee20e1c348835722e2364c3b6421d80de00644f1819f04390ae6303842f054d087e1ab8fbb037e0ae415d81330c164604572421d86fe0d8c10f89970e962aac8bd8085151a372c1bc829906ae08ec2dd8d8b0e5a3eec30590dd026606fc15d8ae50e9e188c3ab82e5043a051c550474b843e0d8c46488cd15be08ec5e385bb1b1613146cc8fbb12aa09b2396c3570b76362c136860b0166452210fc363010a2a341ab823b1612067c4cb91011712358c10f8aab05323fa4578872d160e1ecc6e586130fe63e243a98b9d1dfa0aea396c085151a466457288c9119a0d8c6cc874a843f0d8c0429101161208ec56f872d0d8e087c2f3902c8e5b0d8c0428a8d23322b9411d8bc715be2324466872c97330dac2dd90071b152dc62dd8df28eb303dc3ac4b67854a0be2595c49908292b7e0f683831b351d666cc85bb1b1613145fe8d8d0eb23eea4aac0f7081a2ff43acc0891c111d2e260874b1c662ff434a86510c3e3afc19f8dee8e97109c26080f701e237446b58dcf0cfe0f047ae472d9b32130407b80f117fa374430f842908a51c8e2c1878480df278c6da80fd035600646da806f06520214546835714c243ec1b586930b76362c262860b12aa41dc5728b2b0e421d443918aab1b960a6415d81bf04d208d45b886ee8e4703f400c8db500de0dac0428a8d14c243ec19485bb1b161a4c262860b12aa41dc572862316561c8c3ac821d132e035c0b384d30e59087646488cd132e2bc410e8aab1b960a6456f8c68843b0df43a5815902c60874136826b039638c2595ca61132e035c87d80fd209a064c0c68af1098e051c396495594c2265c06b90fb010a2a3407e87130e2e358c3cf904d0326063457884c7091e124c0a3872d15ca04cc22083ad07f91cb62138b2916561cb439784748e97255417e82fb03e60cf43a549559c8a197c0fa82f704620cf4049874b843a09b22b9c35107250ca61b586b916cd01be6da801900de2c2404283290e421fbc3d94329961212e40428a8d065246643a5905d15c90ca64cb8a61209a2bc45848085151a1b1c8cc8b9917362ca4572406f9b6a03f43ed8db500322b345848a61132e035c1b190fb010a2a341ab895515563d4c83b8b9d1ae22b940598129098201bc194904d0326063457884c7028e35ac33f8e5280df2e74059806f010a2a341ab907715ca130425c8d7102520d8c5308997073a0cdc19d826d0b2a3d8439087ef0d3e182c75f84530d1215cc3474f618982413475f8af09ea7021454682990d22035c1ab87130e3a358c3b187f9209a064c0c6823515e2131c0a384b906c60d5c46488cd23321ddc34e8ae50c16165421384c11ad609b423a8139027e03147b0495586c643ec1ab91991ea625545ce8d7101660ca27e6c5950c161a7a6dac19f003202148a88db51f9a467c1b58aab151a2b3487f835105320e343b787150b76362c305918f037e)) (q (ReplayFast.packedGroup 6 0x167c2f485e70236136408981a5003e46e41188fe31e3a17a411985cd1f7e16447f18231237217142e485e70d96199c7d281f3236240746f891c4a03b0da401281810e5e14247b987e323853e962e68dcd2265007e08d801f0196044a00fc59f023617a48658cd7003e044c061884307e23e941f983d5227a397c80e82d2a197167c2e686fd226520fe0a090da803f167c2f4811b0bce17342e485c509b20694365801f19ae0da48e28ccb074e0fc41e88f73185e37a441f401f8372080437e801f0fc21cba84ec32b05f528561ad8a148b3f427408d859f0afe46e43d98f3b0be2073c8d580e701c204348dd91b1219546ee0158df10752249a865c0eb1b9a0fc22cfd09d0afa046c2f891bb01d6165401c91c919ae42742d5859f07e23e941f983d308120fdc42190caa3931bf41f851bb823646ac2f851b1826e05640bd51ab82260fec1f9518d9d46061a84ec4d9231a1b2c08d85af238a131420185f1021a4272761c1371d85047e08f817a99ab2f5c1058cd4a31b069408d5181899613244c8513b899623c282dc0d720b544ce89983f0a17f1edc26d41db89a611d208dc1db02361b0c1f883f307a20edc7244dd38942105a6d0cdd309b52cae2ad850889d72af423f8ac488270dd48ad41db8bd2076c2098b2b0bd60f841fe411b8236371a0b6c2450b25046e8c0816d03b642fc1b385e71f5217142f484d702fa43541f983d51f4a44f4275868b1b4207547e38d8105420b441fc826d066e38c408d8cc2a17f460426c816d0bce17242e284d702fa067c1b38fa90cce1b2c26291aa9ff3142411f8ff882db076c0b685e7227535fe1b486b282db35fc0b6857f235208c47f18f1c9e9f0d4462ec39318ba1dba78ec3f11f4a17c439a913d0b8a389c7a78dcc935b0e148c6416d9afe1b0c0ed8f1d0be21cd42e4816d19ae12cc47c89cd1362357c4d64f1d89ae17a420a4e51866a0cac167416d9e3a08041c2816d198535fe0ed84d91afe46a48c085e90b9a17242e282311fc6067c26b817d0d96199c85f91ab09361f841d4807f1c4e394471a901aa3570da48d54d7f833e46042e285c90bd2135c26c86cb098a136436583690cce05f46bf86b30c6e189485f8e2719ae210a8d5d0bf0d6546060ed913aa22f102c1f84fa9836e47227a7c6530d15076e0ed840b0f5b17a41f841db83b61eb4774c5b31ef5368e03b8f4e9a8f128c20747ada356076c26c91bb0f5a06ac1b08399028203dc2f88595007205ec26085ab0b3e351c6d1829f222d368e16882cd0c4e3ba425084a323620d246d182309dd33ea420791810ab60f6c11891cd02e1351e14e8d47059a3ba472f83fe8f5b13640ed91bb235606ac1b0839902821d2c8d78f450be2165401c817b229203ec01280af1fe63e1488b8aff069208c425187aca22f0d0414e9116a377076c2f584c1080646ec89f51cf8fce1142801c33d053a400a50ac35f14294736009829f02762bfa8d5d1ab03b53ade2158eb69bdf0a846f74fef82fa3fba8e5c4b3021147260dd8268a38f165401c4ec3885e3b0a8e0c37322b53d3e7a78e831c4946fe0b39134848f147c29182ce83b7076c2c08fbf048d468e0c9914f9aca456a123c1db0b020fc40ed8581048e08cc0e891a90be2165401c840907a60ea41f983f70b3e432e7c28d812195091e0ed8581048e0fc2353cf6912b1091e0ed85810be2165401c83a907a61a9c1b091a90462167c7c290b11fe60a0412350b186fa0dfc6e646a789b2076c2c085f108120f441d4859500721b2c1b486a70d4246f48d482d1233e06aa0edc1db21aa42c2275c05309d542c688f8e48a03340642418485130540664c3847f13190b161b382c49fb70a7c0b84e499c92120c2428adc9c932bec23f8aec8e5f0da47b986b283b7136439786c30d6a15f41f985f10a4e16548df8ddd03b60ea40d580f923461bf48cf849f0ffe21045be88308e5f0f441e98409075239247ed83610d7a43d439790190bd60fcc1fb91bd2161406639786bd07a201e420483a90be215dc1f090188e5f3e7c397501986c20e640cf9019093a10040558e3f1a3242246b95019a1ea46f48a7813722f200ac88880af20323fcc31e4fdb89b21b2c8e385af0be139261e983a9027a3f6c1b086bd1c9217c48e082cd00a60fca724c5eb1c913f6e09e83d1081213643658369238e17c42ca85b10b521a9c3508039237a3f6c16a51c789b21b2c2f583e1238b13141fe51bd853e46f28e1c49b2035470600a82a11f0946fe2be8f7ca16337747c28e091e81392672490b0a37b0d041509114a3770f0471f51b9836e06e411751a9836e46a2064c0c900553ade14f8eb6a36f14a47774ec3853e3b0a8dac35123670dd41c94def8c4e37ba8d8ce5f08a20b2c22751af8022003c07d51ad85a60b441b381da9fdb0d9c7f651ab8282468a858d0b10be11c0e3818392a03b012480e51a9837208a26e9cdd30321468e0ca817aa33f04f409b9030a31f14ac31e44eb86ce013402884eaa1770d440c34cd7a176333c66b821b179942ee85d8bd904222f5285dc213041e33da561d0bb1586121455a51818a123e443725179826e04f4747516d853e04dc093516582c211d28abc17922d9454603a8077226943a625890e8a01f363c8078348a25335bc1ca4e499f5e44a472485250a3e17c287ac1b7037a43d28a4c07500da) (ReplayFast.packedGroup 6 0x62174c299060a192c1744d8186b236147954d4789aa45925e2c4c308a12ed614e8bb386fa0bda5bdc0d1031d2276265882e912b051c6ac47eb8c663d52012c017112a1fac262889c802f069c5bd8017074e009425e83fd1f6a0ffa5d7c3a71eb12e9e0d080fa96f713445bd84e1097e2e2a5cfc3511ad12dee1d483a707d62dec27d84f317161adc59a4b8b8f76238a5bdc3a9074e0fa25bbc6450d1d2db641380d710b9219e41780d710cd2da614c8d9c96cb133c23a4b5f8f7622725a5c37f1c2d2d1e1bf8d9a967b12fc26784e0966f0ea41d58e009657132c1bc8da0963f0a741b38f28915706cc0da86ee91530dec5b2480b86c246e23ddc7eb0f762c7c45591991016208e1d483a716551fae59b886f09722cf426d87eb098e132c26487bb07520eac411916511512cf61d387b70e2a1fbc5ce8fab016616542004b3790de0e9c6824b35814a161258fc4bd163d21be1d383a9166a0fac0518b1f097a202c8cc87bb1155202e405808510dd2cd63dd8b3511ba121445a4b35874e0ea41f483eb166a1064051881a966b15f446a4b2b81460faa58fc3a71eea0ffc2ca8b1b81662e123f5c4390876414a3ddc3a707561304227913f07fe182c2ca90ac8e6f01047ff458f8b1a163c14846f98c723b4a36ac35d0b3212c434e46798cf23bb2339cd17042e33d2299c05300e63e7c7c5407380e62dfa110c65508e5049e5d4867d1769023e3398b5e80e701cc110852f074e1a5c34a83e30daa088403983e31a8e088403983e3237615440478b7b16e62d7c3f58b96811f01cc11083e7170501ce58b8073044246ec047855b16f5023e0398127011e2dea093c07316f608848dd852f074e1a5c1a384a3093a06dc6c085530df22dcc5af805b0f762e5a039c3c30d2e08841d386950a5e1b5458b8737024e08848dd853300e62e1c4538b23005a2c6c8968e18963715245c58b5d1da91cde0938073020a2e1c4538b22824f1cdc58b80730442397c2ca8345066609b458f8b1b044246ec039901500a60e9c2518341094e06dc20885d100da042c05580fb1be2467c70e8126963f351c58dc3e304411fae10887ea8e6f020c11091bb1636023c39b83f09637020c11091bb0aba220e1e983f08e6f15246a346d59c4e351a339c21116e5151622f8de70da9142e1078544844301cc24e83ff114e0ff2047cb83036e148c289407396fe19cc0398223040e06dc1108737011e156c1da91bb0a162e0c2ee85630f8a36fc4418b76811f023c5bd48838066382a39bc7370a522e1a39bc08f00e606dc5bd83b58d2e1a541d48b2a8443023c03982230d2e1a540db8533237608841da8bad17660ea42948508876b14cc8dd82210a6e023c34b8347094612740db8b7b172e2e1c1d485291b01088624e859507f9023e1108b1700e6088c5c18073040e1a5c34a808f074e14bc7138b73076a19f48e485668df3176c5c5408f811e2ddc5c885110066017410386950d2614b472686f90de619ac6df863d086a1cda3e0c6950ab20bd4334408f8a720174103808f166e2e7a3c7c6950ab2197a39bc5111cdd01ce11082310aea06dc2918b7300e61a5c34a85090e6e2e5c2c1867511b91cde2c186950cbe059c330467384422c5a289c6970d2a0ea483343b580ba3a321d7c3a91b01089e0298512811f081c1da407386820cec17b8221040e128c25381b70462148c11380730a66153423e808f163e2e9c5b68b4b079a2eba047cbc506760d0417b8b7316f6023c59e82df08ca2a92047c08f0e6e1e3c8d88b4080e706dc1a0833b05ee08841188523044e1a5c34a91bb0a120ea41a0833b05ee081c1d78b1b16c62d145d18073173d0ebe25184a7075211f41d78b3d16d22db422f82df11050ebe1d483af16961fac5a343af85b6223a039c03300e5089e34b86950946152c3348f830a1108861138b831dd60884103873316be2dcc29d878316820ebc5cb82dd1cca2dec5b98b970ce61f041f18b768f831f040ba8b34875f2dcc75a87c51b7e383c34b8347094612740db8e2b16f60ea42ab8d81237614a42968b77170e0ebc5c84eb5836e3ad2775c221044e081c0db87c317062d7c5b98eb5a3862e5c29d8eb517221a5c775867d16ee159c3d8855123932e2c2ed8b7ea38714ec33985670aca14445bb91bb16fe1fac2ed8b7b0aa62e2a8ddc6970d2a06dc1d3852f0a110ebe28a8439075d46e63619100a363019c23283ce93e70cf44f94b658832035c5b251ab86ea132c3dc519786ba166458e4b65899612c45b24f3786d212fc79b518d8ede1f7638a87ef0fb21dda3d1c30922e1186e30d87dd0f454516028804702f544f61048cdca2671a0c6804cb38e2a41e264ad19707192f962678f0897a312842704bcb992a2f2c5f2820917a132566598215041e3252659ccb30416339225dc4bb1ad5445e3619144a1b741e473581909da70a747694ebd85422ff475e4f2186a61664790915aa19718b46bf4fe58b5e3f92840c36521010ece35c83b29fcb1ad47f250b78b46164a859c5b50c6a1aca80ec357030940460a090b29fc70e1c80843b580ba0ed250ac35114293bf61b58efc9a3719fc68d4fa581e2407a78ec5cf216d39fe1a180390b2a0cc41364da59f22369258ec4b11639199e1a8918c8b8b0dcc1b88a408b3f0d7434d459186b6061a08dc1671cfd007e2cf85e9222e))) (q (q (ReplayFast.packedGroup 6 0x182c34b86950d26113409d8a6d104e414c46f48278a12377c2a483e8893b06a41b0834100e60b341678697068a1a5424e837f104e223c148828b114a249c834482786820d8403982cf0c160b3434b869306fe0e744d286c7183a42e431888271e7201cc34b8695045646240f885089e7304a43498f3902f244ba79cd053135526961bf8361073a1b0c4d249a985223e4407649a586c20d0403982cd02520b3c34a869302f2050431e82470a4a40848978827135226ac79689a49e6b08ac3f488309e530a7427d869500e62db449382ce9e07134c8934c4586ea40f482d4c27984e11846224eed848642da775c69316513b5628f8dc49d7b132c82d4e93817641147b64e8f86a6404a221c4c521661a4c0be84d70fbe10a420a84111d1e377c22186b29d1f10542088ddf227d3a0e1e881da874f08ec6eb828b1b1a0e9c13342578e2a1fbc12b4cb3825232ca73cc1471c8f358c6ac4e31897e3a226bdc7150fde41e46bd869a84bb097413183489c4f152c302850898cb0b7c16d8cda85bb320416e8c649c3b027c04a802a9c371fc45fc45878836386c74940178156012400b44f989ee0a7427c84ed0b0d385e72f91b7080137e67fb8f689b3708ec6cd832b04d1377e2c685530a110e5e70484490c89041e0838397030d37461a991b28f0f41e43c38b9c9b5f15fc2fa4da58e261fb46b6cb9d1f5602cc2ca8fa08f5f0d04349833300e60b34322464f82b2058c06444658f5e11943274017802e35b2618c0171d79304e00b8fec97fb005c7fc472f802e1cba5dcc01721112ea600b919e9747005c8bc4b97802e403a5c5c01720592dae00b905c82d3005c0b44b63802e38720a9c01702a52d7e00b8f6e93bb005c4ee4b5b802e2ff25abc017213d2d5600b8e4696a7005c8384b4f802e3f1a4ecc01713b12d0600b8e8e9677005c8184b37802e3ce2076c01701d92cce00b900c8ff7005c3fd4b15802e408a536c0171b49296e00b8f028113005c0444043802e010a493c0171665168600b85a08b0f005c2c345c7802e171a471c0171f91237600b8f9a91ab005c6e8459d802e1672466c0171f0922f600b8f72818f005c06348b5802e38c2452c0171c4d227600b8df88a13005c284402b802e00aa447c0491db921f60398ba3042e2d5a0fece8305f607f23e0c07308b2117c2308b5b0f822cea433c07316a521862cc8b86908b010471f44a3908a128c5aa484580e6085c1088b4e8947085c1068b6288ef129c251847706820cec17d884516e521760398b7316a60acc5c8485b8d0a4612422cb41172e0b7c2318a6c905f1474411482780e62d4c591824f170d208e2f585bc90370174618480d80e213b410047e19b5e17c2093cba90cd6049c3dd867517711eee34a911a8e0713b432f46e586ea19261a884b30e05141620c87b88a03005c13682690156377a27dc017070608ec14e8d7520b2060473f8faf0056454452d44f3867a0cbc16643ab80a6397c7648e788193005c06180c887530fec46486b2874f005c29480428053005c0448036804b0c4c1ca4017802e009401488a5223d009601283a9105e0dd400b83a711990ea63dd88e309e605f434984c316290e9e0128351114a0ea41d383ab18ba04a48e744f38342385c014c8cd117a11fc45a4025904600a42798693002e06ac0be8025162913ce5af8029834a206c0cf802909e63b5435c8b8a89e7005c4668029113a3bac452850109f613cc1d485050dca192442e841909661eec43084db0d720ecc3db910710b61c5459a907710f9192627d85010a0a13cc3728eeb124e19243f08eeb002e2334324882706f6227440681931ac61ed45b54649802e233444e882f002e23341bd80d70326358c3da841916d500a646e866b124e22940148649108a219c56f8b37111d219e27d8eeb09e619ac2c28de8908b00a40cf84fb0a02141427986e510ce19d460540298cd6067c01484fb0a02141427986e5114a0ea420b84d30cbe304a014ceed0cd63bac4938363002e22941bf823b108a2b7c15d88d50d8e1a4c0148b93069100a60148505216a0a9a46ac66b09f6141433048458cd63bac4228ddb09f60ea428283ab03b6197a422c4fb09e619ac2c2884511aa157c6944eed833e3bb427d85010a0a13cc4528927168e1b9433583a91ed6197a776c4fb0a02067c28284f3114a249c5a386e51827219c6094eeba1022e2a76ac9271d6b0d8c88048cf99422f6410a8cf68fd31fa4467820922053ace361857d0d193a361b2917a99ab03ac1474927834a22941d383a92156249a5b6c34516d9223e44788dc975f335464f48cf999e083467b48a5914a2ebc5c5410d821a00da437c37307251f861d483a70fc20ff42dd886f119d223e447864b11792db60398268966b0da479a48a5914a0ea41d38b34914b005c46685bf0a0213ec1d483a70ba63a3444e8b6d105e235445283e906ea15742b9876d0ee6358c37381930bbe03442ca87e107f92db60d28b6c9d1b0ea426b80f908212db63dd88d51036005c466841911c61ae46904b35966a0faa406cb6d10192cd627d84f307520e9c59a83e896e30c041a68b711fd139be1b0839c9ccb12cc1a891aa9c9b0c241ca4e2b80e63aca70cc3851fb9385e1d483ab1a8d382e1b585b10d592ebe2628bae9c030a746d04de78b623eea6d0c62d1b3b0da41684d858d9e) (ReplayFast.packedGroup 6 0xdc441044bba0f204a425d40e9837206ec1c380e890833c0c2194837896214c2418c7151ed911960dc81b71b550e0615b8c40803b119400e8831065606f40db82cf059a05cc316860b070206e416e868123121fa482a884090630e0400e846506fa0cac27e8507037a06dc330910b03720b72171c17505bb20c417182dd18e10b8e1718c65199d20c667f8c6519010e0600e846506fa0cac0de81b7070220dc166817923510e0619581b9037a06dc1c082cf0fd21a143ffc1b9036e32ac371d13d1a010e061c0837d110e141c27e8661036e16f665484a38cea32621c0c37d110e0e0410483991a010e06283837d09fa19840dc8cdb0cea333a00ec465070220ac232837f06fa0e040dc801d036e008c43c88571116218c2518843235235cc07d881701ae30146038c0b05b6300c15881751801128e0dc81b703c60704648446588ca20c425185bd0352069437184f50a0e1a4c31f80150046033c05d8b271bfa1272371c4f50a0e1a4c31f81b71ea6200c5ac8bb703821b1c53687fe8b7b20c427a850708ca1a4c251863f10a22e42251c83108ca0ccc349850309ea0e7436185bd108e128c8c488750dc62102423c50309ea1a4c2de850710b6211c349885d10e22e1a423c85d108d20c62328333037a06dc418884d073a1a14167484d88ca0ccc349883d837a06dc41ac2cd028243d2418c46506661a4c2519189108220760de81b720ae0b3a371c8611079128e0dc81b709462e0a232c1bb037a11941b2883488cb1b8c232859510da20c442a8361108e20748cc8731109921d60dc81b71e6920c6371883110db06ec00e81bd0692207401b483187361b8c232881d106120ce4448599110920c65ff81b7049e32aa40ec0150046044406746e388ca21b443a836123521b8c418883303522072419c36123521b8c4188015004620ca418c4f50a0e18fc0dc81b7106221446de46e3a35206e40db88b10dc620c2458c361103e46a400a8023103a20ce4588833034a033a458c1b9036e093c60d483b975e2f22419c1b9036e2fc45de820b17dd20760dc81bb108220ec0d284b90b321ffc7b4883d0e26358c0cf881d0996416c7ce883290eb06ec0de883490db06ec0de839b106b0d240d28f58893b127446b88750c2a22c224ec83510da184443944658072363c232849c9047140c27a81b9036e1fa44118bca9b7b329c66c820b17bd03a6074828a971b1a0c17c48598a0613d40dc81b70fd2208c67c449d86c212741cd88591b7a06940db880102ee07045c68805060632e26dec361093a21640db81b9034a20040e08c1b97922fae64c8baf841e3242456cc9917aa082c6674859834a200a41ac6130c3222b224ec835093a0d8427a850707362ebc42c863e975f21640508f531a6121662c19188906b06e40db8229093b06943ff44658072363c7b58015004603f40678361037206dc23291a9093a2fbc5f88bf3041220d442082b3204d12768d481b9036e12745d7810517aa2f241048bcc88cb140c27a85bd01fa005401180cf06c213d40dc81bb0a0e0e6c0bc819f1bfa191488b885908ca3e743a54859837206ec0db80d117d60a2c42c4beb97d6327c5f68cf497d736f40808bed17e5119600a802301fa033c5f58c1b08c93dae1cd8d2e9eb3005400e8023019e00da7aac1bb037a0d8c7d491c706913d4e40788130c26200a762c5bb06d63ea2734c3630b663ea26e1c1b9036e3264667820b1aeb028c5ea4d73814246a25bcc4d116f12c4e1808394903f06a458988df103e068441588a106ea0d646b6c3931ad71dbc6b0c7150fde35b25d9c1a110552e4e3608fac903f2c4c43a81a9034221ac40f835109720dd45c98b9d01663e842ca8e8e9727423c40f4b8d837206f45d94b8186ea20aa5bcc6c109c12cfe181830d10fd115e0b38456966718ac6b54b138d6e3eb2536c5812311001e15880071c0d21c643a859910e1216640f80d710b126963678dc290a32144423861310a9192e341858489f70cac17b449d817620c2232c0bb10a10b0e1808f52839702740e5822884cb18e476241d383da1702044c1d31cfe12741bf905904760d8419f8faf14da0e7416182d1059a0724727808917023d540db84fb1a362e4c58981d5067e05f41b0894d1382276c7f4864b0e4227ac78386b913d9075625284a908e5010e14880430515074e0e9837f093a35cc1b08d8f047609946b081d5009630c2132c1d306fe08ec1b0849d0586416413282d30a4a031406683fb0b4e2e5c5368b3317023d542a483ec83a712746ba837f1ae608ec1b08d8304ce074c2328bb901e22f022a1c5bb0d8d11961b0823b04ce0dfc24e8ec90a523fcc6c78b5b1c6601dc5a342c3847612741b0837f058640d473f8348858712741bf905904760d841ce804914da26946b081d503920b0c165834901123d5473485e91c2619ac341817316de2de45c98b8d167e150c2fc82df08c939a61bf823b134a35841b0849d05860d240448e691eab01e403f828a9cd308ec4d28d6106c20dfc24e82c3069202245c083f0934b16e44d248cf919e3d5410b8e689eab2f2479cc21b193126961bf849d0b2a00e46b983611b1e0124618449d86fe0d841ce83410d261a541a28073059e0b3424e8b6d04ce14944d2863d07f61a142d649a586c20d0403982cd06fe0d1424e82671f5e0b3c5b685250252)) (q (ReplayFast.packedGroup 6 0x9a42f485d5003a06b434186850d6a21e4186885919fa326467d8ccf19fe14540e085410b1217e43fe87bf0f9a39d2171c7ff003a06e423281b70fd2081c27e84f5037a16146e18685061a0b3c43c401d803a0694171801d037211940db87e90ffe21ac23b868501460cce23281b9036e26f46de82b310750b8e17181b908ca06dc3f487ff040e13f427a8507037a0b3416781410d0a18f42c286bd0d76224444c848511250b8e00e81b908ca06dc3f487ff0a0613d40dd850706560cc419988b10e960d9c1b4882f05c6226405189bd061621fc7bd8e97114236f2171c32b066622c43a5836911360d9c42581b908ca06dc3f487ff037a1a0c34282f905a621fc17188230b3215f444b42e383720b8a3a5c32b066622c400e81b908ca06dc3f487ff037a21ac23b868305f221a46e14477803a119444c80a3062226f200ec01d08ee201c5d9836301663ea47628595170a204a23bc7ff003a06e423281b70fd2081c27e84f5037a1d2c1b18e690b0a1a0c34282cf073222c45ae885d02ee11da3a5c01d004e226c40e802711361ffc0dc8465036e1fa4283886b10b6207c5c088990e960c4440b8cb4970306e423281b70afa1fa240fc7ff004e207a00ec465002a008c00e884b019e201c05d88629143226444d861111211ffe3ff8464908711940dc81b7193a334c1048cf2902f11940dc8cd9041233f20e3c43d0076071a232c46510851d2e44c861310d503a64508b810e9603a440b4bb3837606dc742801c90eb21d40d14baf89723a3a5d2c12918b9207e364881f0d992e1e186831310e527b61048cee841b350c673820d197127ae20c919693b712c474749d7870e22e24dec1b9036e22b2110c42709a60f6c11041538d720d940a949718bea16342fb422b84620114115456985e20bac1a440a980be02a42b448a585463d4239ec07f170d071e08b81c688db194c15282fa874f10a43ef427d8af24192135c03308d9031e08b82df02a9010e0ce83831efe08ec14581f7018e0e9c0658e7f06920d8c5e389cd04fa0e0c7bf823b0e7a2f1c45289ed04762f1c4f583831efe08ec14581f7018e375c5d28bc7137a46644eb8fa713b613341ba83831efe08ec14581f7018e032c73f81f9178e41d40c8814709820bec32983ff12e20efc021826a914b08ec5e3894c84fb08ec5e388a5129a0e0c7bf823b051607dc06383a7019639fc1a4834b1bae2e9439e8bc713da26f41ba827c924f405420048a587063dfc11d828b03ee031c1d380cb1cfe0d241b18bc7139919ce3398c9e874f2d7c34b83831bae08ec1458695114a147419983a7124e0444897492787061a545af8dd704760a2c4938f7f174a2f1c42e89bc818f0e0c19682a3054a031c1d3473d870608ec14581f70d260dac5d780c702fe1cf25d7c36b0d260e0c11d8e7f0ebe0e9a5d2c3671e512e4e1c1833d054a010a59fc383167d1ebe34a87ae84bb01cc12e49f3866a27ca592c07316492e460398ed0970f01cc75d4b83837a389a53fc5e514fd2cce2618b328b830df42e046f986d21be25b6c4c521650d1619b834496bf0ccc5b643b583720ed2396c5a71fd50b861bb82e086430c843964b5589fa2d525acc4d323412cfe7c88b5e93bb0e0c4ee4b3786e63d7a593cb4f17f92c5619f91bc86370cd480142ab86360aaa550c4fd166d29b61ae906e92e346ec7724345868a2c5246fcb291af206040bf83dd019200ac1e08e0c8c130a9430448d9884e3a0a228c42b08a1234606590cc91731a4c55048b19eaa007215ec30105320af2445c35106ea132c73283930202359a444c3510266317241ec36b1bcd009e762802688970d34282402781fa005401180cf098a03f4225883d12e2222487084d70d2612ac0138507111637f4219488b8a0613f484185d3223d222641e844b1bd522162598d5e90db109c7384869967e21ac183886890c706e40db8bef17e208245f9482b87a2386a3a5c37310c5112e7d686bf1142068435d80fd0a0613f422585d30e963eca225c1a1170221d427e8507105646d41a8876d0ede358c38a88850cc2222c4368fe911723ee40a3817703220634247844b030d221627e81b90a0e06f41c1888502ce197c17c4885837206f46a948759e6e207a41ec1bb036e0d94133801c906b0d441ba863fa31a0e4a25dc35106e245c441a914085ab3e2438a83211dc5068e16a88210346237c25d8375176512ee25c84f50a0e18fc1a883930a621dbc24e87150975208646f81b903460b5441e832b237e06844108871836e12e41a88393106a14c2430c351207920761b3881c90af0dd46ae48358c161dbc65982d28347068c16ac81f11be06845c08b9309722344790881d06ce215a0d1c2d50a0e13f432f88df11b2068c46c81b9037a06dc18782f9106a21e20d1c4b9037606dc0d1885710e21c543f78b9d1f561de4059859510c221e2438c3510ede3e3c5d941a389720d446fc881710e21dbc7c781a3105521c625c81b70e2a1fbc83c87770ef204a430582d310f10b561a881bd036e237c45c888b11b221b41b88e4d22821db43b7860b0c26358c38a88791fd241e4415812905aa0d9c42b8fc50346205a436c88b06122362430c36704dd21461a98ba50d3520d61958834906720cc42448059c5a2012426c351108f132c25983910cce1db40598d6303260344089482186ea) (q (ReplayFast.packedGroup 6 0x130c45884cb04ca21ec187906109a621b2238c31f0012002c45884cb09861a4c45884b311461af4469810d09b61edc38a88c3030904364588419021a2062005c4c306ae099443d40099026002c004835110b5002e409837510b50026409831f03161e8c42d838b0356028c004800b08e20fc43418848801722c425987a30316204c42d838b0356028c00591090309002e45884cb063e1c4c6b1819301a243c2004c81310b60c7c22c88b1099612cc1d283a300161c4c38a8d630ed21dbc0c8839100122e52005c8b10966061409487a30316204c42d838b0356028c81b881310b622c46ac8d630eda46ca004c4e900160024273867505be1c44326485b910e2122409c81307423452421c1471085212645888d511b5204e1e8831f863e1ca644c88b0863f237c46d88b1099612cc1d283a307660c7c24b88130e521c743db84db1146216c1a883751ab6051c42481291076206218fc31f064a18ac1d988b111462e947ec48e3890622c246fc8b1090622ea461c1291ef115ae31988c2834715ac0d148d79162132445d48d5890a22ca466c5770bed232e81c8e1f0c5a068c32a86888ca319543288026918302cc2ca840288cb1a4c0be911321c213142d784ab07fa10b4217804d081a119245ec0b321c11df61d283a30ef922c63d188ca860b0a641828f88914316dc3594875898221d2388c71102a9027604e82550126008a00bc4271e06459c00b8dfc913b0edc403489b87ba076a436c14710d9226645d847f1165225e1e981749127364c1f483b9081922462dd8d8c911b0b8c78148878d72228a397c0eb0e5d037607180dd004521fe3ef842b05c51df683c84b90ef921e60cf882c90eb3afc213818102fe21cc0b283dd1e1121ce0d68fa3004521c631c8d8a821b2ca439780e7021921ae35b919290d33624187912890bb0a740b747a38f46068441648559ef6165458d8dfc9067216434e47a390661e8c25f88a30d7e3a223d1c375106612fc34984d11d12217443188bb07a20d448da87a31ad21db43b784a90fe2123c6b187150f62063442a81471f71218e2668b9e90bb069c40c80d710ca034441984bf1d121adc46d84d11e0610447d988bb07a6173c42e8481116521761db8f7b005616d47e885f890b706441ba88a290b316547bd48339066238242ad0bb0166100c65b801c8f470f441ba8bf908ea051c0bb8167031a0fc44468d630d061db43d188da909718442984849874a0e8c24b87290e3a064c0808186906720cc6b591b4908704a441dc0a302f520ce0d488a2905f0d847144829853a44640db8e24904f153c013419b81da066a411ceb7070120866a18be9041e33ba40fcae516124664546481d853a36722f7c23b037217bc8034817839238da409c3a3074a1d92407c35f163920262d18026900f15f41f9421f843e2a24570861916092016265898a9007136c26589a1100312144c547ff8b6636ca3fecbe3041e33723d8c4d1081d1d2e20c8dba82a7126c2014015802a054a397c01511bd005e00a80168887005422146a9802a3872327c0150c9d17e600a8dde8b8f005441344f9802a13e2280c0150a01032600a80c88b4300546184513802a144a2cec015164d151600a872e8a3300547974509802a2ea2283c0151745140e00a8b8a89fb00545b543af802a0eba0b4c01502d113d600a8b62897700544ee449d802a2d6a23bc01516ad119600a8b52881b00545a74381802a2762199c01516810b8e00a8b3a81db005407641bd802a296a0ddc0150b4106e600a85c6836f005447141ad802a23520d1c0150b3905d600a88cc81d3005445e403f802a1ec2015c0151139009e00a850880470054015401d802a16342a8840d1e5d00563ff8465037206f40db87e9003a03a419580270626008c1b480151c5a0be434188d710520dd44384015836e11940dc87e90a0603a4013802306d21ffc1b3882f002a028c5e5801d060e0c4c443857d1065009e00a8dc308c900563ff81b908ca06dc3f485070346009c00a885b004626f464c8ccf19fa0f941f3884319e201a42a38439007e1dec70786651cc631c467f81750d06115424e402381d20cac00e838b037211940db87e90ffe06f4189830d10d22e3443940158346009c074801d071611940dc8015037a06dc01183671042033c43181ab017638b442a8849060e12ea0d1c01d071606e40de81a3102606b4410887103560dc440241ad8346204c3ff801d037211940db87e90a0e200c42d830d137a326467e83e507ce14643098f530c32210c67886830a8a33fa0d1c0e90ffe00742328015036e008c354836906d6200c0678801061a3cfa074c7ff003a06e423281b70fd206b407481a30d0a06ec0138803061a0ccc64c8cfd02f20e020ddc7ff003a068c43a838b0d9a06e423281b70fd215f40d1c01d0376009c0d181bb004e1ffc00e838b0d9506ee0db81bb037211943f487ff09fa081c27a85850bd609a407481ad003a203c401880106263842074c1ad0ffe00741c581b908ca06dc3f4820709fa13d428381bd059a0b3c09481410d0a18f42c28351004e1aec0748c5d101106b63ff801d071606e423281b70fd213d428381bd01fa0b8c0748351035a0b34167812902821a1431e86bb014626f41898c5d118106b600e8465035a028c5c389bc835b06dc0dd81b908ca1fa43ff82e30bd6) (ReplayFast.packedGroup 6 0xb8c21787d703b5234e2b88579004d230e1ed865508f1066e1c3819a917722d405848b985460bda459cdd303b522160b38ecc82b705940ad486d87a2046a0adc15b0045216e2428abc907b1afc8c985e2905b067c01546bf8bc600ac35f8af1105a178c01589310d7a067c57b9181083236ec512482d8056178c35c86bf0b762bc47bd8e488fb313cc78682d28c9307b45b345f3837217ca16ac5a3036d042618782d51df100ae4988109158e19242f187d910b620f405484d1132228941a88d5d236a20b4247876f1ad21c54068818308223ecc09485530b9e00ac7ec485b817628923ecc0a909a212fc3498d8b0b763e841fe80b3019a0314295883d0c4611240bf835107261dbc38a87d91e3a2a8401347d993221f6424790ba907b02a41a883930ede2b7438a8f18905b02ec1a8882d14b235748ad8b3709221dbc2ca87152306060c1568a868e5b07e43fd4649834204260848af08bdf1ad41b585b11c163bf430e85ee88ef382423b41098356192456381091262425452c88851449192608485e3158e192430081aa8c9320b42d784c5080602cc32446019b1620f4296836b0b5e3634025823b02fa216c1c38ecf11723a8430081b905871cb4013410982122bc2156c741069a0dcc11b82ad18d1042657b85e31262106445982c3144a106425986e5021235744c880d1135a21b2161c36b117613148c985bb1b161b3c6f990cb0c162b7454386e50586264481f8aa491770dac41691930b76362c3678df30c5a2a1c1a683930ede1c5483b8adc9167178c4988f71096636ec26d8a0f0f6e0dac38a91930b76362c3678df30c5a2ad483b8a72916303444d648a985ae0032301c603024610ca2dbc5b70b4a009a451c41909661bb2432c5590cd11d561ab81868bc72bf42f181a90ea921262788eae8f47165484947558bc62b1c1a981a1015235b22f1c5e307161d522f1caf103562b1c3d189310bc63754424903f10d9178e56387a312621b342f18a251faa2bda2f1c23b0bc60e1c1a980f9207e3b84436817302ae276c41b83930b2a182c3b788651e3a1c5428b8455173a10a41e083bf01662d5401345e392620d4c81f886d106e0e4c30587730d1e1b9c7f1855d0b7e2bdc20c85e28f471e8c578485987761002424c4b11aba28923d1c75510921dbc38a87ef20f243a4094860b087a3f6456e47558eaa2b1c57887a310b2228c49885cd116217cc80588a8916324c4454904b16fa182c2ca85f11162455c00f48a99442121442a8a1891471b0c2e6857d0be921663d1808904760d8c2d987ff04d203342e688318e6a3b9c5a347a395e224c4418819f0f4612c48c084db0f6e1c547e28a24906312c41b1819f230228fc3db84db0f47106457b47558f462b1c451819f15e224c43aa883114aa27c42428a4910b22df2418c8a9090a22cc75e872110622892459c855130522a64c688a914411d5652c83630b6624c445988bb0962264454387551d7922ee4c68a851d7a46643908adb0e2a1b6636c8730916716cc45987211d7a3dec80c48b38e2a40ba458cafb144a3f5c54348a395e224c40cf88a29153222c75e48a38efa228c44c89f091470d7c25888a31d7a1c843f7869b0c16445a451c953113344dc88b477d8d861df2414c36702fa0a740af8385135a41ec28488288f4724c4563819f0f45101680a8404911b416c445ce6b1ed9221e10d8bd28ddb132c3768ebc8f472bc43d1899090f71b0488e487987720ff2436c37115491d7e34a875e81530dd44c84009801202a23c3c0090f0d1b6e00486da801b002400646d380121b4a3dfc0090f7d1b8600486e08daf002436b486595f6184456e42bf86c60afa34fc4b50c321a7a42dc38702fa16cc1b3823b1f7a3b247f98b5f019a06e482c89a8909314f452c482d86e6296240cc7b70f7a3c7c85e46df8afe1b7a409c6c31cdd1b9644586e48fb329646228ac68f471e8c57e47b9854a09723d1ca5911522bda3bec5b31bf51ca638a90bb01661c4626285bb0805193631c83690f4e0b8c22144e9a32a464a273c3730f7111c62d884d702fa362c26291c51c1214ac206859d07a63a921d2ce0b0b6241fc312840d0b3a15b42f643a38ede374205fc05f01b21c5405f43a18eda1fb41c8867b21d102fe004835f097241e40c38117006a02fa1cfc6bd22010c7e40581aa857f1b0c3c0410d87820ffa004c31f109200240be810d0d26130c15f8c0911750afe18f88e311b5043615f87a3063e1b2c470800902fa0e840868b2907a22ec218fc2bf11460d4400488b1063e22cc394908302c221941b98c5d025204cc43d8ec302f6027c446431f857e228c1a888b109660c7c432837307261dbc38a827f030d0c7e0048ee101f20c7c47083258c5605cc7ec431f9e060432004c00910590afe0048878821b235c45884b3074a0e8c348877d0ece04a439487f72065002e05081128013002445884cb09660e941d188e10d220d7c24b87670e3a1fdc0c387770d3a02cc3ec85950e6222ca004c0090016130c18f88b10996043446d88c30f5621ec1ab84c3116212cc1cf83a50746061438987150ed21dbc1928bab16720afc226912b1145043600487ab10f60d5c18f88b107662ccc451812906ea3172005c009063e1a4c45884cb0966002c23888db16661ad409488d3030a043418e447188e20dd418f80090016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaee1ad8e928573085c33c427d86d616c4359423f86e60dd44ae422186e60dd44b0421386e62422106c36901d21aba0eac40d1d5906ee2698eeb1dfd05be71d85f8824328540c340d5937a0d8c06a837f0aaa0e7206ac0d5002f109c00b8e8281ab11f447580d5037603544de86c308fa23aa06ac1d501aa134c09086fd21de059c784412182420754110820d11b205bc0bb82128443048426981d5044209f441084fc824303544de836307320aec0ea84d309b20484363869310e9083623e80d511f1075606a81d5137a0d8c877837d02ce43bc37e82b883ab075411f847d01aa26f447c83d102de084c1068177013e11e488f8e3b1cba2ed40ee43398ffa340211fc47d01aa26f40ea819f11f2134c1b183d11b26104488f86550a9208fc37083d913da1ff489942ed8e4e43ba0eac9bd073203541b181d505771bf4877816705730bb4380911e83ab26f41cc84d908fa03541b181210d8e1a4c47c83d102de335c3f4809502ee027c46e8e8308f2126c216842f223e22d472e416f81aa38e488f4121937a067c06a847d06c63c0c88f88f90242335c04a81771a32230c11f4121a23e2cec78140d581aa26f415d833906762ca44de80d5033e3c0c7a291af09a60d8c3c083d1014a2d7c1f8807522221b8420740d5937a1364781816f06fa03540528363033e048415c416f9e0626f40b780a507320d8c88f83d10f1639740ea8229046207340e4857515f905be40b878b223d03561b1837d02de115c03b81f52222346406a88db1cfe1ee20b7c659032a05bc17e846d067a0a8c03b81f500de2d8a23ec9bd0aaa3ad42808555232614b44de836308fa067c781806d1c42447c06a91111a322c6c6fe89950b66396c1ce863d02f23c1223ec5550a5a26f41b18b39169616cc56d85f7222241243c0807900ea11f4550842d1d0511f626984f10a42364423e83fc96971404296911f07a22d9a56dc555143127662d991588a0326f41b185550f02134c781819f235e3d141ce83390676146c88f80a507a21e2c1188b5f0dc201d4280489b82ca226a418cb5708f11eb61eb85848f23056c74146e18b1a15243c840d59c06346413340d381aa034c3704555937a0d8c3d6823b011215543ff85b3019a09a441887ad0b9a155626c89bd0a5a1eb42aa808904760d8c3638693098a2e6403784d315b515567198b4b0aaa2d6c044823b09a6173436389d9098a2e6445081ef11752aa60fc8aa88a8716cc2a142ed89a611e423a88b305da1564254906c916b07a445a8e3b1d2e1aca5b4c42717890f5e1eb854b08f12d9e1f883eb0a42384a3d6c9bd0f5a0f4426983631e0601b40cf8177081e449488848a58bd2447a23ec49b08f91eb61e888a50f5a447a452c8a50a5a136436383d1223e362c72783f096bb13c46cb48a5814a2292554c65d05f9229678189bd0a5a13645ae91a70243067c21383630242059c554889b0d8e196c32e85b7222104860cf91af084e0e641b18e8317f201d40ad90fd2222346445281811b06048412e4b6391b614025aecf03137a0e64296836309b2067c26982b90b66444403c8b4f0bd2103a15ccf45235e447c1e882b902ce2d740bd915102890ae62698f45235e2d7c3c58e5d21fa43fc0ea82b896bf05ec23c814516ea43fa5aec54322212d5e2168660968313cc6c14b3789a621d2304c42d0c11229611982290aea376215cc2b908e505ae0b588a48c13196c3044501916a1402296c9bd06c62d04880852c902f0294503452d9682464c5a089bd06c60e7419d84d310ea2d044de83630f0214b487784d307a2364c0cf8f0301a219542b888db16ae444403a91332262320c8128cdc8cab1a341f88655012a236c888452d8b061a3440b868d0d1e2cdc2968e3696b71a5446d8b5e89fb194427e868896af3c0c5aacbf907b2054a4f6c3e700da3464200488791b63dea410c69710e9083610689ed0422085c64b42139042221c5f3821319cd27b64f68ccc969f01dc036823096832d3c5a04b5384760d8c78a8db2969f134c1e8911f1b26173c24e88d307720fa25a0c9bd06c63c0c59c84d307a2364c5a0806d2222236c0bb88c296833c0c59c83d1137a1b0c1b1911f07e22cee341857107b208fa59cc19f13792bf657e8bf88fbb1f74390411d82fe04720ddc4d30afa0f442fa85f71b2617240dd4b379aee2dda1eccd1900ea0f62599c6510d192c9e46983f0963709b429482668ba71d7c46d423f9cb6174c46d823e8573129c15c834895fb10b415c907b004d2bee20c8ad095ef2afc2428ad484cb130c1324ae187d2011c1f84add86ce35f256dc8a106652ad624d83fc9543134c2ce840d15412a960a0916895430f6c2074a8986e225d2542c4c50a8929ce06688ba94b72afc83b8a7a94ab2a5c83b8aee94431ad48c949d78476275a50ccd21182a040c5f1489389a60f442be8893223d27c655f8a7b23322b5a4eec9dd125d26f626c81ab07a205846a38479085a10bc88f8f030aa226f417149dd922a466449f49d9819a1c424dec49b11b6033420149a985c622ea450c17f22b918a61b586291141260e1808b68917722ec0628022847f08fc13648ed8b0202948d248eb927a121449748e389363b2a470c925127e24f45d0892e91bf23ac24288ec91b716e42d38026917722ec01144059e261012443c8871041235e039910c91ab) (ReplayFast.packedGroup 6 0x2342493c4b3124d269626485d50716136436685c50d1212cc4d283530a0a25a24d2c93f124f0d4428248d18832139e1a884b309cd21760be885d14d627dc7ea890890bb0d4426c85d507161b345cd837307261dbc38a876709623c8441b89011e9e106421e8df7143e2ca40154767946a3db449f4425884a28ec3b388290f9f171c2e28a6b0f9e276a3b3c90914d61d9c2f189f716fa1f3e23f85951ef629423b3c4b110ba17146ae89f6884b23442e384250ecd1cee329873a8ecf0dcc54b89db0b2a11fc7bd8a828d1318cc0ec8ed30d1e1a241509186884b109446885c7127e1c2642a8968884b23442e3836704921c242128b0e8e130d9c1248927084b14f43b7871509620dcc264835308fe14c44ed85150eea1db43488f4f1e0e42ec14b80b9016a1d8c11c859b0f9a1f3c3a687090ece109409a49278b6611fc7bd8aee87bf135c0be814121b2418c31984c10f4e114c1d3906b00e626a443f87f107be1672468c8d1124e24e24b4c47f125d249e49f837313b6165425988ff07261dbc38a838b217602cc398892f08fe224c01548d191a20e2c4fc886f0ede1c547b68a0491a323441a8886f0ede1c545878fc5145d23461a8886f0ede1c5444985e308fe12cc6af8d5b143e04a47e948c18d6a131459a42578982095a439c0cb0b66249c4684827898221ca3cfc84908651d1e0ac8746817f0dd429e876d0ede358c0c980bf03211cbe1ba8b4a8db33c4436c47178026003c0b8409b81362daa355c21f1a9507f60fe82f68c3b154401345ed8986188c13e400b8016170606587108017002c51542c18162008a005c19d0582002c2d7918315ca12dc8408acd098a432c5838fe10b822aac18488bd0ccd1706160800b0b5e460c57284b721022b3426290cb160e0a742408af11d86059c87080b3019242ec798871514c215163b791c089f7173466a42c180160b04249c5af0d6a1314355861d222610342be85ec858328ac160800b091f16bc7bd444181be3dda1aac32d09f504e615181391e350b060d28a8d05822c1c555830515c90b065468355159a2c1c5728a61061e185424082c10e9e2bc44f1829702ce3e5a1aac19d21f60d545668b0715ca0c3c64a4247853a091c2c288250a961702186c6571eb90b0630a813320ee36a4160400b834a2b340058a2a836b0da486589a480a319bc46082508017002c0ce8996801701441ba838b098a0d440da800b22b61dbc38a830d098e123c0758ead030e10442e785d1016608342a28cb70d9e40e42fc430d86ea002c8ad876d1ac6064c0c8876f0e2a06d4028827306a203f4463826515ca12dc0c2818705ab045c0988008801706d40288375098a1a4c16a84c7151a03ac39788a108222b941ee8aa10192002c4f142d5836a01441ba8351151a0c3455582d501a2468a186c3750d260c041c68b8b0edd0b565468693061a0b520dac05106ea131487981b522b61db46b18193032203440a38af11fd22aac1c1829d1d9a25a489a81e503f218b4743430d86ea41dc550871313c6358c8738968836b0dd48d180d100a206d45788a8d05c32dc455541b586ea456c3b6876f1ac61c540c88147151a25a44f1907715ca37f418680b3170101460da8375098a0d4434984d31142209c06880e101ce008c064840307fe16541d683c100a211040298a8d06d2456c3b68d630326298424a823705c23a2c555444186ea2e54247849314c22b9411b907702661c6438b87150e861e7c3b7866f08820acc1c64b9586ea064c3908b8b8e2a41dc16a482789a63ab4208816f07ba2e2a16acb3715c906d657881b515560d445788375098a0b541b486f9053a209c3168e0121960b3c0948595037e456c3b787150e82061433784b7046e292a413cb0709022b9216ac35115e213341ba8a8d172a2e8c8ad8a610c560dd4262876d0ede358c0c88147055a02cc2018cb705aa168c17e8e77104e1a2a156c7150b22060c24882ac85ab13142018cb705a92e8e1ba8ae51fea41da5cacb07151a0e2c367830f1a012e368a78190971703242014a858b6a2a125c3c237238228f43374b8185522f0a5bdc0a10f652dde07380228cf304dc33c4b758d423d02550c35115412dae0488022857b04cc15e4b63826e04f401142bd8c2a0af25afd02b15192d5e38f8fe8969712e47904b4183922d0259dc23d1e652ce65fb8022871f0e3c83b41b59e46104a0d9c1b3036a1d8a57ec6dd00192b6e1af8d7a954341dc1868ea284db09b43904a8989323cf24f9c47508f210b46c89162858b0b148034787822e1e1a4dec613061e45f24d7c241004509b638a87ef04d921d61208874932b28348e08a4091bb0cf419782d091af26bc14a48cb8b9e234a45ac0bd0011073e0e7823285f307b47ab82f9028e2dec4f94875870638a23dcc5cd1b5e21d22e5c5cb0f7121d60758f4c907b03ac7b1482f81d63ab2410c0eb0b9a3d32136c35f21b62e7409480b305a23f34136471b8e363da240bc3970d151ff60a390f08f7315b42fa478b81d2406a0b7ce5b02dd1cf616388d68c930e0c324467986ce3c9a32ac6b5119518f61be882e874f1a541d340078cfa001a2fbc375151117be87285ee8b8f035441e45558d023b52296cf9f0e79074e1c181d289f30e0c27c43978a560e5a12bc35f04ad14062c685c689fb0dd4830447d86be4632003c217000d)) (q (ReplayFast.packedGroup 6 0x7c1d246d98e2a1fbc36c47dd86be1f72481c19301a23c0a398c0ab00450cde26983370e61204e4ab848512a115362a6802b057e0f7c40989908c7f18fc7a748fb828e20ea470cd63112b22540bd443f8fda1fdc6b186e9032210fc83c46ed88321bb2421c48508fa2be2409cac70fd70dec1a88f4f072618fe3b68d63108635622a6c42513490ef621384d307a2028c1f583bd0f22038420844259d860d1e1e880a31e060fac07380e10a990cde1a38b3685ab130456d42bf947609b648183df05aa0d84212863f034a439415f881301aa171c19a833706de46042598a6b12c229047f4814f04d918fe31f842512c229940d284cb0962171c484841909b61ed447d8d631fd229023e7c1a50b8d1e9e1b0890b03b110964fb863f084a069444c8908884b18fc4b081a50d32132c212463fa1a229aa16ac90307be0b543f58367148e088431f87a714820a740ec8a508f4f240c16a83df0fd6291c11088e10f9e18fc3d3856b14a11f3e31f83670d321f3c14e81d90dca24123d3c375099641d46ac81931fd2051c0688a491d6e050431987a713de05ea3f5c2d512060f7c26c89f921b21fac3198e5f13f61b7c42f8dc693f71a64366909693f3238416a8a47106a2942470c3df12c1218686c87eb1cbe1b7c42fcb7b014238d47c342d592060b548698a6a8a9b0eec01142d5934a240c1ef82d50fd6436472f80a11f0e051c4b08a4706ea218216ac3df120625844d2854d149e12cc07e8a4506ea217c26588e10eda1dbc6b187151e9e35640c982d52175153652389f514b218b41b491530b6a168c2a649f588fe29422a6c3752072194434580270a9a11e40a3886190c23562488c5710d15240e5348911090a240a1d1c715074518fe1a9863e8f0f017c3c3818493df024445d491193de299c24184851222295a4f7c9ef14d2120c52c49ef94d209942428a509363298c2418a52934b0f7c6e34911954a293a487c1670cbb197417e855b08f1242e19a90869207215452848fb8f6e0d8481448ed806a0022470ca45082627d2212c90913ee29944f58a6a87bf0f7c21288bd833e291a458c19f14f5221e2418a8e90b3181c153468989061a221efc19f07be109453d48238962106440784db0b2a1edc80290928fb310648e547a3973a3eac05987a28a130e9c44343df833a10941ef819f124a136428486cf12062b42284cad5090600ac4768509153e273487791228a1305841c289ad1b4646fa1efc19f084a0f7c4928ad1083212cc2848a1701aa3dc426d87b71df6434c56b45099faa0aec56b859506d218b48a943df884a14242e383df0ecf11fc55f4509924a285c1ad82371eda02ec38c874304a206fc86c8abf124a11fc015865515ae412c30582d31ca214246ff473181c6447a212c19d08491a2623f8a808b930da4398451786ce1a2209dceb70276048c28b40e38b920e9c2068175077e44fa06ec0e301ba1ca606488588c9b13142dd81b48b8b0d3c8a5423d847a02c2212c64d14761934484864d084a17143ec84d702fa22c420c88e114c9171632687290ece12cc4fb8a6b1aba37e4825836f0b8a0c4c305861102be26c47e5882314a11ca62128a690c9b1ca432689148e5323ec212864d0e521d9c0be869306e60e2c2598d5f117a249c264802b165212144fd4729922212cc1a88d5f10de2804394876e91f7193448a864d084a23ec2e3848306e62a4c29e89db08fa16547bd8a8091f719342598d5f1409193647d864d084a0e2c49e8483090a00ac132892e91f723ec32684250fb311c426c80d509ae0da4349817d098a16ec6c591930e22460c3128f6509562c542198349026e096c3ec48fb89661094326817d09ae23841c584d90d9e23ec481c4191a4123ee6af8a2e91c313141b490a721c2332c00f884508ed23461b4838b09b21cc631c87ab19961b3a326c4250c9a24fc1b9838b06a60e4c3b787ef0e2a276c2ca84b3217602cc39888e08ecf120c2e3464d884a19342e380d50ece0dcc258853d0ede1c544ed8595217602cc3988e488ecf1d9c241847f15d51d9e24184c906e6249c7748b0a8c9b109432684b10ece178c2418d5f14651d9e1b9864d106e182c258835107261dbc38a876710ba212c7e28a1e90bb2bb477c8a328ecf0504875466f9eda28c2326c37306a20e4c3b787150ecd1096212864d0cde434c48a466f8c9a109433790d3147519be2e384c906e6249c8698a2115211936212864d12122454316836906e60d447a7839302521dbc1698741037e240411b91550cdd1936326842510ba1064458c4b313ee35748e588b10b8921761b9885d09663574502485d8c5a0da41b9838b124e3d3c264812900560b4c1688ec302c20cd442e464d8c9a1094468890f0d6a0e2c26b84651fca00ac23f890a91a324e41c586b50caa1eac4b4802a8c9b10943268a3b11822992326c4250c9a22f625983511abe21bc4ff876f0e2a22f485d42bb846e0aea326c373071612cc7a78d5f0252368414f88d1005611fc460864d143923466d0829f066a18b4169816110bb05ec0228380884b109442e88fb0b8e2344489847f10aa242a468c8d1147523ee212885d134a23ec48989030daa35bc8e049a5884a21744d28a391faa27ba4d2c373134a12c47908a04934b0e2c4fc886f0ede1c547b68a0290bb21742e380d506ce20a44d248d18992) (ReplayFast.packedGroup 6 0x11fc49890391d860f4488f828f11960fc21ebc1a5125e0cbe265847f12623b0c19789390f3216644a88b8506f202cc21f8fa50d51091e26c86c710ba23ac12383d706ea163c575915b08fe13e4421458f890a2bba1ebc85b15a5091e26c86c710ba1094561872f048e2b9c23f8af2848f12142418ad8803f0f5c72482470dca0f5c26c8af706c2007c3639100803f0f5c12386e515ee0d848808ec3051e007a1ebc24709660f5c2c745a188fe287a2c7c58f146a132c517841909b61edc38a87ef20f21ddc21e8a1e8b1f1b944058a1689e70fc4290849c87af091c1eb880b099636ec20c80fd09e6178c23f8ae889e7091c1eb880b099636ec20c90391d862c3c5be85951e3a13ca283c28f07e10f5e2658dbb0dca03f43b385e311262bea123c01112b200444d184b31ed21c743fc80fd048e0f5c405801116fa1b542ca847f1e3a178c81c8ec309e70a3c1e88b2687af03f40ae439d8bee0e4a197c6591109091e00890192242204c7ea88011332173488f41fb83da46fa025c04b03f60cbc0a091830c7246dc16941fb865e05040fd91690bc507ee19781fb0906215449d41fb865e050402583d7073a05741b081fb207645dc3058341048e120c825866f21462aba1cec3d7065e050402580111b8e0d848e6903b0c1613cc241839c89e7412c4cf43d7865e05041eb815d03f640ec3058499002e178a24cc483146228245ab877687af0cbc0f2804b0022253c4ab8361090647341cec28f0bc50cbe0258e491d860a3e269809f07a20ccc20841fb86c207ec0254247966e178a101c01112b107ee14e917e83cb0e2c0ae41978c1640ea03dc14f09f9012e26c80110096163c34987d3048605cc147819700f6079466b83d70b0a13c431b851d0cc2238c6bf41e594f20cbc0fd8479106244e48b084990542079203dc04b02823922025c4d900221f4c0d5837f073a136400887d30b1e065c14781ab048e0dfc0bd807b1d8605941018cd722de384c025420394f2080c2a788cf1cbe0fba123c37f0d260a7445f8f251d16091c88c862519ae00a4396428f8b1e136400887d30b41065e2c7869309b200443e981970282090c72484d903560dfc0b9813d026e141c26989f307ba242a0cbc0110966163c0cb817b0c4e18c41328717028e209c4f3841911f1012e147828d06660cf427988dd00962dd43518402904f2cac4e04717928612144a4463189b200443e9807a8c4f13643e98e8b1cbe06ac12383f28b430e7c0d5458f82ba0dfc26c80110fa6065c779432f94f218c4101407b8e2e2bfc19a829f00f5090e14e88bf04862d8a03dc71702e22bfc8a4807b1cf9090e0c08874832f004426c87d302ba007c880415d89b200440d540e98cde24ea008d03f0021013e26c801f0d990046074819f070e05f426c801101f23b8487190950d9a0574867804f093a18846bb82d311ba3f2c5c8828a82bb3b840ae8157212a438c07c83872322242c19e832f0482090c27988dd1f5e37c485c84008023004484190e30cc6013c0cb82d303a212746f78e48832f420c3138e48809f135c8454011870e004407c8ee102ae05748c8832f009d0046074838701f23b8484190e3212a055c0ae858f12162f04008833d065e13cc7d78e5f2126209c72440e98d260da40cb829d02be22fc7f78d53048207e45b180e8832f065c31689af1f963b8487184f51b42433c2d08fa4935f065c3168369070e03e4770815702ba013a0cbd095033e136436790830f560da4349819692c3320c2318d3292a715f434581bd0e691a9e35388f092a3132c4f589188163090406f80c301611e2e53c8b308c63156423c4099846208cc0f78029013208c40118bb9172e07c4462834508621e2a27cc0eb1e0513be27684ef150912ee27c86310c4212ec1a281750372164a0e7d01f0045026604c81ce8be7026c8b9404f9782242c19e804e8b97172c0ba88cd0be5242e4d78bc0832f131435781971dc115d62ba857b004d189e31d86270939065e0be8196911b1a4c36340e9870e05f446280e905a120c6418847490bb0d8488047f586d216bc66586370c4a06e4776828f0be2153c074458f8b1e42e2086c4c101ce0384064810d00451b564c286d512a11f3e2c1823285770aec167854d2102217215dc54d0f9e0f7c15f854d059e0aec3fa885d834a178a3fad0d10fea069449886bf12c21eac56c47f589661bb40d289308e930d6c11b837b0d221e643f687f50fee1d8c3a186e9052e29b46dc818485770d840d289310bc61afc2e38953215e0aea392c58107e10b3e2a681a5111a0afc16783371126134c06a837b099623ac82d80d721521c8439285bf0e2a1d24721885d090a287a446c54d034a2232481c7870321223615f82cf12162a9406a84cb1206223425989ee920712cc48189390996416c3ee8b0e92070dec26586ed127e1f74481490b8a9a0b3c15f90d104ca12cc06a84cb121622344f7c6ed125d242e06a890b12722586265905b0e42121438a8f6d1459242e37688ea911b24ac4468a1c859f153415f83df059e069444990d101aa24164d1899d11e23f544ac42cf834a241406a836112161a4419b88df1026412c7b680bb046e0d7430587130e321d0c12881bf059e0a5c14e876306ee25d2485d0811345241606a899d11e2256420c84b31faa3db44d1871504ca200e3db8802874b))) (q (q (ReplayFast.packedGroup 6 0xa7c025800906ea456c04b876d1cf23ada04cc143053e002404c81970096069400484d90b9102660a1829f06a212cc1ba804b017a132c00484350552028404c8847036a052434d867b1465050e14f804b00123b0c0888143012f12cc1ba84cb22b61db43b78d630e2a064c85d80d10166044c04b80910162008a088c1fb0221050e05e804b00120a7c2138265028635640a38821041b02847c3414389661c846b1876d05aa050a0a4c7ed0fee358c374831a825b1edc38a87ef030e3d6c34e409981be028434983690f56460c7cc85e70bd616a433183350882026205ec00905520834096829f02921be40cb843504e602f20e8cb0b09062bd20cbc4b306a20dd426582a9028210d481d860b036a1a6c0cb82c10fd906d61238a2282930a7c1548009086a09cc05e829f0552002402581d106a20dd410680fd099610d413984b3029206d46ac8193032e0dd426582910f0e0e8442741d18012012c0d284d903a10a7e0968009009606941918855053d0c8e8088008860f12c41ba84cb1c2a0b061488e46832f050438e87f9032e43a20a4c4cb06ea06d40c98d590966282c42989ab060e052433388ed1e9d04467618141053a22fc0b38885155240ec0bd865b0c76044404b810f068a0b0218dc1910523358c348819303661e1a106c009009606940a084d9014204b410680df05220c6c1ba915b11c21db218dc375036a225206fc29d03da095445f8d710046037c1208bc6852312cc265829102f6051c14f831b0fda358c0c88379073e2a6218dc35d10650a7e562848315a50a465098483141d08360d281d18d9e1eaa0dacd630eda41d40a1ca311c9a282a096caa50011012e26c80110012012c41f81ab01d343640e881410c6623740a1836106fe0764150829f0259012e00884d9035612cc106837f06c206d418d85e30646012c26580090282120c14887130fda03a42cf835d0c161a7486b82d111ba16540e882a1037217c4111828c8523358c1488fe915610e7e2418a9c864706d4004831b0bc6120c42a8a308637083414ac33700110a4614e838303da095445f82f71ae2008c0a382410646063a123c4831461090e26d8483145a106447e420d836a004426c86c710ba06aa0dac009002213640ae81a3876606aa0aec0090c72050402581431f32435c46e833505420a7c0e8812c826b2ab43a58918825b1274199829081b7253c4bf88e912f63d9c4f5401f853a3e5a004c009003e287c23f8a24803f007c21f8009143e12145194009825a0024259801f06d2036c31686b503461ab4347854b0afe179418d8f4081b7004406d90191d8604d42fb8d5d02ba237a09ac3690d26090c7928625053a446474588bf0706059c55480290ff5036e06d8980825b004400484b3003e04d40da843f06d218b48a985a309de04b42fb8d5d1e9e04a46d088dd066a0a8401385710d1641cc432829501d623c20dac1350012007c00890d1130104d600880090966007c26c81350716406426286cf036a168c106890f0bee357427c88de826b0024008899d002212cc4c081a50d4e23c438a841910050026004801f118204d4004801f0dca392412388ea826b007c00480db026a2afa0d1c3690d6a18b4357849b0d5a1a1c80d81a2848f3b0c0aec5af0fea02c40728729004504d600f800901b611fc57b8655158d036e1b4839e8013091c00f82730552036c05e862d04e60022096c3690d26090c70040098dca12cc1ba834f0996456c7a7876d0ede04c4096843d1ac61c546ac81930b2200245c788aa81b7091c13982a902ba02f637284b306ea132c8ad8f4f0eda1dbc6b187151ab2064c2c8805f022e02f405b813501b61bfc382415d82ba091a147c48516190576139848508fe0572123c01f048e0f5c14790d115710a3e265874b051e434448d43d795d2132c3a5892f034a13e4561428f834a2afa123c01f048e11fc1eb8425051e069421f8ac0884b132c6dd90d115f50f5e00f824708fe132c3a5842507ad10fe81c862d06d213bc8a985a3004e19444884425834a18b41b48ac709de02c48a98ec32072168c01388d30be50f5e316836912623b0c81c84ef22a6168c01388d307b6141a147d0d1123d091e2428b0d09961d2c12381a507ad091e242893c83f70e0c0fd415d8dca0dd425984cb22b63d3c3b6876f026204b46b187151ab2064c2c881470012034487888b6803f0574101824702ba007c41a8a1e803f0574147801f02ba2402147c1a5142d091e51a815d82ba007c008824711de262423f8425131d091e0ae80111316004400f815d08fe23c40d28247051e25e423e80a922b50a3e0519039105e0f4427990a0848f13e480c415d848e0a3c0ae80a3087e12ec4a9443f9016013c3dc415d90160572147c28f15de0cbe2428b10851f0d6c00f832f051e05741eb83750996028c423843f0eee19ec57643d7884a2b0a197c01f08fa0a3c2098af6851f069447542478996007c2598273051e091c1978abd115e0dd4209876d0ede3d3c6b187151ab2064c2c8811711690cbe265827308fe0cbc1ba84130eda1dbc7a78d630e2a04a4098812d1ab2064c2c88147001205ec0518810865f2b1427c8922848f091c1978ae90e5e2afa197c47f065e03ac1eb872f0b1f3c0c56343d788fa1f7423f83d708262b021ebc0eb15a21ff46ac428f803e091c0d283d7125a) (ReplayFast.packedGroup 6 0x2564075810682870e541c9830f047d041e259804b001208848ad876f0e2a42ec059896f1bfa041a054c04b09b202a40d54135997a05bc3f840c382c605ea054c0a901460edc1f58dfd07aa030c064842b026904fe13f90ba826b459c1ea81ac815302a455f80a908fe163a084c71514b501ee180807a815302a4084813f026a287a09fc0a906ea18fc209413586ea2222093c68914f904260048a83001211fc7818a868153012c084898b009641dc23f87150ede36d478180a8821300244b2847f1e06259a083c2211e9e04cc4c540e986e6222206fc14502fe3a7a05ed0931b9d012e05e819d0096005c41640bd817a012c0be80de81c7215451a40df89ae0e9c071840f112e3dea05ec0df0992067405e804b02be0e1409c8381027e027c0bd40df899206740cf80df01ca03a42418acf0e96284a074c4b309920dc46ae8927090628b2072c4831279037e083817d033e135c02583a705b2130400484d901ca037c1b686cd173603a43ef862f072e3d2c6fe8f7b0a02097c20a81990691041e0be819d09ae012c1d382d9099200241ef8ee102ae0a9c0838915110e1d2c50241079dc205dc1c3817d09ae0e9c0cf80e506da23141db88d307e503e663b84611a1503a65cd817d09ae0e9c22c80db1a6221fc074896120e619a42ab841681d305cc68082b5189903960be84d70d2618ac06d887f064a330c195844281bf05f426b83a7033e0e1c77090e302ae0a9c06f836d118a3f6485c8f7a81bf438c07c84d7098205f4349862b08aa0efc28140db827e0f0422a404f81462272025c04b009e067c55f404f8966012c06d804f143e357c52840db8096013c2598a1f1aba0dc481f8aa2809f012c0ce892e8097067402584af0012014438c874308fe22c41ab80db009e20b40cf8e61148e249450b80d1046e02ec3ec810704a22b4404181c1234e2732027c00900a211fc458919906ae1c4c41684d5033e291c4928a1715ae2a7c11b830505320ddc56a8763092a1d2c0278ad081b7420c23f882c80970674025838b07be41dc38a847f005613543b78b13233204cc1a889951cc2034406d886f13ee29ac3ec810914ca013c53440db84263d3a025c19d071611fc0254051a0ee245477c8a04809f1ad4232404ba10600aa008c74b11e1002606d804b0552004400482bb07be013c4308096809f0aa400482bb07be012c028804f0022136436680e5012d013e1548009057611fc028804f009600441ef826d131643648c181bf0b2a2e1c4c040db855200241ef8dc700a30694028409788fe262a028c2a90012012c00883df012e01443d3890480a30aa400482bb08fe012c1ef898a809f037c025c4b301b6012c09382a900120aec23f826d00a20dec2648a15009e05243bb860b01d23f7c55f404f8552002415d826d06f6132402791c11e9e1db40948d6311f60642027c2a900120aec028801108b213ac319883f0146013c84b41278552002402589a481d347046c383068097036c154801100120aec13680e908fe06941b0829d03b2012a074c0db00220aa400482bb04da11fc07487a7034a012e025892e81d30aa400482bb08fe0d8406d8051002209b407490d903b206fc14b81a5046e0dec093869106ba1bbc3b187210e7e3fa48268a6d122d049e025893e81d30d84577804b0e92069449540db80220aa400482bb07be136406d80e90b4220fc36f885f035503a606d80510552004400482bb09b21b342d080e58c66425c41f40db8552002400882bb01b61e9c2d040db8552002413681a512021bb4517405181ca0d6c1548009057609b40088097046e036c316837b0992014486c883f230608340df8595028e0644390874104a501461ad823706f61d9c8e08f4f0ede04a43a082d3098a0142072c2a900120aec80885a081b70aa400489a5012f4344008c0db012e0044154800905760f7c09d40df855200241ef8958812f12cc15480090576037c06d826d0022050407480970906039441d864f1bf9025e241885515a6025c55740e98552002415d848301b609b41bd8011028210d42648fc101d1037e0d280db00220aa400482bb090612cc1b0826d06f6050421a84c901be3b4c30580e501d1044638f904c81d328c41af81490eed037e24184b301be03961bd84350992012c1ad893b029220ca06fcfc10931036e8088010817b04d45064099a38228f42e24051837e014204bcfe91aca4702025c88b2099004615480090576116472440098012025c41f8633002215ac025820d01be026405e404b802213643ed801109b2025c18f84d90022002404b80e5107e012c07480da81cb20fc0a086f904ca068c6d0820d01323f6a04bc009009600440ae80e50012050c04b81110096004409341978906263a04bc15d0012012c0088097024e04ec4c641278906264204bc19702ba12cc04b804b001200440938973133e0dc479083371331049e004842702ba025c25981430096004409389751c9a1dbc4d18a8915b5049e0ae80970716002426c86d1024e2cda0cbc04b0405057604b88d10011050e0f280978096004404b81a51301025e04b804b001200440ae85e30277120c072c855133d025e14a800904ca012c00884d901b61b1c42e404b8012012c04b883f0132083406f8633002215ac05ec13b02e102660a0863311ba03940f78f1705160cd40ec40978132)) (q (ReplayFast.packedGroup 6 0x24e40c3c12d01c6228c0a481410322120c7e9893c829325a40c8412d83ce061c2658a65025a171c3a589f6825b079c0c38a65032629440a48a6b057e299420c84b10996136c1ac812c829312cc0f3818714ca064c52881490766120c5344193857e106426584af0326136a0f3c18703ce2a442598ebd0e421c5407281b595d206d423f85c683cf228c0c3c187127e1c2410e4187843a00542dd847f1ef624ba0a4c2bf099605242258a46825f12c420c881909b501ae264835909621a441b9853d0a0a1db43b787751d1e14c46fb87150c2e183c7a78187036604bc09582af016a041408086ef0472166c3e6874d0f7e1b4c3b483c503ce116c035422f84760d8c6d98e7f0ba508762e3801483df02cc3ff41d7898a135c8638476832f06dc3464157846e1c6a0a1c34d22e104fe196909c81d3069400a81ef01d200540a185c1157e08fc4f840e9827e03a2009c013068d04fe0518375032d049e15f8a51233229aa074c01503de00540ce85c101d2050c4bb823f02ad03a600a85c1033a049c0a1822f03ae0054074823d09ce04fc29e876f08fa3bec4b2413f86e6005406580a30226034409382a9027e14f44ed876d0ede16542ec8745043a3b1c13d901503c2281a074c98901d208fe23f819083af13240c881d701d3257c4c480e912d908f615f919912b508be06585b3014615f43f090d48287050c00a41d78992064411f9199100904fe4cd919910aa2612093c01503de06940938015027e08bc56980cb1bfa2aec8cc847f0a9a29da09fc13f0fd6049c00a82bf019617046fe8a672332293209fc1a5002a067409f82a903ae40640a1c0cb1bf904fe093819d12ba25f41b98351096608f40a18f4f0ede04cc38a813f130d065e1a883931e9e1db409488e0824f06940934013802607ea093c127002a004407e84d90d9e065c12182bf0906064453d84cb10ee02fc8c98a968487065c0a4848304862bdc1de8ac684870d5c26580a3061e13f40a391091e9d08fe0ce896e824f069400a84d9024e1b2c2418191047d049e1218149002a028c12383a504a229ec12180a3109a0c4c2428127234e26d2123c24302920054051824715ee09462d884c30bda09f431a859d081a3c3a123c30f1099090e0d28197832e06744b784830321065e1178485033a065c1de898a832f260411089bd032d08fe4ec8872847b06744b5422f8b820052101c0c116ed07ee217879083df03ac06580a30225079619e82c483b316ac466414986ea05220ebc459059d074626590f2838305f44eb41a3857e28da008c2490021064615482ba824b049442c4109818a08f2071c2a904d903060608b3a815305f446a404b896a212a00ac04b002a0044071404b802a00443498b37144a012c05480150d262cdc8c090810766064425980110012090c3db8715140a039613f8754802306440848015015200448408855066e178c2418b10802306440088109002a132c07280170bc621540e884830e9624ea072c015032200442598109099602a41b280171bfa02cc2c887131ac603943a58ebd13622c3424186bf2201039607289308213005442a80a90346005488b861f0d860ecc00881091eda1c4c6b18ebd0b9629aa0d1c015002202a41d9819110aa132c0f7893e8213064400a80a9076624fa008c011001204242c080a5046639041f941098322068c0e0804b096604240eb87790fee1ba47b688f083af068c02589a28213068c02589a1009602a400a80110322070400481d702121b0c88b860b0eee1fdc3748f6d1f9e2392084c99f0d8604220e0c0150096002442a896c834702a484080108213042465540118096267402581910022079489d4015802a287c00a81a30382466451a41a3834606d605481a5002a06d42658901095e0024517805108320c720e0c009140906d60258959002b070400a80a9001206d40fd90811eda1c743fc8a8315da362457741c1802a0644054804b0012080c4ee81c103b2226457741c1931222640e04203815242040fdc015036a012c0e081d989961d2c57441c1930a20143a541b5802a06444974015836a07040ec80151e561fdc3748f6c802b00540da832e83b300242428a94836b06d400a819108fe224c2f141b5802a06d40e081d9099646640f7c74b161d076626580090e962a420e0c009032200544ee41b58012012c0c88015036a25bc025919903de266a0dac8ef2332239a00ac0a92102005414781c1036a070402580150fb203447819018838306444758015832202a40ec81fb036a070400a84af1ed21c4c23f8d631d7a294a00ac6b906ca005488986b10b4615c459941fb83220764025899d009607be3a581e5898e46043ec83d101a210420ecc0a90012245423f89310d720d940e081d9014a369c2c18db107e219647208dcd045d07665e78fcf11f1070605486b9229906d6265874a834742040544193a3361eda0c8c1a5015105760518806821325b40e0894a820f15f439a40a98096371c08481070152043400489f109262bda0abc96312ee46644bf4109820e2b440838a17015203443ec8109020e04344924109820e285c08380a901a21f64492804b0152041c06880eb00123d9c4c0814903260424390414986f6291a086c0e101ce04340d683b70856373a083c04b09b206ac1a880a901a24374083413982b204e2083c0a90096) (q (ReplayFast.packedGroup 6 0x9be004841e84db002420d425f801224ca129c009126909460048a42848f002452e424380122b3211fc009160508f60048b088473002449b421d801228aa0f3c7c108c2085c5a241c1969211845d641b98d161b220c4d091031106d625f86b709c1065e34a8697004d064e2918e54832306dc172412f80122c245558a8d13062b9205fc00914c1013e0048acd008700240d3800b161200240d38a8d034e013c0ce8043025e061a021c0090baa002c36680091fc212e479080bf01d628ac8828042817f00247f084b91e4203f40c381d1118e02fc53041878012265a097c00905c22bc2027c009034e013c005881e809f00240d3800b025e21540278b0082931b64846412f825e069c09dc009160d04be0d3819d0012002c09680091fc226f4584412d80122a32095c3b71ef61a842274127824e352469f86751aad049e305866d1a9219ec6a04109801227f45148d81143503b60048ac914ea185455b40e98012190435540e597aa33d40828bf281ab040c60540bd8012372a05ac0b513aa184c4da40b58c2218544dd40978cee19ec67b4089896a3c82042c38303ee39f445f407b89a212aa035c009010900560048bf480231334622400980220054004806b1baa005405a84c9001203a406a80110112136404b869909621b3405e835301da01ec1b88505090606d428b8b0c80f7025c26c80150012004404486990d9a03b4258823b01d20354035838700f602d4264836701ca2ab2076c015001203a406a80b508fe120c4978517127902f604b84b1002a0024008823b01d201ac1c380b5099202241b3892515a2106440784db0b2a1edc56e8715173a02cc137807320b203b408484f51dc1025e05a84c901d212cc04b8351024e0dc405e80150012004404484d90c99049e00a8009002208ec07480d500d60e1c03d808909b2193455940bd927e14145874097802a0024008808909b2193456b407b86ce20a47f7815f1c321e3c89a406b802a03a400480110112371a00ac0e900f601ac008801506c646e4840809680f701ac008801500f6245453d86e51baa25ba035c0b5099202f4008801506c601ac258807b122a2a44072ca3f083242fa05ec0b5099201ec008891501ca2a42035c0b5099201ac00880150476035425980bd00f624545488a9708320ecc26d87b51ac6067c4b78fe914e2362c5cc8623025501ae00a80bd00f601ac54b40e594f61b94493896f06e240fc53840bd80f62a0c23f80b480f703a425980b5099200540728011017a01ec0938363147e46e43db84db083221540da4127817a215403d80bd016a11fc264801500222afc372812f131637540da407b817a01ec09340bd896602d423f84c90022005411d80e500f62bbc49f83b71dd22c3c20c84db0f6a1edc3de8d630e2a1bac3aa901d016604a47ec9167017a4144317861f0952169c469813b06fe0d8c0cf8349025a049209dc4d90d9a065c09d40e580f6025e05a8483002a03547248855162101ee074807b06ca00441bf917b016a120c264807b002a42041b28011161a24f4259841909b61edc38a87550166224203dc0e9016a025c241847f00f611fc24184c9012e12cc0088015029217bc0c881c1024a0394261862b21c6114a072c4c912d2039455f8ae906e2112a0a4c4b313422ac456a893d06e2112c3008b0c80f712cc0088149002a17bc8ce896900f62afa04bc21d012e11fc0c38011002a40fc0c8d19d1315061e2418097002240fc4d040978022005405a847f030e1b9404b892e830f004404b8abe82932b54372893c82772b5c5898ab2825b00446d9836304762c6c1c182671cfe09745c980d11d6a13644d1818f045e150c0a3830c812f0dac2618d8b00d62db431181b9012d04ae1c182f91d522b7a072c47f154501ee1ba84c9069a112c03d8aac812f16c413e823b15be401a008c011025a025a008c0b5002227d205ac0e90439025e0088a650022025c25983df002a03a42e389090992106426d87b70e2a1d54059871114d604bc45e406b89b213a2008c097033e03a400a85c70022025c1ef80e5016a01ac07486990552049e42a89dc816b039407480150b8e11fc55f8ee9012e0f7c07480150b8e11fc55f84c1113e2494264835909621a44568841909b62c743db85970e2a2b6c5ce90790842208c21580b9016a04ac3b283c113520fd402a86da81cb025c1ef801501d2049c1a6813b10de1dbc38a84b301c904ee1a683730b8e132406a82a9096625a4437844b0ede1c540da8e4914422952093c097024e067c00a809709b22b5c8c98d8b08e209c2093c12701d200543b385c6824f067c04bc0e90292005409380970322262c09d81870efa26020c3c221106e09d47a7413b824e06444c580150b8e1a6409d4149802a171c0938097134628840c34127824e025c096cee90029049e09681270292025c0c88ebd0e421c543728f6d157e287c06a877d1c91064623f821c829304b40a489dc825b025c26c80e3a10206aa04bc0e3133a08742648097025a1064071819112de002443889a30966136c3db87ef0eee182c7ef419181c6132404b812d083212cc26d87b70e2a1fbc80e8129032240cc4d1419181c6025c00a919d030f120c4d04097843a038c04b412d91e2038e09680e30322061c0c98ebd0e421c543f7847f00122ba40a08871076e459c3d18b0e8327) (ReplayFast.packedGroup 6 0x22ea0e5c133028b16ec7bd413386c60cbc19b806f012607c40cf8187034a0bb40968399078a0c343498e8d1b1604cc09d8e95090207341838c0109a622840a24093898a13041e2406f9f8601bc0e5918b0a8616ec2dc85a7067a07d434183c50796009a040c163012607cc14982fd05ee08c404080730c0a0cfc341854b08ce197a0f8c23b03e22f1c12a81ed03960cca0f8c1a5033e075c0f88329027507c60cf8337030e0d8c1e28325047a28fc3908fe9060e07c45ad8b3683e317440f88b46866f0694087432f80320c120f7c1ef17390c160d2823885d3075c11c82e9033e01ac197866b074a0cb42ea8397137a0052174c66b047201ac17483a50baa0054182861302590c1633582e904720e942ea8015027a12e4428824285d3067c0ebc187064a08e4035812d05d20c14183830d066e08e403581d702590cde19b823e83af19ac2ea8019111a0ba41828307166e0c32095c4c50255038e83b8d950d3d02f635d8b3c80a30d5c1a882c0802b08fc190823d01c600548408dea802b420407e806b0742075c1ae8015144202f41cb838d0ede1c54028401580d602a484083a100290d76840806b07423f940548015802a198c67f41d7a102090a071c23d064208fc071909503ad02f605e83570581075e0be85af098a03f423884d721c20ff40eb90c7082201346bf8dcd1ec23e3219dc0bf055a0872071c32101fa08fc071823c864702948874321847a0c06005823880a3014418642ed8472035c05f42ad869a0ab20b4c1691172008a156c0bb055909460358296816b02d412889e8858b13c438142999d32328212fcd230bb23492129c4bf0015094634c80b513a618644dc421f847a1b14587407b897a01ea105c37116260c0414c86670eda12443b141ad815200aa0ccc5411d3505861218373017d050e34c821f20a50426348823c81db068c83b831c815306840d680ed02f2067c0a1819d02120d741d2827b035a03b407780a902c213540cc820b02d61aa2084c109035b09ec09681ad1bfe0dbc13d819f0286067409e908302fa04ec19189bd1dd608f20d6cdff067626b40cf814304f613540be851b041503b60b080ed02f504260769083017e0dcc1a8827b033e050c0ce813d0152058426a817d07221dbc38a87ef0212097c1628d8920ee094a084c37306a20e443b78715074a066408480b30cce2e7425684b707fa16bc18d410986e60d441c8876f0212438410141999ca63c245b484551c7a102c36590f88213438420085b3021103b60cc80f501de067c0a1827b035a03b4176820a81db067c0a1827b033a04f407780f5035a0344841816105da094416080ed063e1d3c83b87130e8a0c82191c351017e04b41c7830c85db04a407780f5035a420c05f9041061909ee0ce810e84a7094c5ac832284170b04196831f060a0b52054c14302c245141e88e8308f2126c253842d015226b46c888b283af11c40eb4143a106067c0be81a104f601ac0ff886d1dd6103417683a10286333c209901519321fa410583e717a9104e0cf81a104f6104c26281fe8827067c0d0827b02fa058446181ff0d261354255842d156a103e2da8808881b0f44052858307e10a5e160831f23320b82147c19d047109ee0ce81a10471050e145828f052e09ec83b8d8702850fd622f8461191d0f7e0d3804e8713069c49c4381899a240a177cd2f05de34aa193c6bb1c6108d611a832711ad0d0e7bd884086631344711816f08290b4625e91471f410abe33e8334806f272c4d99199138500a601b802904d30d0c19880390b2a09a47d842a182fe129425481810046056c03c847483cb194c32441cd8b760df41b1911100ea07cc1498b4f03ca0bdc0e68b8283cb16ec6c5874705f60bf419e81e503da07cc03791111175080e38a835101763f1415682be82b33f5c157413d8486043c09d830f0259043e0358238821b002c36840cb802a198c69940c18b0a384c5a6404f8196030400981a5009d032e0658367027a2d04087810d08020f7c2dc83f32192236c1508584821b03040658203021a043c0d280e701d604f41b38e7f033a002c1dd83b91772008c166807310760564168904707120d9c83d8c1311a6220a168c0c10196080c07383bb0046002c1b3813d1772069441d815905a2004c1218b41054217f41c080150d963532087c0c10196043c101c11302ee026c8b6849b0fe20f8c1ff413d818204f409b809b0406044a150c2a11641024604880a104010dde04686f50f260dda1d1c3a320f10f7e06585b308010f5e33e837a801300245af400b8012002a0ffc00903fd087e004821e878b002440f43bd8012161a1d9c00910350e960048d848033002400c43a180121c1a1cfc0091fc10e5e004877087030024553437b80121c3a1bcc00914bd0dde004841c86db0024463436180122c121aec00912390d6e0048486868f0024245433580121232197c00914dd0cb60048a9a864b00245554323801224a218fc009156d0c760048a4a86370024571430d80122b92183c00915e10be6004899285c3002456542d580122b22167c00913f90b16004890c8583002453a42bf80122a2a15dc00914510abe0048a10854f002450d429f8012289a14bc009136d0a5600489a6852300244a2428f801226fa145c009138909fe00489e084fb00244f1427b8012273a13ac00913bd))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c002811300fe14b406483fb015a017c2038e2e800b01dc00282391f6602bc08f90850ab614bc08f8027000a08e42688053097a01cc7cf84e1015e01dc299807f0a5a06fc36285e710f6100c03d8477075e02cc21881271176241c490809911f9047e002823909a2014c25e8f9f00ee0f8c27f858d1f02017c1a140af80ee001403980530a5e02bc7cf83e300fe0fec089901f0472008c2688b43086217e47d940af80e614bc02983e3023e077c0c484bd09a202bc0bd80df1f3e0f8c0bd84d1088902be039852f00a614b47cf8533000a07b4057811f03be062425e81a100fe054a0c4c0050249047e03980531f3e0f8c29980050a5a01dc0f680af050e0a0c03f873d02f606240ce811307a20fe408f41899f3e01fc11c84bd0342054e1e8811f880e25540b8411d88621272057c5f101ba0e2411f40ad81ba07ba03bc0770a5e014c0398f9f000a0a2405682810b26156c057802681bb175c0f9825e815f0ccc075843100f608e2056c07700e6014c7cf83e307ee1f5c02f833280ef0f4403980530a5a3e7c299800500ee02b41f1807f0fae02bc070811f004502be03980531f3e14b42998005076e02b43eb807f015e00847a384330bfe1a2c093893c815f2e9c11c40ad840e0f8c25e83f7081602b203bc00500e6014c7cf8533040e0f8c29680770246102c0c4807b07ee02b62f8823f0bae0ddc0eb407780a63e7c6e6807705d638d40a3800500e601fc296852f037e008c05580af0ad20d2c3d280ad1c8218f4164868b024e037420185951e6623f44838b8712410396234846f1685037606884bd07ee08e414f824705aa0d8406e823706e61a4417c8279031902b6055825d080612f4070823880ef0a141788dcc800b01cc0298f9f00ee3904035807b07c6001402fc123023d001602983e300be03fc03f802301de01cc0298f9f07c6017c07f807f004602bc0a980771c8201ac25e84d109c20aa41db853301ca03f4103852d015a05cc11382c70e7a0a146e682d91842469420581270d7e0c543ae87611bea1e4c17f87c9023a191c00281d797ae2f642ed8bdc823b09b42b38c8b08c63552056c2a901ca01cc0bd84691e8e10cc0b887d5024e13fc16c881d062a15bc3ae8df50baa1e4c3e4826d0ace345a03bc07300a63e7c297855b07c6017c07280ff01fa14b403b80af015a126c25081530b66169c46d82630b760ebc2ff860706921a2c858813d0372021203bcf9f0ab60f8c07f807f004601dc056c0ff08163774204807b168608fc0f985d70c8e04145ec405f81fa014c7cf855b00fe14bc039805f0156008c1fc8ffb0fae01de218840b0585017e0298533040e0f8c29680d503e219f40eb83b700e6014c7cf8c0d03c631dc02f83e317ae01dc29980d50a5a07c433e82071c5e02b42b387c90f96378c17f83471d2211642318c471e92347a056c05307f214cc1f181e307f614b40f885d503e6286408e8fbf00d614b407e8f9f00e6033c056817b03520b1c165873d1afe0a1c0dc87e31b99047602980730a5e0f8c0f1811c80ef014c1f1852d03e20fec2688077080e07ca0ebc1d7020607720f9c5d70bb6177469641f1981e2f640818d16823b0fe407e807f03be22ec130825b0ab601fc0bd811d01be42c4102847a83df17c47d9823e80ef101c03b41e38a66014c1f180d5040e14b40f18bd717b219f40ebc3fb03ae2f6a0f1c53300a63e7c03983e301aa081c29681e31a2e303433e805702e6311c74886f705fe378c3e582af068e159c21a843d08b20fec68e83f90bae101c3ea41e38a66014c1f180d5040e14b40818c0f0cfa07761fd8c1103af17742b381cd8f8e072e3c9826c81ab33d406a8bd48313048c3eb41758c463f420b1ccf702c633d209ac135093a32f20b1c5db19f504e6005810e8267094c25f810e824b013c11c41118b5605d40cb8d9881af1d0438a818881270e4c3b68691036612e4434876f0e2a358c1c090c2810b126c5e84081977e118c5dd40778be208fa037c3650f010116022819f00de081c19b836300ee0dfc11d818717320c94096823d01260c0c51f8b6f16e61c841a48fe9024a1f941834077808a0c9405f806f034a08e419b819f008a061c0f1820701ae413c181812c808b01bc103833700ee08ec0228b990479011619b80770d320f1409c8045019a031401180f70109011619783370d320f1403b812d01020df411d806f040e0d8c5a9822f04ce011406d83c11bc230741f740818d8604ec6c487f70dd207ba03bc19f030e0cbc0d28337047202042ea86c30d7a04b405f8077043e04ec1e28b731b121fb46b1905b166e0742040c06f034a08e40cf8207066e0bb40498077181646bc0408cfb0e0238ec0ee87e9115a1b844f64081a35e08fc1038363010238840368d19080a099a03bc0bf066e01dc096408197aa33d42ec810519f22e142dd823c80ef01bc10381a504720cbc188813b0d721c9c11e86bf1e3e4312037c27d066e04b41ab81f1017e067c0c381a505da08e4197836300de075c192813b0d720f1411e84b900ee302c78f80170e42074482d4077822201d45a780770d060b72037c32f066e024c096835703e202fc0cf8187034a08e41cc836300de04cc09c81cb047a12e4040811102c607cc1498b4f05ee0bf4039854b054a1a0c59b865e822344442ca80170d3a044435f40818102) (ReplayFast.packedGroup 6 0x93c126860b02d600b43b18609023217ec14d86dd0ef61e5c0068e6d04de01546828df10a5e03840ea41e5809e07fc11c41d990d20a7a0ccc129163d06361f8800507e5060e0f281ed178e0a34199849d0af208aa0acd1c72001048625c834f04920dd48d98e8f0ede165438a81210166093c20083ab0059055688f8fb903d23eb20a8c32b1cf5047664184611a290456361857d222e3acc2fa897103b2066207dcbe10206347a067c449231d031e04f818d0d51022e199807b023a1ec2043c3fb0bd60fca037c06f0cea19b460b406f983e19ec60c406185aa120418f405d8d7a01ba02dc13b025a184c11e4059848208ec067405782b20b52019c7390f5100be2c480610a8209dc2e1402d805a32640318bc900b6324402e8c9d0ab6016462d80030cd619ec33a8ca71b8232a2016c0030b7a018c5e48057005a00bc650800301f619ac0318bc910ce2d441f08c9b006609ac0458ca70dee147c6f1835b086a15540f984bf08ce3912016c02f1942152c00180631792081c64c867b041e329c6558c910a3e17f465d85eb004e00b478e86fc805f1224001402d80c6015c5e4400380c62f240178c5b1932021c119800305b20b6c6488a7900ad000e0318bc91932021c650821b005e316c02c8003011600bc62d80871942326437887330f0632440318bc90dee378c1a38461193a08cc37e8a7904360bfc3e58567018e327c1f985dd0532328c20585cf0a4e0fec08981b701fe23d2001c063179232640438ca1043600bc62d8059000600b40198bef1936039464f83fb194617742b387c30f921f2c3858df505fe054418b8315011a0d3408190c281cb3a041a340c780c62f2464c80871942086c0178c5b00b232a475882df068e1e843d4870b0df60554001808a810f32640318bc9005e316c02c80e519523ac41d982df193a0d1c1f087a10f52326c64f87330e161bec019850b018e05540438c91185a0454082810300fe2fbc60280490e6103960318bc91932060c1078c91040e152c4338b5103d603941f08a790dfa326c1798033045e329c28f85fd068a3a5c21a81cc8307018c5e4802f18b601640418c9d07c2326c019822f0116329c37b8de3050103960318bc9005e316c02c8c9d08c2094a017c063179200bc64d803303e20732017c02f1942018c5e483e100af020c64e402f80c62f2479c80e50f9600bc02b40e5830607d403183b70aba219c5a885650ace143c2868ca719460fc407283f7193e1f54203829883eb018c2ae853b0a6e324465482331bb500be0318bc9005e098202bc79d05fe018c5e4855d0116015c60281f500ba32720fac40b03e9060e2ae83f300c7018c1f18c9d07ce328429c8183193219f410241958bba0ef2031c063032a0f940fd419580c632741f481950a7e151c6528c91044a326433d8ca71c9e32aa0f8c43b04c1065664e81f10f1a378c64d8183032a10ec1ad40639936060c1238c9d00c608160f882050f1907c60c183c680c7326c12383e9193a151c648822502ee07c48788062848f0f946508179185a0f5c64c42059bc60d1a0e6c3351b5a0ec207dc66b01f5060e64c845900c6327c0c18c9d07ca0f8c2058ca11936329414c867d0a2214d40e6856081f703ec0fdc489194107d664f829904d903ee07d83e5193a060e230817718b503ee2de80fb08b2326433d81f481f732843388ca903f6328424480fb18b611746508bc91932069c11981a902f6086c47a89c9025206841a8894906ea327c08281032012060a0fdcca1091203ec62d8461193a32840fd83e319360dec0cac179185903ee65080fb091206540fdcbc919423264119821b04e906560528ddb0fd209d207dcca1091205dc5e48083193a0fcc64f807d194232640d382330436376c47a810502062fbc6028737032a102c71f80ab01f60fec6cd41f59c8a329a041c247040a081c0fd83c301060fc41028207048e07d412f8205040e091c1e1825b194e32ec0d481a70056133c05e8f090aa9096e02e8c990cf6094a10fc5390cee096a102cc99043e329c102828318b6118433d83470f42383c133421f843e326c102828318b6118412f824700ba0f0c041886716a214ac2fe83f1089a152c3408c99034e155432181a1193e0f3413c8369192202348b08c2102063012141c173040b0174616802f01161bdc6f18283194e10f41024283848e020c1e183f100ba09e63788e0f04f20f22140c34704f31164722426780ba05cc62d84610791098e0428b6484c305cc616425f848e087c64d805d0106097c64c425d8cfa097212fccab07860fc4290868307921e346f1834706b619ec21a81f3194d097629c825b868e32b41e74253868e1e8470783c883e717f40f98dc4848f32a425183b2845f10e47338dad0669087e1e18083075a0faa102c3350cf632620fdc46118b607d66ed8bea83e704e432141f18a7e151c6528701192107be00586d11955078e304840e83bf0a5413f828b0e5e0a420eec03515f906662fe861c807f154401f4193830205fc354405387ea014a0b4c38502d1010e1c58042831b00840fd4175898605d2085c10b1089018603081988313153c0c9415388d6180a099c1331afd047e0cb8518815f02547f840ad803208e204cc523202d01de230845f190101ce2a5864a80bf31d42318d1280a7321c2318d50800b01cc0298f9f00ee)) (q (ReplayFast.packedGroup 6 0x4e2bd804f00260144004830104720bd42aa820d1c790116005804f001208e40868051031200642a78cc11a5e07bc5f18045042a3402027c01300a2153c0048239034a015c02d80910b06080437e827d018634045f18d15009e026410a808280b7004c02881ed001208e40d28057001608fc00683010146013c07581df022634045f18ffd042a00b2028c0090472013c02840578016002418086cc80a3014402b8009014208e202bc04300a23bc4004800b005a08fc006830103be1b34371405180a2010c005800906021b3419c858304f901460048239009e010c005800904720434028820717c60ddc6904051801608fc006800906020ce40ef404580120c0413f800b047e08e42cc83df0529003e01688ad041208545e6400b801208e4027805d0016015c028800904720114007857d0146335a007ce5f0dfa016c1f68ec1001e3e5202dc80d1ddd011602e800b00ae014433580090baa00b40228217042a018437e805b17b219cc68690f71a5209bc3cd8de308be0d1a030c05d00b61fa202ec05104f901160048239005a35d40048cf50baa016c67b82190089016e2be800a80af002c0838051001208e441080090472002c02b81f7070606f40588747013603247c94057801213ec11c40518016002402882388027010c009400b80120c14005404380120c12005c00b048500d600481248017002c1c580090602004c11c80350085002e1c5800906021b2c0098009001608e2028c0a100a1005626981108027004c0048301002a1b2c065404584de3b6c0464015801208e4051800906020114366823f0472013c00a805b00ae29e4876821d1f2616641f583fb1a5d015e3e7805700b7281c0048301008a1b3419c827c80af002411c804f031a088c7fe8f9321d90116004823900320114028c7b31e7615fc0c640458032002411c882121da011413e857d093d01160048239009e397c0ae40198012028c11c4013801208e478180e1002500560048320801b0a3c004c009001a04540228019002a01ac11e805b20960872022c0fd05d204ea00cc00900ba003200ac045001b01ac07e81ab00320b0400682d50012175405480150c260cb4028877700ae1fcc3fb85b30ea61ba47a18ef71739006607e800d027a002403085d51bd602a400a83950ede1c547748fc503b20b3a006c243001a0e7c0548396801b0024249823d0012124c00c80d9001a090a00cc24300d6002424982bf06a60024006c0fd02920182004c0f5027603d400c86c700120e6c02280fd05d200345b68f7b076e04ac6fe803f8d4205d409a888f1fb1003607a80190d8e002402280bb055203f400686bf09020c32006c167223e0f4423c865d001a454c8e28e95007d03d600480190d72011411f823d1faa0872004c009048502ee035812c801300641c586cd0032092c26b813907160144054839707261dbc38a876d0eae1b3c0be8693098a12ac192812d001241dc1868271233a0e9c21580db043a03d4171819b01760e1c87181470416115411a83bf0939057e0558dc882af38241ea8d3c829b10bc5b241438aee17ac2f4816d023d002e051816702f604a40d388d90015043e0318d271896001c67e40e9830205fc011400d9cae078a005c00b034a03a400682d5063e3cb417040e9828603a414b8361061e0afa076c0b50d7603b4087412f887a36da090cd3707ce34d2087c6cb001606aa084c375171903be480823912320c241b886931c9a1dbc3a8876d0e8a03bc48a82651d8624bc25b86670166372488f8f03077616fc06883331c862422077c2bd166e24ba05fc49d223d02b640b83f28153067c0ce80ad04720e9405482430276043c0968869091e08f2056c19f017e02b424981e4817f40fc0ce810f00a208e40568493021203bc05f80bb043903be81f819d0472043c056849305760b841bc82030a8902fe5ce87150ede1c643a184b902c204b412180bf043a0e341558156815b40fc054873b033a08e40ff80ad04e2130c0778243021e01440b083930ede03d619d812c81df18a41b586b30b4a16dc0c881b722bd02a60978121070a03b40ce823902be067c08783a5207e26b407780f5015a0534366869302be05ec26b80a91b62451406f40a981ea03bc81f80a9070a057c236817d03fa080415182e502d210cc34187d715c1053605286a9054607f2097c19f01da067474e80ac824303b40ce80ad01521afc0cf8239074a057c27684f70cae06442ad805e81db0a3c07e819f00c308e403085d5002a1a6412885d500c2005434c810f025d01860d5812101da01840d640ed8356043c11c805120860484096813d02c20e343b7871501da41dc156814d08e20a9a090d043021e08e4249814d096e048416081a31abe0794167414d86360c7c18e84b91abe07941534121a0860584087805120ee1c543b783930472124c1284119888e3b7a03bcb1716fe0414591405f80ee017a06cc34d06b20b8206bcde50ac102de34183f080ab417c1ce403583ca09ec11e800d021e12e41cf82a902120d4416c836d043a061c1838e1503a2358c1738fe7029a052c01a80bf238208dc06c853107461dbc3b1860b01ae17ec0ee4035907a0482006c10f00d608f413d839f055204241a880351696385411f800d213100d60f2821c801b06cc25c82d90e2a1fbc83c8b9d0eee1a740948035016e) (ReplayFast.packedGroup 6 0x4b409c86a9002a00d40008033005e076c21684a9094e0f9c23c817908b2011c3c590f705e60b6408d82410eb20b4c0038cc51866331c33e812e800f001c6298d4f056201a2003c67d000e085c62a82b31371011e6748c3b192619f47038ded068d00d672f80c50151000622c817902ee02fc05283e307ce00bc0198001008e00d40ed842d027211e404886a9002a0494053807118da019427184e50a7e33ac6c88d1b0cd633b41a382b5087a186a032c11700ce019433287890f1a378c1a3835b06120c2c41c81310dad01c633e8539068e1e843ca8e0f0f960f3c0338c6b186e31ba023cc25187a019c12e4035800200cc0178177014a02fc1f181db085a126c09683e7027205e4048845908ae0d543548015024a029c0238e8b11921acc01a86c9187a30ac61f821701d9011e72f80c5080500d61aa82d91d16232401a8539000e019462c4001806605dc05280bf07c6076c21684a9094e11e409683e70272011c0bc8459164a01c43c590f705e6008c16c811b04820054053875905a602ac33e8539068e1e8470783cf0002019c0678007193e318c63085dd0a1e035a067cc23057230a2055c459006a315c61a867b05662a5201ac03518be332403381170cf6039201ac2b1006a3234034c67b087a2a0201ac067022e00d2032c067019d00ce0bb80a5017e0f8c09c86a9014e00bc0ed84a907ce11e41d6817908b200cc0908ce318a23214592878b022e019c65882d9006b39cc0d7803b115100ce0bb80a5017e0f8c09c86a9005e076c21684a9094e11e409681790066337c6278b250f1643dc1798caf023609043ac82d31a7219dc21e82b7150100ce0bb80a5017e0f8c00a81390d5200bc0ed842d0952129c23c812d00661e2c08d90f704820bcc22c83b91d2e31c467e8067043d00ce6338ce119ca019c0ca402f806a00cc2a38069036205dc05280bf07c6076c216849b025a0f9c09c847902f2116435483cf002a04943c4802f00ca3212017c4590a8e01a41e7878d1bc60d1c1f3821f0cd601a41dc80a90156031472f802f1a8a065469d402f83c2371432186a51d16346c0b18c0b19f21fa40178cfa80cb029c1f38c51022e1b5c01d8403026632c201ac0330a8e01a40bb80bf07ce05e422c83cf0f1a0b5c6f183470cfa00d416d8e73189100d61f38c788067045405f8177014a0f8c1f3813902f2116435480150066321c644867d0a7608442868035068d00ce05381b103b6126c1f3845900ca0b6c0198c53022e39cc38686d70076100c6628133818a397a019c67d0f0600cc1a34115817e0f8c67940d7887a19dc06b835a819f045c72583ce817f005406440bd862a1d6c39581c50386310a042c14322de050c08a8ec3002e00540518085017e152c3dd9161214a20c409980bc817f023404d8015014611cc216882b017e2d5205ec0a502ca05341f540858286045400b80bd1d860054051856d1062065c0bb816507d6053423984a9010a10b406785e9004e23742c9414d814611ac2aa82d3022237c20a1c115014605cc23c854b1061045676180150146059c48781db024a11e424d84a7095204540bc83eb0a42047c45287ad0d9204cc3528227052608a45b182450fc5045648781671d86028c8b78e0522d61aa40a185848223015c063c1810955005602280150146053421683d1223e3c0c753811102ee031c078811482ab0104009414d9136015c022809b01460f4488f8bf91d063a9c014855102ce2d7408f411187a246942ba8b66808b023405180f5029a268c05180f5029a024456b8351002a2c3c088808d236a005c3b78aef0e2a12dc52a815d008905360a68111012216540aa8b7d1f56285c3fb86e90122005c52d815da072236c46183db02ee03ac2a483f082ab0dd45d7414d8222028c07a8015011a02442ca899d130212e40218e8f06de17dc110816708ae11b40fc88da8223028c07a808d0122026c2ca893f016b0d7c7d587f90dd624948d988f0802b028c05d85950072018400a8259029a05dc0bc80bd0b2a028c02b806b013217ac01c815507f60f8c2d980a508f2385c088876b0ab20b4c3f480b519b233f463f82db021d05561f1812c829b428405191a50bd617941f087e700d505261188005046504f662381c718ed04ee5fd8d1d020a2f7a004c15f001104e60a68008825b2f94004412584c60022045c08b001104560aa800882270c9c0044085810a002205ec0bd001101ee03d8008821b0b44004410790d6002207ec331001103d60da800881d71ec400440e19c46002206ccb790011032e6d2800881933ae400440c39f66002205dce59001102c67d6800881533e8400440a3899e0022050c4d10011026e0d3800881331b04004409183520022046c1a10011020e35b800880d71384004406189be002202ec4dd0011016e25f800880af12f40044051801212f42da8878809f358400440458012010c8d983750ede35746b08a34808725647ea89a2806b37942b2403190fa023c6ed81e68033147428940139b920022005c23b1e2a3632004c013001208e40218057006a002c050800d84620634119400b8026002c11f800d001208e418081df1a0234ac10d80a317c5004e0048239034a014402282070016013c0048239021a062400c81ef17c63404018808d0de636fc3958ed91a623b5c684801307c234cc68a86750765))) (q (q (ReplayFast.packedGroup 6 0x8604d802111fe084c49f8393009e1dba010c0a1013624041a7869302b2023405d8065003b028404d8011015201ec064810d16c2007472d802106850196008809b011a005435f80fd01a2430c478406381422c5416640558316015201ec0910079017604580e080a7016c1d4404181220212004c17f001100f600881b88077016c0dd40378022030201ac09b006a0dd44924035813623c2019c09b125e27742408107127900c604e817a805b028407a401d81364302007c42f085a03ac050841100ae0fc41f585490a42003c0138ea70805001e04d80070025002e0058d16801f013439840098d2a10c403d4005801e00241f083e3000a335a007c005040e01643f4820700b2002400283e5001d002601680eb01c202c402b82070062100c65b801300120fc42a483bb032e022c37040098162026c02b8207005a00c420180150d7e004c65b80eb01c200141f381770066007400480528067023c0e04031811a026c07580e100620fac08580f3000e15245ad4031811a026c07580e1009a41f401883f100da0ee468c85d116b6022a018c09b01c241f4026808d002203ac05085210a9201cc0cb850900f6022c72d8f4507b210ca016c0e10162015c103818102fe2c642ca840301920134011803300ea01b400882a107e21afc290807300bd00661dc8196800b081c016800507c2081c0028031005a29e437e838300fe028402b80c907fe147400c888100f601ac0438073104a00543a380f50d0a00d459f80db019a1e7a01aca7f081629ca018c3e50059001610380050006233a002c02d000a0162016c0e10e0203aa005c55d0006002401683bb0772002c3c280570136028405883d107aa0f4c58a8029032e01ec017868b0faa188408c817a805f19fc01a91ac8017000c01683b9077615743c28057001202c4041800b01423e7c1da802f0159002e66b80910f0a02c40418037001600bc34582fd0c8a01f434a8d3d00c900be04d80570aae065c05083d501be00a40bd815300f500b62ae83f28013000c2ae83f0800700f40528091013600040158009005a000c1f1817700be00c401d808d0326024404d802b002201ec0178cbf01d500f6052809b005a002400183e3012205dc000803d00550026046804102aa0022020c09b012200441f18001005600ec02089c680770f8c016805d032600ea02ec06107ee0bba01dc02d007605dc048809b000200ac02f811d00ba00f42ee85db00ee118463e806318f501de6878d1100c7149c2c68551023d01061a88947218603440704009805a000c000802d02f200246788cf7188201042888eab0cee37a46df8cfd1a021f1461781630ac614d467d40098012018c02cc0c9114e004a004c179012a016402b916708aa114421484a1156a008c29280090a02105202cc17700b201dc17e82dd138101de0df8179012202c406480130ed602cc1698bed128226cc4da91b51b0e3c6202cc1bf00ae00b41f48193000205dc04d8179012229e405086fd05b201ac06480130706016403b876b17da043c04b80bd05a625044d988f3136a10dc42b4077827e0bec3a3875f0682445201dc02d02f200ec03b403d9a1a118463c403b813602441f18177000203e4015402d8136024403c817707ce00f4052845907ca017c0168579058900b6049805f0a9600442c2866b0876015c06483ff114e00b401d81cc8127340c2308c7280f30004015403d813602441f28179000200ac0bb8c268007081c1f983e90326025404f8179007a3104624867d0422085c0018079187100f61f9817900ee00f46788cf700823aac2af81cb0efd00f61f9809507d2000404f81930126341c01e843b039a19ac6f480970aae3a1c6934093840e0f5c108821719a2326c03cc55b1c5614a406440779a0a345c67a83d7188d01066788cf706f63102005d1a500c20174046808307e60fc402083b9002229e4205800b0aa6024404d9015080609a45c48077075e06e203bc091002213fc33481b88017149c1fd816f1b3e054400540418bee0fcc80a83f114f2024c2ca80770136024405a804080ef165401c83f30a4e2e241fd901507e229e4008807701fe04ec3f4802d1686037c03c80990c8e075c082813d024605c204cca9113ca038c4e84093802203743f489e680cf46d44ce40478c8a04dc5b18433022100d67a4807a8067039c0704011808e00cc00880350122044c56b4035812200d442a804b89022afa019c01101222b52008c11300ce0dd401a80330baa0d440088b1110aa0262008c03500ce012c01a80330022430c06880a280970dd4025809280cf02341a88067129a26844d18313072a1dbc3f78ef510aa262a033c0a50b02019c0a483f281470284051409986a20e4c3b68d631fce052c86184cd0132108c0498aec814745d4535409986a20e4c3b787ef0e2a1bac3b68691097214c47e28b9d1f5606cc24b85150172034c2c587d10b3500d601a8071812201a604d802a8067026c0348047064600cc49e4069812224940348057011a23c447c837501b224f442a831321be24ba034c113127d019e052872480cb17fc03d4047813202c2020c92d11ee2a844894035814600d445280ba806b00048d24033890224ba017c0a101c203d4068899d161e2b441ba860d1ac6032a003c04100ae03841fe806d1a321474014808a8003029405f817707c6) (ReplayFast.packedGroup 5 0x4524014807b00ba048c0328432801f15e42b881970b0600b41f5807d0026032402c809500f6048c21984ff010e019c010400780d215e42b88197005a003c00383e502f6004c06480af0092008453f8edd0185001e00383ea801f0f8402f400d808a003423c83e1019100367808045000203242bc8571032e0f84007800c801702c4030802d001605dc0b983f307e201f48d28f7d0f0a0ee400c80e900f61a5c3d780750d1500660918153086617fc01e400d8776010c0ad400b81620184016802300060fcc1f8800b001a05ec8a2838b234a01a43c280190d2a009c01e86210111009e32985f7004e00144a64027899a0d445cf839300aa013c3b7814f0e2a3c6455140198f0a0ee41ea83d30032009c044807f008e3edc017400b80060fcc1f88149001500be017868a8133028406340478142011a021c0a10221006e021801a812f03ec00d4011802204d204ac09b04d1024e04d810c811f004407e408b81aa006a044c0a101bd021e0088848810b026c35f4083813646ba03fc0a1162901e604d8f4480ef026c8a1407581420eba036c09b200101ae77c801a8053026c0144067802208b2032c0111cb5018e05087d4809f040400d404d8206006a01fc0110d9100ae011802b014203d401f8011009e1dbc033403f80222c3a01ac011133900ae0088b0c80470244011801115a1008e0488ad5014203d44c08ad700363f540158001000a02c400b8015015203240268ad5142e27344f880c50cf2008c78083dd016d00ae04d801b1faa00ac26680050196358c82d8fe9153e2b5450b89cd148e09541c1823b0305008606288db0012008a00dc01b006a00841df85250a3a16b422a40359ef6006a010c0b1003600d40418020806b026c008806b071602c436486930b7600d40ac807a806b004404d806b071602c436485bb12020d3c350801b085210ac09a803507820ccc03240358026223c22a4033802202c46fe80511ef60edc0a2803f02550086010809b000a006c42a88f680430294391401b811a004404d892f006601ac1c58939006a006c4808089127e00b449e915b01de1dbc01081670e2a001483b806d11f1006e01980630d26041c2dd80a10002015c06480a9114201340628f0307a24694011804100364522031c09b006601ac49f89dd06ce001402788f90ede072400a853d1f762422019c0a1013624bc035838b1262023401a88f100ea001447c805700660d9c58a81c91e16018c305812920a624fc07a8481127901d604d8931099a20540358901069e456c08490c30ede052c38a80211e3209cc45a40738142015c20a841102ae1272036c01f122901ae04d80911249)) (q (ReplayFast.packedGroup 4 0x6600780070cc6022c33a80968013003c00380090cc601ba004c0070c9201d4596867b165d001600a8071099a001406880f701e200642ba800906660eec7e58013009200840188147031e1c846b187150eda46d452d40218316426a00ec00b0022014400e80eb01860f4c20780091efa0cca00ec49d00120fc41f983d508160eec1fd81ce8023001c007818b00160144349809300da032407080c31e06007403d83bb07c232fc03981268017003c048803f016100060588091001e00fc00785bb01920eec0a280511b16002c00880d1004200041e882a1234a010401d4021810a218c025800680332e7c4e64011801e015c2dd840301920eec0a280511b160dac07080c31e0601cc1ea83e300ca03a445d805300c604dc0bd400f8cd6001e046800f0046015c003801923661dbc38a80111ef6100c0598f1915d900460078023005600648d987730dce1db46b1838b000e02c400583750b2a0054008806921863f9c068804d009e051c06185bf0bbe1574001803907e601ec1fd8cbf010100661a88022802346cc3b986e70716165400a85e100d216fc86180d10185003e00389a0801b0144349807b0022103c1e9843300ba01e2005c693007d001e01180b100161a0c342838b0af215c40cb800d000e05dc0b98fd9001e0eec1f080eb01c2) (q (ReplayFast.packedGroup 3 0x244b7800b1316001c78c400b8002095c13289a280130004002800313221dbc38a9077002e262a003c0b3002a02a2002c573000e000401283190bee08844a6839504aa0c3c4b7829d03a6007c45f80091316054c002871d0ff22e844d1805b0d260da404c8b388013000401a81410df22c7c00d4005800212dc035818503322562001c00f0122000400380b1007e00cc240898a800300040488003000e002c008818b0b2a1a4c002808f00f200e403b808300f6004c6fe8015001a3d1c03280eb07c237a2002c00f0162002c00886a10b461654028805b003a00cc00a800501c2030c01b85f900120064324803900e9) (ReplayFast.packedGroup 0 0x234001809100022602001c001000a1dbc38a80031322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30612 : (runProg 6 (evenMask 217) (s30612,get4 s30612 0) p30612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5440,Z985,Z985⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z7041 u24 24) u88 88),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z139,Z4490,Z139,Z139⟩,⟨Z1186,Z5635,Z1186,Z1186⟩,⟨(R u44 Z2245 44),(R (R Z7341 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3080⟩,⟨⟨Z357,(R (R Z4812 u63 63) u127 127),Z357,Z357⟩,⟨Z1414,Z5864,Z1414,Z1414⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5267 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z6470 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u100 Z2673 100),Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5496,Z1018,Z1018⟩,⟨Z2083,(R Z7171 u64 64),Z2083,Z2083⟩,Z2976⟩,⟨⟨(R u76 Z184 76),(R (R Z4550 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1287 93),Z5688,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3195⟩,⟨⟨(R u65 Z446 65),Z4856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R (R Z6054 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5311 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6498 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2764,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2161,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2161,Z2161⟩,Z2995⟩,⟨⟨Z276,Z4698,Z276,Z276⟩,⟨Z1333,Z5739,Z1333,Z1333⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7529,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3307⟩,⟨⟨(R u76 Z501 76),Z5195,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),(R (R Z6248 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2588 49),(R Z7721 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3528⟩,⟨⟨Z894,(R (R Z5362 u63 63) u127 127),Z894,Z894⟩,⟨(R u102 Z1756 102),(R (R Z6736 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2809 u63 63),Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4416,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R (R Z5580 u63 63) u127 127),Z1138,Z1138⟩,⟨(R u44 Z2198 44),Z7315,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u103 Z330 103),(R (R Z4731 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1374,Z5844,Z1374,Z1374⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7580 u92 92) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3325⟩,⟨⟨(R u76 Z545 76),(R (R Z5234 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),(R Z6406 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2649 u36 36),Z3586⟩,⟨⟨Z936,Z5410,Z936,Z936⟩,⟨(R u100 Z1847 100),(R (R Z6827 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2864 u24 24) u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4030,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,Z5451,Z991,Z991⟩,⟨(R u103 Z2021 103),(R Z7099 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2942⟩,⟨⟨(R Z164 u36 36),Z4506,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1193,Z5644,Z1193,Z1193⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z7365,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4825 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1420,(R (R Z5868 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u113 Z2521 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5296,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1604 u127 127),(R (R Z6478 u24 24) u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2682 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4242,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5501,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),Z7185,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2983⟩,⟨⟨(R u1 Z195 1),Z4652,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5700,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3199⟩,⟨⟨Z459,Z4884,Z459,Z459⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6118,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2555 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5324,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6532 u64 64) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2771,Z3732⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5566,Z1095,Z1095⟩,⟨Z2179,(R (R Z7232 u24 24) u88 88),Z2179,Z2179⟩,Z2999⟩,⟨⟨(R u102 Z286 102),(R (R Z4706 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1351,Z5744,Z1351,Z1351⟩,⟨(R u45 Z2383 45),Z7554,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3312 u127 127)⟩,⟨⟨Z524,Z5205,Z524,Z524⟩,⟨(R u93 Z1499 93),Z6272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2602 113),(R Z7730 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩,⟨⟨Z920,Z5370,Z920,Z920⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6794 u24 24) u88 88),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u103 Z2819 103),Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z5585 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2230,Z7323,Z2230,Z2230⟩,(R Z3051 u127 127)⟩,⟨⟨Z334,Z4773,Z334,Z334⟩,⟨Z1383,(R (R Z5849 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u49 Z2502 49),Z7599,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3337⟩,⟨⟨Z550,Z5242,Z550,Z550⟩,⟨(R u93 Z1533 93),Z6416,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2654 u36 36),Z3595⟩,⟨⟨Z959,Z5415,Z959,Z959⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z6873 u64 64),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,Z2871,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4041,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5459,Z998,Z998⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z7113 u24 24) u88 88),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,Z2958⟩,⟨⟨(R u76 Z172 76),Z4526,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),(R (R Z5649 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2300 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z390 80),Z4835,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1428,(R (R Z5872 u63 63) u127 127),Z1428,Z1428⟩,⟨(R u49 Z2525 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3430⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5302 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6484 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2720 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5506,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2128 109),Z7205,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2987⟩,⟨⟨(R Z244 u101 101),Z4666,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1321,(R (R Z5706 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u45 Z2332 45),(R Z7516 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3208⟩,⟨⟨(R u14 Z477 14),(R (R Z4893 u63 63) u127 127),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1487 93),Z6182,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2574,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2574,Z2574⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5339 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6600 u64 64),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2775,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4358,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),(R (R Z5571 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2184 u108 108),(R Z7242 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3028⟩,⟨⟨Z300,(R (R Z4718 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1356 u92 92),(R (R Z5749 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7568 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3316⟩,⟨⟨(R Z533 u12 12),Z5215,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6354 u24 24) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2612 113),Z7785,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩,⟨⟨Z924,Z5399,Z924,Z924⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6813,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u103 Z2832 103),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4454,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R (R Z5597 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2235,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2235,Z2235⟩,(R u44 Z3060 44)⟩,⟨⟨(R u103 Z342 103),(R (R Z4783 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1403,(R (R Z5856 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u113 Z2508 113),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z564,Z5252,Z564,Z564⟩,⟨(R u29 Z1554 29),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u100 Z2662 100),Z3616⟩,⟨⟨Z969,Z5425,Z969,Z969⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z6959 u24 24) u88 88),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R (R Z2889 u88 88) u104 104),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4047 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5488,Z1005,Z1005⟩,⟨Z2050,(R Z7126 u92 92),Z2050,Z2050⟩,Z2965⟩,⟨⟨Z179,Z4542,Z179,Z179⟩,⟨(R u29 Z1255 29),Z5657,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158⟩,⟨⟨(R u1 Z414 1),(R (R Z4848 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R Z5986 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩,⟨⟨(R u80 Z758 80),Z5307,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2749,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4269,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),Z5519,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z2150 44),(R (R Z7215 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2991⟩,⟨⟨(R u14 Z258 14),(R (R Z4690 u63 63) u127 127),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1328,Z5734,Z1328,Z1328⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7521 u64 64) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3303⟩,⟨⟨(R u76 Z489 76),(R (R Z4900 u63 63) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1491 93),(R Z6231 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2578 49),(R Z7702 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5349,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6712 u64 64),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u102 Z2779 102),Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4370,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),(R (R Z5576 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2189,Z7307,Z2189,Z2189⟩,Z3035⟩,⟨⟨Z314,(R (R Z4726 u63 63) u127 127),Z314,Z314⟩,⟨Z1360,Z5839,Z1360,Z1360⟩,⟨Z2435,(R (R Z7575 u24 24) u88 88),Z2435,Z2435⟩,Z3320⟩,⟨⟨(R u76 Z541 76),(R (R Z5221 u63 63) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),Z6392,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2616 113),Z3575⟩,⟨⟨Z931,Z5403,Z931,Z931⟩,⟨(R u100 Z1800 100),(R (R Z6823 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2843,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4466 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),Z5606,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2239 u108 108),(R (R Z7337 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3067⟩,⟨⟨(R u103 Z346 103),(R (R Z4798 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1408 u92 92),Z5860,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2512 113),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5262,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z6458 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u100 Z2668 100),Z3620⟩,⟨⟨Z980,Z5432,Z980,Z980⟩,⟨(R u102 Z1968 102),(R (R Z6978 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u49 Z2895 49),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,Z5441,Z986,Z986⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z7056 u24 24) u88 88),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z141,Z4492,Z141,Z141⟩,⟨Z1187,(R (R Z5637 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u44 Z2248 44),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3083⟩,⟨⟨Z360,Z4813,Z360,Z360⟩,⟨Z1415,(R (R Z5865 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u113 Z2517 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3393⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5292,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6472 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u100 Z2674 100),Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4228,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,Z5497,Z1019,Z1019⟩,⟨(R u45 Z2084 45),Z7174,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2978⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4551 u63 63) u127 127),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u93 Z1292 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3196⟩,⟨⟨(R u65 Z447 65),Z4857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2552 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨(R u80 Z812 80),(R (R Z5312 u63 63) u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6500 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2768 102),Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4310 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5537,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,(R (R Z7228 u24 24) u88 88),Z2170,Z2170⟩,Z2996⟩,⟨⟨(R u102 Z277 102),Z4700,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1341,Z5740,Z1341,Z1341⟩,⟨(R u109 Z2361 109),(R Z7530 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3308⟩,⟨⟨Z505,Z5201,Z505,Z505⟩,⟨(R u93 Z1496 93),(R Z6250 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2589 49),(R (R Z7722 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3531⟩,⟨⟨Z904,Z5366,Z904,Z904⟩,⟨Z1765,(R Z6747 u64 64),Z1765,Z1765⟩,(R Z2810 u39 39),Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4418 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,Z5581,Z1139,Z1139⟩,⟨(R u44 Z2199 44),Z7317,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3048 u127 127)⟩,⟨⟨Z331,(R (R Z4732 u63 63) u127 127),Z331,Z331⟩,⟨Z1380,Z5845,Z1380,Z1380⟩,⟨(R u49 Z2490 49),(R Z7582 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R u76 Z546 76),Z5236,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),(R Z6408 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2651 u36 36),Z3589⟩,⟨⟨Z941,(R (R Z5411 u63 63) u127 127),Z941,Z941⟩,⟨(R u100 Z1848 100),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2865 u24 24) u64 64),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4032,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z5452,Z992,Z992⟩,⟨(R u103 Z2022 103),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2946⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4510 u63 63) u127 127),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1195 u88 88),Z5645,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z7371 u104 104),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z380,Z4831,Z380,Z380⟩,⟨Z1422,Z5869,Z1422,Z1422⟩,⟨Z2522,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2522,Z2522⟩,Z3422⟩,⟨⟨Z724,(R (R Z5297 u63 63) u127 127),Z724,Z724⟩,⟨Z1606,(R (R Z6480 u24 24) u88 88),Z1606,Z1606⟩,(R u49 Z2687 49),Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4250 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5502 u63 63) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2116 109),Z7202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2984⟩,⟨⟨(R u65 Z221 65),Z4656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R (R Z5701 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3205⟩,⟨⟨(R u14 Z465 14),Z4885,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1484 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5325,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6567 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2772 102),Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5567,Z1102,Z1102⟩,⟨Z2180,(R (R Z7235 u24 24) u88 88),Z2180,Z2180⟩,Z3009⟩,⟨⟨(R u102 Z289 102),(R (R Z4707 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1353,Z5745,Z1353,Z1353⟩,⟨(R u45 Z2386 45),Z7555,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3313 u127 127)⟩,⟨⟨Z525,Z5206,Z525,Z525⟩,⟨Z1500,Z6288,Z1500,Z1500⟩,⟨(R u113 Z2603 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩,⟨⟨Z921,Z5371,Z921,Z921⟩,⟨(R (R Z1788 u36 36) u39 39),Z6801,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2820,Z3799⟩⟩,⟨⟨⟨Z113,Z4426,Z113,Z113⟩,⟨(R Z1144 u88 88),(R (R Z5586 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2231,(R Z7324 u104 104),Z2231,Z2231⟩,Z3052⟩,⟨⟨(R u103 Z336 103),Z4777,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1400,Z5850,Z1400,Z1400⟩,⟨(R u49 Z2505 49),Z7619,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩,⟨⟨Z554,Z5244,Z554,Z554⟩,⟨(R u93 Z1535 93),Z6426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2659,Z3613⟩,⟨⟨Z960,(R (R Z5416 u63 63) u127 127),Z960,Z960⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z6889 u24 24) u88 88),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,Z2877,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5461,Z999,Z999⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z7116 u24 24) u88 88),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z2959⟩,⟨⟨(R u76 Z175 76),Z4534,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1199 u88 88),Z5650,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2302 45),Z7492,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4836,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1431,Z5978,Z1431,Z1431⟩,⟨(R u49 Z2526 49),(R (R Z7658 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5304,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6486 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2731 u101 101),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4258,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5507 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2133,Z7206,Z2133,Z2133⟩,Z2988⟩,⟨⟨Z247,(R (R Z4671 u63 63) u127 127),Z247,Z247⟩,⟨Z1322,(R (R Z5707 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7517 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3209⟩,⟨⟨(R u14 Z478 14),Z4895,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1488 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2575,Z2575⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5341,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6656,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u102 Z2776 102),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4361,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),Z5573,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2185 u108 108),Z7259,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3029⟩,⟨⟨Z302,(R (R Z4719 u63 63) u127 127),Z302,Z302⟩,⟨(R Z1357 u92 92),Z5750,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7569 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3317⟩,⟨⟨(R Z534 u12 12),Z5216,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z6356 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2613 113),(R Z7805 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3566⟩,⟨⟨Z926,Z5400,Z926,Z926⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z6817 u64 64),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R Z2835 u127 127),Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4458,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5602,Z1148,Z1148⟩,⟨(R Z2236 u108 108),(R (R Z7333 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3061⟩,⟨⟨Z343,Z4786,Z343,Z343⟩,⟨Z1404,Z5857,Z1404,Z1404⟩,⟨(R u113 Z2509 113),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5255,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2663,Z3617⟩,⟨⟨Z970,Z5426,Z970,Z970⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,(R (R Z2890 u88 88) u104 104),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4048 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z5489,Z1009,Z1009⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R Z7127 u64 64) u92 92),(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,Z2970⟩,⟨⟨(R u100 Z180 100),Z4546,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1278,Z5658,Z1278,Z1278⟩,⟨(R u109 Z2314 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),(R Z5988 u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨Z776,Z5308,Z776,Z776⟩,⟨(R u80 Z1648 80),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2757 u38 38),Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2151 44),Z7218,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2992⟩,⟨⟨(R u14 Z261 14),(R (R Z4691 u63 63) u127 127),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨(R u109 Z2356 109),Z7525,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3304⟩,⟨⟨Z495,Z4901,Z495,Z495⟩,⟨(R u93 Z1492 93),Z6240,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),(R (R Z7706 u92 92) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3509⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5350,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6715,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u102 Z2780 102),Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4396,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,Z5577,Z1127,Z1127⟩,⟨(R u44 Z2193 44),(R (R Z7308 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3041⟩,⟨⟨(R Z323 u39 39),(R (R Z4727 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,Z5840,Z1368,Z1368⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7576 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u76 Z542 76),Z5228,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6396,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2617 113),Z3582⟩,⟨⟨Z932,(R (R Z5407 u63 63) u127 127),Z932,Z932⟩,⟨(R u103 Z1808 103),(R (R Z6824 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2846,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4467 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),(R (R Z5607 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z7338 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u44 Z3068 44)⟩,⟨⟨Z347,Z4800,Z347,Z347⟩,⟨(R Z1409 u92 92),(R (R Z5861 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2513 113),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5264,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1567 29),(R (R Z6460 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u100 Z2670 100),Z3632⟩,⟨⟨Z981,Z5436,Z981,Z981⟩,⟨(R u102 Z1969 102),(R (R Z6979 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2902 49),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,(R (R Z5442 u63 63) u127 127),Z988,Z988⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7083 u24 24) u88 88),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u113 Z2934 113)⟩,⟨⟨Z147,Z4498,Z147,Z147⟩,⟨Z1191,Z5640,Z1191,Z1191⟩,⟨(R u44 Z2254 44),(R Z7347 u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3089⟩,⟨⟨Z366,Z4819,Z366,Z366⟩,⟨Z1417,Z5866,Z1417,Z1417⟩,⟨(R u113 Z2518 113),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3412⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5294,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6474 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2676,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4236,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5498 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u45 Z2096 45),Z7175,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2979⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4552 u63 63) u127 127),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u93 Z1293 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3197⟩,⟨⟨(R u65 Z452 65),(R (R Z4858 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1476 29),(R Z6058 u92 92),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2553 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5320,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6510 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2769,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4312 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z5540,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2171,(R (R Z7229 u24 24) u88 88),Z2171,Z2171⟩,Z2997⟩,⟨⟨(R u102 Z283 102),Z4704,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1342,Z5741,Z1342,Z1342⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7533,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3310⟩,⟨⟨(R Z510 u78 78),Z5203,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),(R Z6252 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2590 49),(R Z7724 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3536⟩,⟨⟨Z906,Z5368,Z906,Z906⟩,⟨Z1785,Z6766,Z1785,Z1785⟩,(R u103 Z2816 103),Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4419 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5583 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2209,(R (R Z7320 u24 24) u88 88),Z2209,Z2209⟩,Z3049⟩,⟨⟨Z332,Z4768,Z332,Z332⟩,⟨Z1381,(R (R Z5846 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u49 Z2496 49),(R Z7583 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3328⟩,⟨⟨(R u76 Z547 76),Z5240,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),Z6410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2652 u36 36),Z3591⟩,⟨⟨Z945,Z5413,Z945,Z945⟩,⟨(R u100 Z1854 100),(R Z6834 u92 92),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2867,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R Z5453 u63 63) u127 127),Z993,Z993⟩,⟨(R u103 Z2023 103),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2952⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4511 u63 63) u127 127),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1196 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z7385,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u80 Z381 80),Z4833,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1424,(R (R Z5870 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u49 Z2523 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5300,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6482 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2708 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4251 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),Z5503,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7203 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2985⟩,⟨⟨(R u65 Z226 65),Z4662,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R (R Z5704 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2329,(R Z7512 u92 92),Z2329,Z2329⟩,Z3206⟩,⟨⟨(R u14 Z466 14),Z4887,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),(R Z6126 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2557 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3493⟩,⟨⟨Z830,(R (R Z5326 u63 63) u127 127),Z830,Z830⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,Z2773,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5569,Z1105,Z1105⟩,⟨Z2182,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2182,Z2182⟩,(R Z3020 u63 63)⟩,⟨⟨(R u102 Z292 102),(R (R Z4708 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1354 u92 92),(R (R Z5746 u63 63) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2395 45),(R Z7556 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3314 u127 127)⟩,⟨⟨Z530,(R (R Z5207 u63 63) u127 127),Z530,Z530⟩,⟨(R u29 Z1501 29),Z6350,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2604 113),(R (R Z7732 u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3559⟩,⟨⟨Z922,(R (R Z5372 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1789 u36 36),(R (R Z6806 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u103 Z2823 103),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4442,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z5592,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2232,Z7326,Z2232,Z2232⟩,(R u44 Z3055 44)⟩,⟨⟨Z340,Z4781,Z340,Z340⟩,⟨Z1401,(R (R Z5851 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u113 Z2506 113),Z7620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩,⟨⟨Z555,Z5245,Z555,Z555⟩,⟨(R Z1552 u78 78),Z6444,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u100 Z2660 100),Z3614⟩,⟨⟨Z967,(R (R Z5417 u63 63) u127 127),Z967,Z967⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6905 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R Z2887 u104 104),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4045 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5462,Z1003,Z1003⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z2962⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4536,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1200,(R (R Z5651 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u45 Z2304 45),Z7496,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z406,(R (R Z4837 u63 63) u127 127),Z406,Z406⟩,⟨(R Z1437 u12 12),(R (R Z5982 u24 24) u88 88),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2527 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨(R u80 Z755 80),Z5305,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6487 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2734,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5508 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2136,Z7209,Z2136,Z2136⟩,Z2989⟩,⟨⟨(R u14 Z249 14),(R (R Z4672 u63 63) u127 127),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1323,Z5732,Z1323,Z1323⟩,⟨(R u45 Z2335 45),(R Z7519 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3301⟩,⟨⟨(R Z483 u12 12),Z4896,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2576 49),(R Z7688 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5345,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1736 u36 36),(R Z6672 u64 64),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u102 Z2777 102),Z3758⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R Z1118 u24 24),Z5574,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2186 u108 108),Z7262,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3033⟩,⟨⟨Z305,(R (R Z4720 u63 63) u127 127),Z305,Z305⟩,⟨Z1358,(R (R Z5751 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u109 Z2421 109),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3318⟩,⟨⟨(R Z536 u12 12),Z5217,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R Z6360 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2614 113),(R Z7806 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3569⟩,⟨⟨Z927,Z5401,Z927,Z927⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4462,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5603,Z1164,Z1164⟩,⟨(R Z2237 u108 108),(R (R Z7334 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u103 Z344 103),Z4796,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,Z5858,Z1406,Z1406⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨(R u76 Z593 76),(R (R Z5257 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u100 Z2664 100),Z3618⟩,⟨⟨Z971,Z5429,Z971,Z971⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R (R Z2891 u88 88) u104 104),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4190,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1010 u24 24),Z5490,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),(R Z7162 u64 64),(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,Z2973⟩,⟨⟨(R u76 Z181 76),Z4548,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1281 93),Z5660,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z6006,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5309 u63 63) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6494 u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2762,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4298,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z5526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z2152 44),Z7221,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2993⟩,⟨⟨(R u14 Z264 14),(R (R Z4692 u63 63) u127 127),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1330,Z5736,Z1330,Z1330⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7527,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3305⟩,⟨⟨(R u76 Z499 76),(R (R Z4902 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z6244,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2586 49),(R (R Z7709 u92 92) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5351 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1753 100),(R (R Z6719 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2782,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4408,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,Z5578,Z1128,Z1128⟩,⟨(R u44 Z2196 44),Z7310,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3045⟩,⟨⟨Z328,(R (R Z4728 u63 63) u127 127),Z328,Z328⟩,⟨Z1369,(R (R Z5842 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u80 Z2471 80),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3323⟩,⟨⟨(R u76 Z543 76),Z5232,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),(R (R Z6402 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2628,Z3583⟩,⟨⟨Z933,Z5408,Z933,Z933⟩,⟨(R u103 Z1809 103),(R (R Z6825 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2852,Z3843⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4468 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),Z5632,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2241,(R (R Z7339 u24 24) u88 88),Z2241,Z2241⟩,(R u44 Z3072 44)⟩,⟨⟨Z353,Z4810,Z353,Z353⟩,⟨(R Z1410 u92 92),(R (R Z5862 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2514 113),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5265,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u100 Z2671 100),Z3633⟩,⟨⟨Z983,Z5438,Z983,Z983⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z6980 u24 24) u88 88),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u113 Z2921 113),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z5449,Z989,Z989⟩,⟨(R u103 Z2020 103),(R (R Z7095 u24 24) u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z4502,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1192,(R (R Z5642 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z7364,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4823,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1418,(R (R Z5867 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u113 Z2519 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5295,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2681,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4240,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,Z5500,Z1031,Z1031⟩,⟨(R u109 Z2110 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2982⟩,⟨⟨Z194,Z4650,Z194,Z194⟩,⟨Z1304,Z5699,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3198⟩,⟨⟨Z455,Z4883,Z455,Z455⟩,⟨(R u29 Z1477 29),Z6092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2554 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5322,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6528 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u102 Z2770 102),Z3730⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,(R (R Z5541 u63 63) u127 127),Z1091,Z1091⟩,⟨Z2172,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2172,Z2172⟩,Z2998⟩,⟨⟨Z285,(R (R Z4705 u63 63) u127 127),Z285,Z285⟩,⟨Z1350,(R (R Z5742 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2382,Z7536,Z2382,Z2382⟩,(R Z3311 u127 127)⟩,⟨⟨Z512,Z5204,Z512,Z512⟩,⟨(R u93 Z1498 93),Z6260,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2591 49),(R (R Z7726 u64 64) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3538⟩,⟨⟨Z907,Z5369,Z907,Z907⟩,⟨(R (R Z1786 u36 36) u39 39),Z6770,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2817,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4420 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z5584,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2229,(R Z7321 u92 92),Z2229,Z2229⟩,(R Z3050 u127 127)⟩,⟨⟨(R u103 Z333 103),Z4771,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1382,Z5847,Z1382,Z1382⟩,⟨(R u49 Z2497 49),(R (R Z7587 u64 64) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3335⟩,⟨⟨(R u76 Z548 76),Z5241,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),Z6414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2653 u36 36),Z3594⟩,⟨⟨Z955,(R (R Z5414 u63 63) u127 127),Z955,Z955⟩,⟨(R u100 Z1860 100),(R (R Z6838 u64 64) u92 92),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2868,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5458,Z997,Z997⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R Z7112 u24 24) u88 88),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,Z2953⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4512 u63 63) u127 127),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1197 u88 88),Z5647,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2297 45),Z7386,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u80 Z384 80),Z4834,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1426,(R (R Z5871 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u49 Z2524 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5301,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6483 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2714 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4252 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u92 92),(R (R Z5505 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2122 109),(R Z7204 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2986⟩,⟨⟨(R u65 Z232 65),Z4665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5705,Z1317,Z1317⟩,⟨(R u45 Z2330 45),(R Z7513 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3207⟩,⟨⟨(R u14 Z476 14),(R (R Z4888 u63 63) u127 127),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1486 93),Z6158,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5335,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6596,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u102 Z2774 102),Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5570,Z1114,Z1114⟩,⟨(R Z2183 u108 108),(R Z7239 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3023⟩,⟨⟨(R Z294 u78 78),Z4716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1355 u92 92),Z5747,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2409 109),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3315 u127 127)⟩,⟨⟨Z531,Z5211,Z531,Z531⟩,⟨(R u29 Z1502 29),Z6352,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2605 113),Z7784,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3563⟩,⟨⟨Z923,Z5398,Z923,Z923⟩,⟨(R Z1791 u39 39),Z6809,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2829 103),Z3814⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5593,Z1146,Z1146⟩,⟨Z2233,Z7327,Z2233,Z2233⟩,Z3056⟩,⟨⟨(R u103 Z341 103),Z4782,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1402,(R (R Z5852 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u113 Z2507 113),(R Z7622 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3347⟩,⟨⟨Z557,(R (R Z5246 u63 63) u127 127),Z557,Z557⟩,⟨Z1553,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1553,Z1553⟩,Z2661,Z3615⟩,⟨⟨Z968,Z5418,Z968,Z968⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6947 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R Z2888 u88 88),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4046 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z5463 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7125 u92 92),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z2964⟩,⟨⟨(R u76 Z178 76),Z4538,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1254,(R (R Z5652 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7500 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),Z4845,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1438 u12 12),(R (R Z5984 u24 24) u88 88),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2530 49),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨(R u80 Z757 80),(R (R Z5306 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6488 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2736,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2148 44),Z7213,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z2990⟩,⟨⟨(R u14 Z255 14),Z4681,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1327,Z5733,Z1327,Z1327⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7520 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3302⟩,⟨⟨(R u76 Z488 76),(R (R Z4897 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R Z6190 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2577 49),(R Z7699 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5347,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z6708 u64 64),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,Z2778,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4366 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z5575,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2188 u108 108),Z7280,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3034⟩,⟨⟨Z308,Z4722,Z308,Z308⟩,⟨(R Z1359 u92 92),(R (R Z5752 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3319⟩,⟨⟨(R u76 Z539 76),Z5219,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6368,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2615 113),Z7840,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩,⟨⟨Z930,(R (R Z5402 u63 63) u127 127),Z930,Z930⟩,⟨(R u100 Z1799 100),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2841,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4465 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5605,Z1167,Z1167⟩,⟨(R Z2238 u108 108),(R (R (R Z7335 u24 24) u88 88) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u103 Z345 103),Z4797,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1407 u92 92),(R (R Z5859 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2511 113),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5261,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z6456 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u100 Z2666 100),Z3619⟩,⟨⟨Z979,(R (R Z5430 u63 63) u127 127),Z979,Z979⟩,⟨(R u102 Z1967 102),(R (R Z6976 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z2892 u88 88) u104 104),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u24 24),(R (R Z5493 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2054 u38 38) u39 39),Z7170,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,Z2975⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4549 u63 63) u127 127),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u93 Z1286 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3183⟩,⟨⟨(R u65 Z441 65),Z4855,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z6024,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5310,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6496 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u102 Z2763 102),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4302,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5527,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,Z7224,Z2156,Z2156⟩,Z2994⟩,⟨⟨(R Z270 u38 38),Z4696,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1332,(R (R Z5737 u63 63) u127 127),Z1332,Z1332⟩,⟨(R u109 Z2358 109),Z7528,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3306⟩,⟨⟨(R u76 Z500 76),(R (R Z4903 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),(R (R Z6246 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2587 49),(R Z7720 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3527⟩,⟨⟨Z883,Z5358,Z883,Z883⟩,⟨(R u102 Z1755 102),Z6729,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2787,Z3765⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4413,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1131,Z5579,Z1131,Z1131⟩,⟨(R u44 Z2197 44),Z7314,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3046 u127 127)⟩,⟨⟨Z329,(R (R Z4730 u63 63) u127 127),Z329,Z329⟩,⟨Z1370,Z5843,Z1370,Z1370⟩,⟨(R u80 Z2477 80),(R Z7579 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3324⟩,⟨⟨(R u76 Z544 76),Z5233,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6404 u24 24) u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2646,Z3585⟩,⟨⟨Z934,Z5409,Z934,Z934⟩,⟨(R u103 Z1810 103),(R (R Z6826 u24 24) u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2862 u24 24) u64 64),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z5633,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2243 44),(R (R Z7340 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3079⟩,⟨⟨Z354,Z4811,Z354,Z354⟩,⟨(R Z1411 u92 92),Z5863,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2515 113),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5266,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2672,Z3635⟩,⟨⟨Z984,Z5439,Z984,Z984⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u113 Z2927 113),Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30612 ok30612)
