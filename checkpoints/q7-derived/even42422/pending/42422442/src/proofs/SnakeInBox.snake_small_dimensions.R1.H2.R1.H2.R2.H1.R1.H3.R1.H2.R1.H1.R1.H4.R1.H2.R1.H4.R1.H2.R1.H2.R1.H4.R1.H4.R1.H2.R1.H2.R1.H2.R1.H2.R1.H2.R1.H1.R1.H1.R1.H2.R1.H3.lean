import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201096216) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 8264925063722461151272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 15570526312) (lf 141300197744825) (lf 141300197744825)) (lf 128108608430249)) (node (node (lf 4899282953) (lf 963875879145439267) (lf 4899282953) (lf 4899282953)) (node (lf 7315234853) (lf 9297969756748374245422) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 1130534361507938372) (lf 110514274869385) (lf 110514274869385)) (lf 16443662515)) (node (node (lf 29138736029715) (lf 9297978751853001097240) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 117661166649416) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 81373255860236) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 10330573028832560988168) (lf 8265105201110486532124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992472) (lf 10403037198) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 942147) (lf 12348686392) (lf 942147) (lf 942147)) (lf 3227975))) (node (node (node (lf 1597587) (lf 864777994370547742) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 8265006128515753967656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459205866317692932) (lf 882795697320525860) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16175177963)) (node (node (lf 1006739467) (lf 14362001475) (lf 1006739467) (lf 1006739467)) (node (lf 3154468879) (lf 8265105211006091182126) (lf 3154468879) (lf 3154468879)) (node (lf 1933452) (lf 140754334302278) (lf 1933452) (lf 1933452)) (lf 7986667575)) (node (node (lf 12147957909) (lf 138548666662936) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 1130484879457419272) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973286937) (lf 91268994875406) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 972878684850651272) (lf 8855193846986918133790) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056381) (lf 1130538755930636302) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 13288210502) (lf 7315726437) (lf 7315726437)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 864785690750451747) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 7379481350381815316524) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 891803996086911014) (lf 127008023060679) (lf 127008023060679)) (lf 1648379043718709350)) (node (node (lf 11611119757) (lf 7379400274593406222360) (lf 11611119757) (lf 11611119757)) (node (lf 4362461229) (lf 8265105214304626065460) (lf 4362461229) (lf 4362461229)) (node (lf 1990867) (lf 1130538760896692312) (lf 1990867) (lf 1990867)) (lf 7852466233)) (node (node (lf 118207768879251) (lf 92369446043676) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 1130533257969762312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 134150351650836) (lf 2056403) (lf 2056403)) (lf 3227941)) (node (node (lf 10551960965571011592206) (lf 9297969747952281223198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 1130494776001740822) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 134154915053656) (lf 15906676901) (lf 15906676901)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 9298023798844391161900) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 1130522266074546232) (lf 57729259986953) (lf 57729259986953)) (lf 62129722695761)) (node (node (lf 1006739465) (lf 7379472332187444281368) (lf 1006739465) (lf 1006739465)) (node (lf 12282405043) (lf 9298239977124063477814) (lf 12282405043) (lf 12282405043)) (node (lf 134154915823764) (lf 6124994647185017716744) (lf 134154915823764) (lf 134154915823764)) (lf 1153060609606975676)) (node (node (lf 7896026202252887867526) (lf 7379508363183486566428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 1130504670935449612) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 29140078370853) (lf 9298239963929923944478) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 12349038648) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 7969822193439333613606) (lf 15638257863) (lf 15638257863)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7084360464600666636328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 16846258284) (lf 140750441922748) (lf 140750441922748)) (lf 1080992019110461608)) (node (node (lf 110511187370119) (lf 1080969474624847936) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 8264961095818015064110) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 140754334285892) (lf 128107668906181) (lf 128107668906181)) (lf 2007157)) (node (node (lf 10182836929063844724740) (lf 9298023787849274884120) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 8855446079352376918102) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 107761535320076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 101715094462601) (lf 9298167905236374257692) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 747682759824424974) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 130854232637496) (lf 1876163) (lf 1876163)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 1135014319085289502) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 8855337967672552390696) (lf 2751782949) (lf 2751782949)) (node (lf 1646789) (lf 1130522264732368932) (lf 1646789) (lf 1646789)) (lf 15906726061)) (node (node (lf 765696608578928779) (lf 15033983072) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 96218744414351) (lf 9298167915131978907694) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 138004547862608) (lf 16040648847) (lf 16040648847)) (lf 135805928259766)) (node (node (lf 12147925125) (lf 8264852999531353325596) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 738675560167014408) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 118756785979406) (lf 119311441666201) (lf 119311441666201)) (lf 3522841)) (node (node (lf 1302683) (lf 7084324430306089467934) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 1130494775867523092) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 130855172161606) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 1080958479508570156) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 9297942734051098345516) (lf 7046897705) (lf 7046897705)) (node (lf 15503777927) (lf 1130522264866586662) (lf 15503777927) (lf 15503777927)) (lf 132507192090799)) (node (node (lf 2080497671) (lf 85772107743256) (lf 2080497671) (lf 2080497671)) (node (lf 532527) (lf 131953475846196) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 1130538761970434152) (lf 16309182611) (lf 16309182611)) (lf 1693418338057388088)) (node (node (lf 100615582834823) (lf 7084324429206577840156) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 140747891343368) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 101165136543766) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 999903581552459926) (lf 100066161770526) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 85222218137622) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 135255500439656) (lf 1892455) (lf 1892455)) (lf 3424633))) (node (node (node (lf 13355786375) (lf 1135006073083625524) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 109962706092076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 1130537659237564472) (lf 57730333745221) (lf 57730333745221)) (lf 13577312605488510992464)) (node (node (lf 5435940873) (lf 94568200896536) (lf 5435940873) (lf 5435940873)) (node (lf 16308953267) (lf 8265042170506912530496) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 101164197019656) (lf 65426915254343) (lf 65426915254343)) (lf 141304224686273)) (node (node (lf 13745439023113) (lf 7084369465202851627036) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 1130512367516958732) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348696) (lf 129753378816036) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 6641602578033813061672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 13154345028) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1153055656166457382) (lf 16040911015) (lf 16040911015)) (lf 810737553325326360)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 98967321215016) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 16846323828) (lf 581699) (lf 581699)) (lf 7449976939)) (node (node (lf 110512261111941) (lf 12886237248) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 7379562416274619760686) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 1130522267014070342) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16443662517)) (node (node (lf 99516339626131) (lf 8265105198911463276568) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 129751768203276) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 119307280490633) (lf 138548935098396) (lf 119307280490633) (lf 119307280490633)) (node (lf 516123) (lf 891797947900542990) (lf 516123) (lf 516123)) (node (lf 1892547) (lf 108864805060676) (lf 1892547) (lf 1892547)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 774711505823563816) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 117659019165736) (lf 2751782921) (lf 2751782921)) (node (lf 1613957) (lf 1071946881670430756) (lf 1613957) (lf 1613957)) (lf 139104396091565)) (node (node (lf 24740957888517) (lf 16107724912) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973531790) (lf 135250333057104) (lf 15973531790) (lf 15973531790)) (lf 1112522164304265398)) (node (node (lf 47830836387863) (lf 6346436651858344083484) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 1130504670667014152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 135249460641806) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 9297933719155262193694) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 85222083919892) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 14496235600) (lf 7852564517) (lf 7852564517)) (lf 3260777))) (node (node (node (lf 1543577607) (lf 11543273516) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 1130534359494672422) (lf 48933166964805) (lf 48933166964805)) (lf 16040943791)) (node (node (lf 96217938911371) (lf 8264852997332330070040) (lf 96217938911371) (lf 96217938911371)) (node (lf 532525) (lf 9298023804341949300790) (lf 532525) (lf 532525)) (node (lf 16443400389) (lf 1130538762373087342) (lf 16443400389) (lf 16443400389)) (lf 2056435)) (node (node (lf 118208171532435) (lf 6641611578635998052380) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 1130484879725854732) (lf 3825655861) (lf 3825655861)) (node (lf 6510338079) (lf 135249997512726) (lf 6510338079) (lf 6510338079)) (lf 3326247)) (node (node (lf 319523) (lf 8855301933377975222302) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 1130534358420930582) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 135255903092846) (lf 7047274535) (lf 7047274535)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 864791188308672547) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8855446056262632734764) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1130512371275055172) (lf 48933703852041) (lf 48933703852041)) (lf 141303419347177)) (node (node (lf 663565) (lf 7379481339386699038744) (lf 663565) (lf 663565)) (node (lf 64325255864357) (lf 8855401031261475225664) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 118756383326216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304157569216)) (node (node (lf 48929945346057) (lf 7379562406379015110684) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 1130522263121756172) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490649) (lf 107763280150566) (lf 141302345490649) (lf 141302345490649)) (lf 3522881)) (node (node (lf 125905692598437) (lf 7895981175048344272936) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 13288562758) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 140753058463824) (lf 1908841) (lf 1908841)) (lf 900803493190197272)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 8855256902879259574312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 2097403) (lf 1630403) (lf 1630403)) (lf 1126030764565946538)) (node (node (lf 900812293645844612) (lf 1135017070347386952) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763674252) (lf 105564793733166) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 1130534361642156102) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16443547829)) (node (node (lf 99516339658901) (lf 9298167903037351002136) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 138554572243056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 9002749775282748817420) (lf 5973401625) (lf 5973401625)) (lf 3178773)) (node (node (lf 972861642219094152) (lf 6715371534432717832222) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 129755526299716) (lf 1925283) (lf 1925283)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 131952670539816) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 140748495478820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676909)) (node (node (lf 11610988683) (lf 6198808653873847435288) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260750) (lf 7379562419573154644020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 1130531064315183192) (lf 6510223433) (lf 6510223433)) (lf 7986815033)) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 85221278613512) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 101165002326036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927)) (node (node (lf 103364630364308) (lf 8855220868584682405918) (lf 103364630364308) (lf 103364630364308)) (node (lf 1548349) (lf 1130538756333289492) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 16375513168) (lf 15638241477) (lf 15638241477)) (lf 3162479))) (node (node (node (lf 2617368583) (lf 1080959579020197934) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 7379562415175108132908) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 1130511270958104632) (lf 57729796874311) (lf 57729796874311)) (lf 7584211053)) (node (node (lf 10671480967) (lf 8855193843688383250456) (lf 10671480967) (lf 10671480967)) (node (lf 925761) (lf 109963377180726) (lf 925761) (lf 925761)) (node (lf 16443449493) (lf 76974940848136) (lf 16443449493) (lf 16443449493)) (lf 14020088513050138345532)) (node (node (lf 118209782145159) (lf 8264925057125391384604) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 1130493675819008012) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 1107967979624726550) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 16845668388) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631)) (lf 3416479))) (node (node (node (lf 4899020807) (lf 1080963977066709046) (lf 4899020807) (lf 4899020807)) (node (lf 15772016811) (lf 131952938975276) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877768) (lf 1130522266879852612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140753663541480)) (node (node (lf 12013707411) (lf 95667712540696) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 123158187999296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 17180983304) (lf 122610110881991) (lf 122610110881991)) (lf 1157563658807279808)) (node (node (lf 48932092846101) (lf 105563585773596) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703145) (lf 1098963530625744908) (lf 106115288703145) (lf 106115288703145)) (node (lf 17181712606) (lf 135251071254566) (lf 17181712606) (lf 17181712606)) (lf 3293509)) (node (node (lf 125906229502117) (lf 6641611585233067819048) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 14496235547) (lf 12819292319) (lf 12819292319)) (lf 7047028777) (lf 1134996726496591896))))) (node (node (node (node (node (lf 90119) (lf 13087473688) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 8855220874082240544808) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 15570264168) (lf 141300197728441) (lf 141300197728441)) (lf 132506789388457)) (node (node (lf 40134926082057) (lf 963875879145463872) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234829) (lf 98967723868206) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 1130537660042870852) (lf 128107668906183) (lf 128107668906183)) (lf 16577880275)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 123158724870216) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326211)) (node (node (lf 10330573028832560971784) (lf 8855401011470265925660) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 833265998702641304) (lf 16845488142) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892581) (lf 118759604551736) (lf 1892581) (lf 1892581)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 1080953531370700830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 8855301938875533361192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 1130511269615927332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057873069)) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 8855401021365870575662) (lf 3154436111) (lf 3154436111)) (node (lf 15839297676) (lf 118757658394704) (lf 15839297676) (lf 15839297676)) (lf 13798700558169410289718)) (node (node (lf 99516339626117) (lf 6641539521041959993372) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1130485978969063432) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 101164599672846) (lf 15101272279) (lf 15101272279)) (lf 3408153)) (node (node (lf 237595) (lf 9297915704756752678942) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 1130485979774369812) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 118760544075846) (lf 7852597349) (lf 7852597349)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 864785697394393132) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 7895990184446622285868) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 1130512369261789222) (lf 118210990497927) (lf 118210990497927)) (lf 13503521126143666995246)) (node (node (lf 774704907278172292) (lf 7895909108658213191704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 385069) (lf 8855401024664405458996) (lf 385069) (lf 385069)) (node (lf 1728659) (lf 1130533264412213352) (lf 1728659) (lf 1728659)) (lf 7047159865)) (node (node (lf 87421443301511) (lf 6420241642551826022428) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 1130534357481406472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 135249863294996) (lf 1728667) (lf 1728667)) (lf 3260709)) (node (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 1130504671606538262) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 135254426697816) (lf 16443547845) (lf 16443547845)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 878307492533633076) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 105564659515436) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852101) (lf 1130531062167699512) (lf 48933703852101) (lf 48933703852101)) (lf 7584194665)) (node (node (lf 122893) (lf 8264916047727113371672) (lf 122893) (lf 122893)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 134154513055892) (lf 7305586267904576503816) (lf 134154513055892) (lf 134154513055892)) (lf 1153060609606910140)) (node (node (lf 7896026205551489900678) (lf 7896017197248293535772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 882790748511567884) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 108862657576996) (lf 53332555800657) (lf 53332555800657)) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 131951999451166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 16845832248) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831)) (lf 878287699444989976)))) (node (node (node (node (lf 1204357) (lf 810737553593761820) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7379508369780556333096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 15973179502) (lf 140750441922744) (lf 140750441922744)) (lf 1049465172316979368)) (node (node (lf 110512261111943) (lf 1135012670153392192) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 8855256906177794457646) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 108862053679174) (lf 119310502109321) (lf 119310502109321)) (lf 8389566517)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 9298167937122211463254) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 108861046964236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 119307280507017) (lf 123155772080156) (lf 119307280507017) (lf 119307280507017)) (node (lf 499739) (lf 1130504671069667342) (lf 499739) (lf 499739)) (node (lf 1876131) (lf 134152767569976) (lf 1876131) (lf 1876131)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 1044925283906158628) (lf 13490495621) (lf 13490495621)) (lf 16175177957)) (node (node (lf 1155085) (lf 1135039058432458864) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845455) (lf 130852286480464) (lf 16040845455) (lf 16040845455)) (lf 135805928128694)) (node (node (lf 6641530511650192507012) (lf 8855148809891132719132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1130493675550572552) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 127552879132686) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 1269907) (lf 7895981169550786134046) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 1130504671472320532) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 134153707094086) (lf 7315693637) (lf 7315693637)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 95669054717996) (lf 7046766601) (lf 7046766601)) (node (lf 8486466154191170060422) (lf 1044926383417786406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194343)) (node (node (lf 3154370575) (lf 6420178589958019465240) (lf 3154370575) (lf 3154370575)) (node (lf 7583834159) (lf 138550545711156) (lf 7583834159) (lf 7583834159)) (node (lf 14564352197) (lf 1130534364192292972) (lf 14564352197) (lf 14564352197)) (lf 1693417238545760312)) (node (node (lf 118207768879239) (lf 7895981168451274506268) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 140754333794312) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 108861718052886) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107757) (lf 1130522263792844822) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 17181769832) (lf 7449944167) (lf 7449944167)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 8265105209906579554348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 1130538758749208632) (lf 48933166948361) (lf 48933166948361)) (lf 132507192107241)) (node (node (lf 663567) (lf 6641611576436974796824) (lf 663567) (lf 663567)) (node (lf 8929043885775664726162) (lf 9298059838636526469184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 107761266884616) (lf 48934106488855) (lf 48934106488855)) (lf 141304224555201)) (node (node (lf 31337759301653) (lf 8264961085922410414108) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825541145) (lf 85221547048972) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348688) (lf 135250937036836) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193)) (node (node (lf 88255274414894044026257412) (lf 6715389554328785485864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 16845930564) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 1153056756886061112) (lf 16577781959) (lf 16577781959)) (lf 810731500307120152)))) (node (node (node (node (lf 1204359) (lf 1080953531236483100) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 16510050422) (lf 614467) (lf 614467)) (lf 16040960235)) (node (node (lf 110512261243017) (lf 12885450816) (lf 110512261243017) (lf 110512261243017)) (node (lf 846771849111306380) (lf 7896071250339426730030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 1044943975603830854) (lf 972888033719779464) (lf 972888033719779464)) (lf 16980549861)) (node (node (lf 10537312403) (lf 8855401009271242670104) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 9298240000213807661152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 134149814779916) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 119309428007061) (lf 6346436652957855711262) (lf 119309428007061) (lf 119309428007061)) (node (lf 1007679) (lf 85221681266702) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 13153992772) (lf 1892515) (lf 1892515)) (lf 3539287))) (node (node (node (lf 4630618117) (lf 810740302842593320) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 8855446054063609479208) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (lf 16175177901)) (node (node (lf 9887652997285959254020) (lf 16912769148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 7379517383576880857140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15973728398) (lf 138005219033168) (lf 15973728398) (lf 15973728398)) (lf 7986913385)) (node (node (lf 47832447000599) (lf 6420223628153316507676) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 882790748243132424) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 17181032462) (lf 778333) (lf 778333)) (lf 3522845)) (node (node (lf 10478164998020038606868) (lf 94568603549726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 1130522263658627092) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 15570108496) (lf 6778560549) (lf 6778560549)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 7084369473998944649260) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1130537658029604902) (lf 57729259987013) (lf 57729259987013)) (lf 16040911023)) (node (node (lf 10671480971) (lf 86871619387416) (lf 10671480971) (lf 10671480971)) (node (lf 925741) (lf 105565330604086) (lf 925741) (lf 925741)) (node (lf 16443400341) (lf 1130538762775740532) (lf 16443400341) (lf 16443400341)) (lf 2056427)) (node (node (lf 100615985488007) (lf 7084333436405832597532) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 10403020812) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 17181098006) (lf 6376054815) (lf 6376054815)) (lf 3244337)) (node (node (lf 352291) (lf 9298023791147809767454) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 1130537656955863062) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 135256305746036) (lf 7449927751) (lf 7449927751)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 864791188510081078) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 9298167914032467279916) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 107762542051396) (lf 57729796874249) (lf 57729796874249)) (lf 1153054011731837160)) (node (node (lf 663561) (lf 7895990173451506008088) (lf 663561) (lf 663561)) (node (lf 64325255864341) (lf 117660629778496) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 127552476479496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304157438144)) (node (node (lf 48932092846103) (lf 7896071240443822080028) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719529) (lf 1044920335097200652) (lf 106115288719529) (lf 106115288719529)) (node (lf 140752589668568) (lf 11140726822) (lf 140752589668568) (lf 140752589668568)) (lf 3547567)) (node (node (lf 99517145063557) (lf 8264916056523206393896) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 16845946950) (lf 12953575599) (lf 12953575599)) (lf 7584161865) (lf 900827138058944536)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 9297978760649094119464) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 747687708499165220) (lf 1728707) (lf 1728707)) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 13422362691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709974640019669132) (lf 7896107279136445759534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 1130537660177088582) (lf 15906414733) (lf 15906414733)) (lf 1135041812513980596)) (node (node (lf 10537345173) (lf 123155503644696) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 698134917183275016) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 81373390077966) (lf 6510288969) (lf 6510288969)) (lf 3195157)) (node (node (lf 972878684850667668) (lf 7084306415907579953182) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 1130531059349127182) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 130855037943876) (lf 1990851) (lf 1990851)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9463472261) (lf 9463472261)) (node (lf 3825541157) (lf 138549740404776) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 1130504672680280102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980484269)) (node (node (lf 95118293049477) (lf 6346382606463792283672) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 8265006135112823734324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 1130533263338471512) (lf 7583965257) (lf 7583965257)) (lf 7986683961)) (node (node (lf 84023517546404981246148614) (lf 8264898035527627112476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 137997836746760) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 107762072190996) (lf 1827027) (lf 1827027)) (lf 3522847)) (node (node (lf 103364630364300) (lf 9297942726354516951070) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362575925) (lf 140747421474836) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 16509747280) (lf 15638241445) (lf 15638241445)) (lf 3244399))) (node (node (node (lf 4764852231) (lf 1135002774548742190) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 7896071249239915102252) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 1130512370469748792) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913489)) (node (node (lf 11745222791) (lf 92369177608216) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161132335144) (lf 8265105215404137693238) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16443285653) (lf 78074452492296) (lf 16443285653) (lf 16443285653)) (lf 114852565098911132447113276)) (node (node (lf 6715326495144419672198) (lf 8855220867485170778140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 747682759690207244) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 1153056754604359702) (lf 1827031) (lf 1827031)) (lf 3506485)) (node (node (lf 1400995) (lf 8265105202209998159902) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 11141341222) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 8560036937906308562980) (lf 6912794663) (lf 6912794663)) (lf 3441021))) (node (node (node (lf 1677795333) (lf 12215148598) (lf 1677795333) (lf 1677795333)) (node (lf 8633859947400709554314) (lf 138550008840236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 1044942876092203076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140753663525096)) (node (node (lf 12013723795) (lf 8264952076524132401176) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 131954281152576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 48932092846089) (lf 7896107269240841109532) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 1130537656284774412) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 17181229094) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 6715398561528040243240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 14496784472) (lf 12819226783) (lf 12819226783)) (lf 108807456308923179341512744) (lf 1135014318682636312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 711654507528044572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 9297942731852075089960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 16846225512) (lf 106115624304824) (lf 106115624304824)) (lf 132506789159081)) (node (node (lf 79791760605869319544422404) (lf 1008911880586788928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 7379517380278345973806) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 1130538759554515012) (lf 119310502125705) (lf 119310502125705)) (lf 16577880243)) (node (node (lf 29139004497941) (lf 8265006119719660945432) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 131954818023496) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 91268860657676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 84122774184073) (lf 117658213859356) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 738675560569667598) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925349) (lf 127555697705016) (lf 1925349) (lf 1925349)) (lf 3342663))) (node (node (node (lf 1089541) (lf 1080950779504255006) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 105564391079976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 891802896575283236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980484331)) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 117659421818926) (lf 7449468967) (lf 7449468967)) (node (lf 15839297676) (lf 138003205521488) (lf 15839297676) (lf 15839297676)) (lf 135805995245751)) (node (node (lf 10537312389) (lf 7084261378811794538524) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 10402988040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 108861181181966) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 253979) (lf 92369580261406) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 9932333076) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 127556637229126) (lf 7047258181) (lf 7047258181)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 878307491996762156) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 8264925065921484406828) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 91269867634726) (lf 15503909063) (lf 15503909063)) (lf 13503521126143666995246)) (node (node (lf 1171471) (lf 8855139800492854706200) (lf 1171471) (lf 1171471)) (node (lf 7583686701) (lf 117659824472116) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 1130534363923857512) (lf 16309215443) (lf 16309215443)) (lf 1693418338862825560)) (node (node (lf 100615985504407) (lf 6641602571436743295004) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1130537656016338952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453853360282) (lf 17181081620) (lf 137453853360282) (lf 137453853360282)) (lf 3309861)) (node (node (lf 10551960982613777399822) (lf 7084369466302363254814) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 1130511268676403222) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 17181638744) (lf 16443547813) (lf 16443547813)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 963869282075697204) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 8855337969871575646252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 1130533261190987832) (lf 57729796874309) (lf 57729796874309)) (lf 7584194641)) (node (node (lf 5435940877) (lf 8855211858086892765208) (lf 5435940877) (lf 5435940877)) (node (lf 16308936883) (lf 138550679928886) (lf 16308936883) (lf 16308936883)) (node (lf 134154915709076) (lf 90169080578056) (lf 134154915709076) (lf 134154915709076)) (lf 1139548161054703804)) (node (node (lf 7896026205551422750854) (lf 8264952078723155656732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953443865) (lf 1130511268005314572) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517712) (lf 11006509092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955)) (node (node (lf 88255274414894044227608610) (lf 138549069316126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 13153894427) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 9076626837863919976486) (lf 16577847527) (lf 16577847527)) (lf 711652308504789016)))) (node (node (node (node (lf 1335429) (lf 819740898585133084) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8264952085320225423400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 16846274670) (lf 140750441906360) (lf 140750441906360)) (lf 1080992019110232232)) (node (node (lf 92919001325701) (lf 1135012667535679552) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 9297978763947629002798) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 138001997496390) (lf 128106595131529) (lf 128106595131529)) (lf 16980549875)) (node (node (lf 99516071190675) (lf 7896107267041817853976) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 123159664394326) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9395896332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 119309428007063) (lf 9298239962830412316700) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007677) (lf 882790748645785614) (lf 1007677) (lf 1007677)) (node (lf 1925351) (lf 135252279214136) (lf 1925351) (lf 1925351)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 8265105207707556298792) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 1130531060825522212) (lf 125907571875973) (lf 125907571875973)) (lf 132507057823917)) (node (node (lf 1946263563) (lf 16107462768) (lf 1946263563) (lf 1946263563)) (node (lf 105015105872015) (lf 9298239972726016966702) (lf 105015105872015) (lf 105015105872015)) (node (lf 15973728454) (lf 138004682096720) (lf 15973728454) (lf 15973728454)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 747682759421771784) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 130851414065166) (lf 15101272217) (lf 15101272217)) (lf 3391773)) (node (node (lf 1269899) (lf 8264916051025648255006) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 1130511268542185492) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 135253218738246) (lf 7315693605) (lf 7315693605)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 7379508371979579588652) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1130531060959739942) (lf 1646665) (lf 1646665)) (lf 132507192058031)) (node (node (lf 25840603750411) (lf 7084261376612771282968) (lf 25840603750411) (lf 25840603750411)) (node (lf 925743) (lf 7379562420672666271798) (lf 925743) (lf 925743)) (node (lf 16443449555) (lf 1130537662727225452) (lf 16443449555) (lf 16443449555)) (lf 1024123)) (node (node (lf 118209782161559) (lf 9297933718055750565916) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 698136016963354636) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 10066984982) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 8191210140077751713934) (lf 7896071241543333707806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1130531059885998102) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 134156257230956) (lf 7986815079) (lf 7986815079)) (lf 3506553))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 8855401020266358947884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 140754334187576) (lf 57729259970569) (lf 57729259970569)) (lf 141303419363565)) (node (node (lf 106505) (lf 6715398552731947221016) (lf 106505) (lf 106505)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 108860778528776) (lf 65426915254295) (lf 65426915254295)) (lf 141303419248833)) (node (node (lf 48929945346069) (lf 9297978754052024352796) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 137998105182220) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457315920) (lf 17181212708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961)) (node (node (lf 99517413531813) (lf 7084324435803647606824) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 13288128539) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 140750642348100) (lf 16577781927) (lf 16577781927)) (lf 819738698689306648)))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 7896026211044618059816) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 16846340214) (lf 680003) (lf 680003)) (lf 15906726059)) (node (node (lf 756688309476966532) (lf 13087801408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763674276) (lf 8265006131814288850990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 1130531063107223622) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664461493)) (node (node (lf 12147925139) (lf 9298122867041077215256) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 135249326424076) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 119309428007049) (lf 6420223629252828135454) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007667) (lf 137998239399950) (lf 1007667) (lf 1007667)) (node (lf 1990891) (lf 118760409858116) (lf 1990891) (lf 1990891)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 1080956280485314600) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 9298167911833444024360) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 1130537657895387172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16980484325)) (node (node (lf 95118293049483) (lf 16912449603) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 8264961099116549947444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783495310) (lf 17181925456) (lf 130856783495310) (lf 130856783495310)) (lf 7986913369)) (node (node (lf 30238650327059) (lf 6715371533333206204444) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 1130511267736879112) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 7969741115451901263886) (lf 761939) (lf 761939)) (lf 3359007)) (node (node (lf 10478164998020038606860) (lf 7084333437505344225310) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 1130531059751780372) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 15838576720) (lf 15906709733) (lf 15906709733)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 810743601377476654) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 9297978762848117375020) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1130538757541249062) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317913796782)) (node (node (lf 11745222795) (lf 7379454317788934766616) (lf 11745222795) (lf 11745222795)) (node (lf 532521) (lf 8855337975369133785142) (lf 532521) (lf 532521)) (node (lf 16443449541) (lf 140754334679156) (lf 16443449541) (lf 16443449541)) (lf 2072701)) (node (node (lf 118208171532423) (lf 7379481341585722294300) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 16845471756) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321431) (lf 7305658333195195957270) (lf 15101321431) (lf 15101321431)) (lf 3375413)) (node (node (lf 417827) (lf 105563719991326) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1130538756467507222) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719)) (lf 3375485))) (node (node (node (lf 13356032135) (lf 900827140072210486) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 123156845821996) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 138001863278660) (lf 57730333745161) (lf 57730333745161)) (lf 132507124990184)) (node (node (lf 1543675923) (lf 8855220865286147522584) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 8855446067257749012544) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 134149546344456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1157563658807279808)) (node (node (lf 31337759285257) (lf 8265006121918684200988) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 1130531059214909452) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101313240) (lf 118758396592166) (lf 15101313240) (lf 15101313240)) (lf 3178821)) (node (node (lf 125906229469349) (lf 8855211866882985787432) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1269840) (lf 12953575583) (lf 12953575583)) (lf 7584161833) (lf 963853888912908312)))) (node (node (node (node (lf 1597579) (lf 774708756708950046) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 100066832859176) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 1130494776941264932) (lf 1613893) (lf 1613893)) (lf 68727060930605)) (node (node (lf 900812294652502150) (lf 13423370312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877763625100) (lf 8855337970971087274030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1933508) (lf 1130538759688732742) (lf 1933508) (lf 1933508)) (lf 2023543)) (node (node (lf 99516071190661) (lf 9298239960631389061144) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 1130480481410842632) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 82472901722126) (lf 53332287234073) (lf 53332287234073)) (lf 3277077)) (node (node (lf 7969822186296669536392) (lf 7379454321087469649950) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548459) (lf 1130533258372415502) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 135253084520516) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 6715398563727063498796) (lf 2751766537) (lf 2751766537)) (node (lf 14430052551) (lf 882796796832153638) (lf 14430052551) (lf 14430052551)) (lf 9298240007368016167084)) (node (node (lf 10537246853) (lf 6420169582758764707864) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 105565196386356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 1130534362850115672) (lf 7584096337) (lf 7584096337)) (lf 7852597337)) (node (node (lf 87421443301523) (lf 8855193845887406506012) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 1130522262853320712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 9932767252) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 846763051944411276) (lf 95668115193886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 10403102742) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 2097232) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160357) (lf 8265006130714777223212) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 101165472284728) (lf 57730333745223) (lf 57730333745223)) (lf 7584211049)) (node (node (lf 11745353871) (lf 6420241640352802766872) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 134154915823812) (lf 81372987424776) (lf 134154915823812) (lf 134154915823812)) (lf 141304224719085)) (node (node (lf 7895918115861830975622) (lf 9297942725255005323292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1130494775330652172) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 91270471270436) (lf 14967038111) (lf 14967038111)) (lf 3359031)) (node (node (lf 1466531) (lf 117658348077086) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 16845684774) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 3506557))) (node (node (node (lf 2751668233) (lf 12214362166) (lf 2751668233) (lf 2751668233)) (node (lf 1417261) (lf 7896017207143898185774) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1130531062973005892) (lf 119310502125765) (lf 119310502125765)) (lf 16577896691)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 138551351017536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 1153040260990173192) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 10330428896601853558792) (lf 9298059818845317169180) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 1130538755796418572) (lf 101716973658265) (lf 101716973658265)) (node (lf 827459) (lf 107764488110136) (lf 827459) (lf 827459)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 7379481348182792060968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 14496522328) (lf 1581121) (lf 1581121)) (lf 132506789404873) (lf 10200834072))))) (node (node (node (node (node (lf 1106053) (lf 756694358065217564) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 95668786282536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 15838961772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1080992019110461640)) (node (node (lf 92919001325703) (lf 1008913531800387648) (lf 92919001325703) (lf 92919001325703)) (node (lf 95119232770189) (lf 7896026214343152943150) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 140750642700356) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056519836713138)) (node (node (lf 29139004465157) (lf 8855301930079440338968) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 138551887888456) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 101164465455116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 101715094462613) (lf 8855446047466539712540) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 1130493675953225742) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990885) (lf 129754720993336) (lf 1990885) (lf 1990885)) (lf 3408201))) (node (node (node (lf 872488965) (lf 1134993975838007326) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 7896107275837910876200) (lf 1384489) (lf 1384489)) (node (lf 1459221259480481796) (lf 1130512369127571492) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104127639725)) (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (node (lf 7449468943) (lf 8855446057362144362542) (lf 7449468943) (lf 7449468943)) (node (lf 14966907023) (lf 138004279394384) (lf 14966907023) (lf 14966907023)) (lf 135805928259798)) (node (node (lf 12147990677) (lf 7895918118056491204636) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855638) (lf 16845438984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 9530114062) (lf 14564384921) (lf 14564384921)) (lf 3490073)) (node (node (lf 1286299) (lf 6420241643651337650206) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 1130493676355878932) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 129755660517446) (lf 7047258149) (lf 7047258149)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 900814494413422636) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 8855220876281263800364) (lf 3825541129) (lf 3825541129)) (node (lf 14430036103) (lf 137999850012710) (lf 14430036103) (lf 14430036103)) (lf 16175194347)) (node (node (lf 2080497675) (lf 9297861658262689251352) (lf 2080497675) (lf 2080497675)) (node (lf 385065) (lf 123157382692916) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 1130537662458789992) (lf 14430134419) (lf 14430134419)) (lf 1693418338862694456)) (node (node (lf 118208171548823) (lf 6715389547731715719196) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 1130538755527983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 1153055654958497812) (lf 8389402717) (lf 8389402717)) (lf 3326245)) (node (node (lf 855771350710796430) (lf 8264961087021922041886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 1130512368188047382) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845)) (lf 3277175))) (node (node (node (lf 11208302727) (lf 1080962877555081268) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 9298059827641410191404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 1130534360702631992) (lf 44535120437257) (lf 44535120437257)) (lf 7584161873)) (node (node (lf 122889) (lf 9297933715856727310360) (lf 122889) (lf 122889)) (node (lf 12282388627) (lf 7896107289032050409536) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (lf 141304224686305)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 891797947766325260) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517712) (lf 127554355527716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 6420241649148895789096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 13154607172) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 9076770953051996094502) (lf 16040911047) (lf 16040911047)) (lf 774708756306296856)))) (node (node (node (node (lf 1597573) (lf 864780749122306076) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 8855247895680004816936) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 16375832692) (lf 565315) (lf 565315)) (lf 1080992018976014504)) (node (node (lf 110511187370117) (lf 1135014321366990912) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 100067235512366) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 972886381565771846) (lf 128107668906121) (lf 128107668906121)) (lf 139104664576181)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 101715094446217) (lf 131951865233436) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1130511268139532302) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 17181376568) (lf 1990887) (lf 1990887)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 13087522846) (lf 1409392645) (lf 1409392645)) (node (lf 3825541159) (lf 8855401018067335692328) (lf 3825541159) (lf 3825541159)) (node (lf 1876165) (lf 1130533259848810532) (lf 1876165) (lf 1876165)) (lf 16980517101)) (node (node (lf 3020136461) (lf 16107044931) (lf 3020136461) (lf 3020136461)) (node (lf 131404458746023) (lf 131953073193006) (lf 131404458746023) (lf 131404458746023)) (node (lf 14899789966) (lf 138005084799056) (lf 14899789966) (lf 14899789966)) (lf 135805122822326)) (node (node (lf 30238650343447) (lf 86871887822876) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 1130494775062216712) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 134149948997646) (lf 14564270233) (lf 14564270233)) (lf 3440925)) (node (node (lf 1286173) (lf 8855211861385427648542) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 1130512368053829652) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 17181491270) (lf 7852564549) (lf 7852564549)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 8855247897879028072492) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 1130533259983028262) (lf 44535120453701) (lf 44535120453701)) (lf 16175194287)) (node (node (lf 25840603750407) (lf 7379409281792660979736) (lf 25840603750407) (lf 25840603750407)) (node (lf 368681) (lf 8265006136212335362102) (lf 368681) (lf 368681)) (node (lf 14564352149) (lf 1130537662861443182) (lf 14564352149) (lf 14564352149)) (lf 2072827)) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 698139315498287116) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 118757322850326) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 303139) (lf 8265006123018195828766) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 1130533258909286422) (lf 12953559221) (lf 12953559221)) (node (lf 7047274567) (lf 135255768875116) (lf 7047274567) (lf 7047274567)) (lf 3539321))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 891820488761327684) (lf 57730333810761) (lf 57730333810761)) (lf 141303419363561)) (node (node (lf 5435924489) (lf 7084333434206809341976) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 8265105220901695832128) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 9127460872) (lf 65426780905495) (lf 65426780905495)) (lf 141304157569248)) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 972862741059141644) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401323098192) (lf 101166210285606) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506497)) (node (node (lf 95119098552453) (lf 7379472340983537303592) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 13288824902) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 140750776565830) (lf 15503777959) (lf 15503777959)) (lf 878307490654584856)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 8264961092519480180776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 2097307) (lf 1614019) (lf 1614019)) (lf 16040943787)) (node (node (lf 900803497552822404) (lf 1080973872671359048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 8855301942174068244526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 1130533262130511942) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16980549813)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 138553498501216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 17181016076) (lf 5973401673) (lf 5973401673)) (lf 3244301)) (node (node (lf 828746454143238280) (lf 6641584558137745408030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 1130522263255973902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925315) (lf 127556503011396) (lf 1925315) (lf 1925315)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1134999476013858856) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 123156577386536) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 1130538757407031332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104127590573)) (node (node (lf 10537246859) (lf 16913031292) (lf 10537246859) (lf 10537246859)) (node (lf 1071952929991475342) (lf 100067638165556) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 1044953871208480856) (lf 62128917192777) (lf 62128917192777)) (lf 7986815065)) (node (node (lf 47830836371475) (lf 7084306414808068325404) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 1130512367248523272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 90169885884436) (lf 1007709) (lf 1007709)) (lf 3408159)) (node (node (lf 86321998758028) (lf 7895990176750040891422) (lf 86321998758028) (lf 86321998758028)) (node (lf 9224227824150015983770) (lf 1130537656821645332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 15972810832) (lf 16443580645) (lf 16443580645)) (lf 3309933))) (node (node (node (lf 1543626759) (lf 864786796906020910) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852103) (lf 140754334040102) (lf 48933703852103) (lf 48933703852103)) (lf 1974385)) (node (node (lf 96217938911367) (lf 8264898033328603856920) (lf 96217938911367) (lf 96217938911367)) (node (lf 925737) (lf 9298059833138968330294) (lf 925737) (lf 925737)) (node (lf 14564237461) (lf 140754334695542) (lf 14564237461) (lf 14564237461)) (lf 14020088513050675216444)) (node (node (lf 118209782210711) (lf 7895990175650529263644) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 738675560435449868) (lf 3825655849) (lf 3825655849)) (node (lf 1843423) (lf 9076626829067826954262) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 1351843) (lf 7896107270340352737310) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 11007123492) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 17181884534) (lf 7986798663) (lf 7986798663)) (lf 3391869))) (node (node (node (lf 1122313) (lf 963870381587324982) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 9298239971626505338924) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 972885282054144068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140753663541484)) (node (node (lf 10134659219) (lf 9297942723055982067736) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 9298167925027583557696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 135249057988616) (lf 119311441748167) (lf 119311441748167)) (lf 141303352131776)) (node (node (lf 48929945329673) (lf 9298023790048298139676) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107875993) (lf 1130533258238197772) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589668568) (lf 127554489745446) (lf 140752589668568) (lf 140752589668568)) (lf 3195205)) (node (node (lf 99517413499013) (lf 94569274638376) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 2056272) (lf 12819292335) (lf 12819292335)) (lf 62129453998121) (lf 1080953530968047640)))) (node (node (node (node (lf 1335443) (lf 774706001822973982) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 7379562412976084877352) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1459221259681833026) (lf 1130504672546062372) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 13429734148749317144620)) (node (node (lf 900812294652502148) (lf 14362632278) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 1605772) (lf 140750777180230) (lf 1605772) (lf 1605772)) (lf 7986798679)) (node (node (lf 10268876933) (lf 131951596797976) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508519) (lf 698136016694919176) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288921) (lf 90169483231246) (lf 6510288921) (lf 6510288921)) (lf 3162391)) (node (node (lf 972878684850667656) (lf 8264898036627138740254) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548443) (lf 1130537656418992142) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 17181474884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 819749701120606252) (lf 11074084997) (lf 11074084997)) (node (lf 7046766629) (lf 7084333445201925619756) (lf 7046766629) (lf 7046766629)) (node (lf 15503794375) (lf 1130511269750145062) (lf 15503794375) (lf 15503794375)) (lf 1957999)) (node (node (lf 11610988677) (lf 6715317487938654404632) (lf 11610988677) (lf 11610988677)) (node (lf 3154485289) (lf 109963242962996) (lf 3154485289) (lf 3154485289)) (node (lf 1761491) (lf 1130537661385048152) (lf 1761491) (lf 1761491)) (lf 7852597305)) (node (node (lf 100615582834835) (lf 9297915703657241051164) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 1130531058946473992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 127553281785876) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 10551816850382935736334) (lf 8264952079822667284510) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 16845553686) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 127557845188696) (lf 15906676933) (lf 15906676933)) (lf 3342703))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 8855301941074556616748) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 138001057972280) (lf 48933166964745) (lf 48933166964745)) (lf 7584211025)) (node (node (lf 783713206178758790) (lf 7084324427007554584600) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 118761350267028) (lf 82472499068936) (lf 118761350267028) (lf 118761350267028)) (lf 9445872513900345131196)) (node (node (lf 7896026205551489900690) (lf 95667980976156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638497305) (lf 828747552983023628) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 101166076067876) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 1351717) (lf 123155906297886) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 12349300792) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 1153055656032239652) (lf 16577798375) (lf 16577798375)) (lf 3539325))) (node (node (node (lf 4899151881) (lf 13087719478) (lf 4899151881) (lf 4899151881)) (node (lf 3020201997) (lf 8264952088618760306734) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 1130533261996294212) (lf 128106595147973) (lf 128106595147973)) (lf 16443662547)) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8265105225299742343240) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 78074720927756) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 109961632350236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 1130485979371716622) (lf 106115288604825) (lf 106115288604825)) (node (lf 843843) (lf 108863999754296) (lf 843843) (lf 843843)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 7895990182247599030312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 16846094424) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789404841) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p27058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d2623f86069d0f0ccc1114187830e3a1a7a3c40f1e893b5e76b87769e8b00b42124f4383a2176c1054e958bc63a527a0c7151e7f1d9c3c28ee88baf10442eb84e908713cf6735877e8a17142c3a84f3b8f3a1d3a79cc5e51c8a16562ca86549e6f3afc3d64f35854a08222d7c40f0b5e1092285c7670f0a10da284c5090a76142a748c5271d213cce1918f229e63175c27784389e5f1ecc04287138f3a1c4a796c18b00ca026a1a2c5eb00d2112a1a1c34307460d12795c5b70c153a9e0e78ea69e4707447914f2982c2002c04b4f2789fa112a792c1d1046a082477080849e47174402e820a9e43074407a816b063a082c390c13b0e9a1ef43904f1f84c2123c04e431983e604a418ac31907360c5278ec55b087a140a78dc5550ae939a603a8e689e33046c27041638aae15e20afc1630026057a6b3cf191e36359c1208d849e3709141268d5e9e3333cc674824319c937566ea8d6d05ea351278bc1d7008a07ea78ac0f702553c4e29585749e23171c1004f0f8146030a786c67d0d353c2e33e85c30d353c2606980229e0f0fdc19e4f058b3a008a781c0f702b916162c185850ca93c0629e84ae8dfb1bf43d64eff824e0c4a77ec0a301bd3bee2ad85448d5f1b3c37946ab8d56163c3574ef9822637da112c1d90bda0892739c3f31ce507262af81c88ebf1f2c3af4ef78d42240a77ac4db1bed072e1fd81ca8377069c0dd4ef38ab215d2139c1db04e6008a778cdff06fe04aa777c31f04151df61f984048dfb1bf43be84369ddb13043434eeb802a167a774c5db086f104421b4ee78822018421c4ee585c20eda771c1d90bd2167a770c7490e1d3b7e24686069dbb155c2574edb84aa17a403382209db3018c053473f8e7e3b5e3e987108ea71f143a94ed58bf60824769c7490f593b4626585449d9f32bc766c6b319653b2e2398459166d3b2613882b29d8f31a41778bb69d8b018c2574eab8b3e1b443418544860719b436e830309aa3aaa761c5dd0c1107ae0e78e5f03d53b061df83fe8f931f6c36387078e0e1f22211c40f08453afe3e8877c9abb35746bb82291acd357611f82331ab9079e0e781e69d7b019404b44cd899a151275dc0631d6f01a42574eb18bba181a181ceb10cda16f436e863d0de21bbc2b88303035606b41d383b1093e02fc75d869b0a5a37fc75b4ebb8b1e166c2ce86550046036c1598075095d3ade2958eb69d7307642f4859f002e088a75bc09d1d6b2fd40798b2486071b7433686ef0ae21bc424f83d10b7a0a2c33f869b099a15141d48303080919fe368867e86070c0c6ff8e3d076e14ac04e8bf71d6703cc5934eb18cda1b747554eaf98262fec35b8c009d5b103c2d2846508453aae3778ea98aae15d233fc67f0a893a9e17785a7006a07a2053c271014e037a752cea501e2038c6934ea599fe03ac6864ea38d2e1b82707c3f91c1d3a86214849e9d3f06941f6812f03853a76349868d0b3d3a6e3d387a90edd3a660d481c89d2f13d4206c78f0e71102e0eb803f0b8a0c2412d81fe813f10341cc840a813b027c003809c8e4b1f2c3924e9583b20cc412b82229d27169c0f34e91897e141a747c4fb08953a3626885449d17178c111433b86761ab26f2c2e9076d37866f086b71bc9379e36186b91bcd3a26170833e9d0f03dc0b04e85882e075c02680229d0712fc2a2471b8fa61c6a3dcc7d10f711de63ce87789cc71f4c39f46ad8cfa1ab23a3c4fb0d591c163828746815306b405447359cc61cd2740c5e70bde0ad273fc1ef00451c3639d856b0e1a1eaa73bce770e6939f60ec82249cf7037415c4e7987ba06e273bc7e10f3d39d609281130045047e087811f004539ce13882b89ce339942b541cb8abe06a406e81ca9cdf07642f782248e2f1f1438b4e6d87aa1022730c1a71cc11c763de871c8f6b1f143da46e38d9e1b8a735c7d30eed39a62f782228f171f843c54e678e5a1e82732c7d70f41398e3f087d48f231ea43c8478f8e0e1e3a72bc1a71cad39861e981ba9cbf1de43ce87449cbb0f4471b4e5b8eb21f2c3974e598eee1f4c3d74e5787c206ea72ac68b078e1b5a729c6130c79394613882b49c9f177c3034e4d84e218e40f882948c1f183c35e86bf1b05183e6c286c11b7d183630685830c1d37066c58dc10d86371a725c1e11abd392638587dc9c8f02ac30d8e369c8b179435447c1825210c427247098e121f0270fc3c91c3d390e3eb8e329c830f442024e33878a38ca71fc37f080938f61bd8dfc857b0d1c1d582bc9c7702f40dd4e3983b607741db4e3784e20a6271ac6cf07be18ec3724e138d9a384a719c6cd0a961a2c36b4e319c2e0ffa717c76b0e5b1f643964e2d83da0f5c1494e2b8ed61d5e3ec87569c53106c2a24e27817e07dc14d4e2585fe386a711c0ff1c431a242704e1f8a96187436c4e1d85c2386e13883d7076d38660d1854b0365385e3eb876a9c2b0f6408c8df69c27152c36b4e1182420682707c1a9028a0722706c73d0e931f443a447718e1a1dc20cfc377010e05240cf4e0b81ee008a704c1a90395381e25f84e08faf1f643eb4e058ed2380e3f087349c0302ac14c4dff86f237f61e784049bf70f5c14a4731834e03041ee81ba8e171c2c3984df987c206e60d3811b037137de0d381b89beb068c2a483bf036537ce0d2855107d2070a2b7c093034115b62b785330ad9) (q (ReplayFast.packedGroup 6 0xfdc1a050118b0607f2807c3d71c6d40362dd84872017178430550098242381a803c14101f9401603281890135400e12f803f00ce3faa800c5bb03f93ffe73187af0bf53bee25f8efa9ffb00e42d9842305de3fee3bd870503d13fe601c85b31ee53fde03085db1e693fd67d7873c9fe73ec42fd4fef847e11a47f7428d851a07ea7f8c4c301f937662ee8dd88e871d0c38e81089fdf16cc7f6c1e71cbf397c2114feb8bc616ec7f4cf51044207fc15581fc9fcf171c0ff4fe587a210141d282989fc7171c0fe4fe19ee61dfa7efc069090e02627eec55f1d313f6e020848d013128561a48343063a28527ecc0390b4e3e3e7c785fa9faf00e42114fb38ba23eca7eac5d1047208227e9c5610ded3f462ed8061054a379a210c03708413f3e31986749f9b0ac42f48e7c9bc30ac46f04f939f263eb27bbc05f1eed0cee2f6833a85170dd420240a5851618540524fcb87e2101a7e4c5690ec61e827e3c2e1061d3f162f682209f8709e42cf4fc185720eac13b802301fa14ec2594fbf81fa008a7dec53f095d3cf679e8f528c2f185c052c0a504f53eee1fa84089227147c28989129f7317742da866b0c113ede3968df486570cac0b04fb58aae3c4a7d9c5a50cce17ec3d687491ec93e0621b865b1f013ec63d68faf9d7e3ba208ac11501f93eb60198eac9f57082c79d84389f530a8c1044fa78bbe182a7d2c3d31bed3e8e1fa81c69f4300dc2d74f9f87f2071a7cec31d1e7d3e6e17180fc9f33193c3064dd98cde181a68fcdd91a3d377612c80670131376e2ef8f689bb303ac6b24d639bb637741198dd89ac3358c2278d609f2f3cf421c4f9580d21f82612cc25184e151215ec3f705791c06380874e9f2739647ab4f919eae169401b8f8f8f5e3dce73584229edb155c298490d8a26147c4864f6580b20a8c2e882089eaf16942fd4f318bce112a794c55709653c9679d8f429d27016c7494de79bce3ba276ac18b012d3a8e29d84ae9d273ba42ed82a31bcd3956376809e9c3f15647044de78f0a1d441044ddb849208bc6ed4de18bd20882002c71d000937062f7844a8fc3178422547d982da3d5a3e8c06b1e511f2e0298f248f8f174476a47c38b423dca390c0610e410c0e30983028f7b379c6f0460f8c1e37023d4c6591ed91e9e0308f308f3b01847b241cf839e3a4a3cdc6cf1d4506ce0d181b2837f06940df41c5834a071236dc6cd0db507960e781e483c7073c0f141e9839e07a20dac1a3036906c60d181b0883f103c20f4421881e1082213c40f084d070e0d281c2838306940e0420d83a20832102c1d1040910e6208843884130744104420783a2081a3ccc6cd1c3d1dce3668e548daf1b3436b443b882210ea36cc6cd0db11cee3b9873a8e671dcc39947298ee61ca23b2c7a90ec91d9e3d487a68e4f1ea439347038ece1c0a38ac7670e291c063ce87008f071e743c147898f861e223acc7cb0eb11d8e3ec87628dff1f6437f47958fc21e523aec7e10eb91e5e3de87c68df71f4437d45398f3614e23cac7950a711d963cc85388ec71e5c29c43978eca0e5a37fc763072d001637f80048df71bec00247018e020012381c70300093d4e02d8f529e37148c78d4f1f832a3c7a7a1c0611e850d1620c83449e23075c7884eed8da23bb2774c0611dd13a9e1218ea69c830fcc72040fd835603f2343c6d10d0d09ee0ed827a8443076411041b7834e06da0dec1a7037908060eb820083ff075c0ff41fd83ae07f210fc1d9043d186636986188dc31b3c37046df8d9e1b7a225c41908950bae0ee82ea83f7075c0fd41cd835207320e3c1a9038d1b9636786e49c270f347094f218bd63c8274ac0711d2939be03a8e6e9f1b0eac1d2833e9f17008c2c882209cd304f4011429d84aa39a214bc297073a0a727c4c64f0ce93b6e095801901853b561198ed49c3b121420c84fb06890abe020849085570fdc70e422384aa019c0ec8edb0bd20aac15782229f0f019c12a8e868ea31d9c3a84f7384923dca111c22306530ca41db4ed583a20a9432e8ed49da73b4c2fd4f858082122c796450b8b9e142a7c1c5cf0df93e0679b85fa9eff157c2564e8783b23a1a7bbc4111eed3d1620785a51e89082e0e8820a9efb173c21b4e6983b239a27bdc02902ee02127bcc0d500453dde27584389e6b074479a4425881e16942124e69866239a27bac5a50b9619742fd4e878bda3a1a7b9c6630bf51efe0c787be9e4f01cc7934f71899e15127b7c4a70a893c8620c80730a02112a3e2c05d1e411eee3e287ba9edb0a0c2d5861e8e430c8c27787211e853dae0c887bf807a026a322c6450ea21d9c3df47618fc21d841cb4f498bc23d222b9c5570ae53da633e86a69ecf1c543b38785086b104421a4f65863a3d0a7b1c1911ec300f404b4f3f80c23cfc7a14f5f83b239a27a5c18501353a2e0ec8e8a8baf01842eb4f3f9e7e1d423e9c5df0c111dde3bb87d300c23d2a7aec5db00c2142a7adc3f1067a0e6c2024f598bc609647a6c48d1e993d5e01b80f5084a04ec3ba871f8fa21c7a2ebc5d71e763bba7a0cf4101093bbe0e88eee8c3f184430f41c983923bf2793c5e10832120c7934f558b22164c0114f3188220c8c7988f431e773cec3c14f498b723d22747c4190bbe120c7474f538ba610da7a8c1d904453d3e2f0847f1e9b16e43054f4b8efe3ba2777c5d91ddd) (ReplayFast.packedGroup 6 0x89c031806700d2397c29f913c96e70a445b9513d9f7212d288fd11f2277001c01d8b56a1fb06ac0d690fca23f443488f4fbd80c63ef288fc2270129443629f8eba9daf3b5c7bd47438b620bd43a1502b84ba409a3bbc7772055441e01d8098a04306ac0d681d900ea008a65bc1a7035a030c023849c992706ac0d6913a96d7168411c85fa963f324c65b8b1e969b152c1e686d8967338141ff4b1f96ae01bc88d4b1b80ea4082077c0ef163603840728b3896372c6c0748b6a81df2c7c5a680ef1725324e65b8c929cbf30041198bda989708c41258c4a996f19b460b4c938a7e12ca002c00502112d4e5ab8b5301c603b45c080631649323e01c85b31cbe407263bcc771926114c2348c8e98ef31bc63d845d18ed324e65b8c92a1fb16242c58022996f114465b4fad88b211946374b57a20e2d5c0ec910c993f10642564b73807e43f25b3c6710c112d6e5eb823b17bd2d5e1d883a7035a06a45b98b57056a037a5abcb730942441c5fa911f073e0ec41498b5716b62d9a605cbdb054a302a5b3c53f0a8612a45b38c25192609fc81c86670e8a1de47d68c6f193e3b7c336884896e72fd40788b72a21b127c76fc1ab035a105c020802296e72fd40758b4c96af447c5fa9107094203c45ab4b5b8942441c2da910d0cd63b7c24f4b57886614fc5ad8b57093e44f45b9848d1d6212b289ec22908b2412e7d8904aa277075c01f8022a2730ec41d381ad0352037c25482b4a26f10cc88d513585e227a2758c5b50cd63ac2899c2270a7e44c67dc84aca25f44bc63b8467194544be235847118e544b67d38506a2570e9c1d68e8f1e4e0d025b1c027005a2d8a894c5e10c0d449e29f84b49c1b383479a51258056009c5ab510385661952599cb3308da440a599cb3908ca2cca883d1071649448e1588c1aa2430cc4136511f835606b4742849ea23b16947c7511b8a7e12b288cc0610f8d40e611f9038a22f015421c51158c263b8a889c1f705253c160d581ad0b363c12887c0550482443a888c235221f05ec0424f55835606b47aa510d8a7e442e2ee85e1095944262da866b0c0d1ede3db8779084543fe87f8744a20f03cc0768b6aa20b154486842218bc60882881c47318e5440627d8340a1ff1de421350fd835606b40fe81d70b12008a596c3e907fd2ca65948229047a2cb2594cc1b04622ca287dc13103811e6e1ed879aa07b17bc03a903ca1f3083c1bb826aa1ef1884315859ea1eb076c0ec82b2a1e7028c2a283a1037543c62a4905ea1df395c02190b282ab05440aa8022a1db18bc875c429093943a625f852509bd439e13b82b88d2b105c24e468f8d1e1a542cf50e587f215740ab8e98828f15740a38e98a1c718bc25150e1841e3c1c13583ab0cde0ad286fc549219543761f086cf0c5e1b9486dce8d093943662a490cb1cce15a286bc5492196399c2b550d58bfa110424850d3817a06f2868c1c51cef39dc2b450cf8a4e42e2866c55b0969432e1e480af036943262a889d4a18f083c15b50c587c21b82861c06f0a190aee2e28200856f0aec1d282b6a183046c0db50a387b2428a85fc62f093942f61078342a1770d741a98ab2a173046c26f50b7841e3e3415a50b5823242ce1f08df6a1630fcc15a50af8a8e1dca856c4c701f942ae1f98e3ea1530f5437150a787a606e2852cf211b820cfa851c119037942862e081fca0e303fc838509f87e638f284ec6eb0dc516562c78594a137084410c8382a13313642b942fd8d160bf284bc20f05694256374809ea12717142e086e4a1230f84371508f889212c2846c6e702c5422e10c8f06a11318b4311859e85170fc4145508786e610121e3c2df06a20f1a842c1ed061d41fe1708312878f0f1c83f475f8ebe1ce2841c64f056942062e081fea0ff0bec3ac87db0dad41f61e6854b0c361b6283dc119062541e60f690770dba0a5283bc1ed062141d61e89058a0e712fc28250718d120c4a837c121062541b62968ea8a0d701b401150698fba1d9c2b250678dda058a832c5591c1d418e1ea9058a0c3144c2b6505f820a06ca82ec3ab0529416e0938df6a0b30fcc204505787e60ae282ac139064d15de09983268aab15542bb505386fe027a2bbc5230aed35563ed87070d9533ee1f8836d1bf907ee02481fa99c7083c1594ce19aaa338c030805f19c1338e6aa8cfb00ba338a6aac05100a601546aa501d8b664072828c03f03f9413e7ca8487029a026a7cac4871f29382e0358e0aa09b176c1044fcd80da3f32825c5d10b4e412633385fa9f57139c18d8faa9bc301b46f0504180524102823c04503f91cfe226842283d31cfc0f45031809240c27ebc5b31fad41162ae8e08a087094c0ff504188d6108a81fc68105d540f62e3804d1fd140ee02485c5061a07fa81cc5a7203940de01680849fff169c2e5865d1ffe407281ac4f909ee15123a1c74303d13e062e58f809fd701347f550338b6240727f5c2531fd53cd62ea8f34a06309742dd8307860e07fa817c5b70c0d40b61778a0aa05716cc211474d85c20d0238ec1090e3a1d32814c5b90912182a812d0250109409e2f084830c1540967b98710a04701c47f550218bde0882146c3050519407e33384590bf53af60c58ebc9dab018c76a501d806209fc0f3501b806e0bbc0f45019891e00fc12f8f2ca02f017418e820aa02b17140ff501385c2))) (q (q (ReplayFast.packedGroup 6 0x152c39687d7036641c47094c3187b6048434b83129857083c78341cd87f603740e64c219836167c36882e51c35306e109864d1ca12dc62a785490ad12dbe5b88b6f0a89303e74b81c281430e6414a4005814200bc0024c0b8aa604c40e14c078dd239b25fdc5590dda15e25e4c3f719c52ef60a283f906792ec61d5839b03da0a525ccc2b50572028c8354b9387ae41741884b918a9606d25b1cb6309652e3631d86e296f31c340e24b639dfa01bc2564b5f808a0a441004b538b7a4452211c02d0b4a40942e7802d0b4a14647cb84228c8718443214b4f80a63f52147c5c1051e07f2599cefb1f292bfe23f807515673bec3f0477b80ca03dc0c281608eef148428f851915fd1c7e0d581ad0ef51c1627d86aa884b00e47b9404f9da60822013c027009e2c921d6c37f04c50bbe5f38bfb08a22fba027d13b048a301c0d581a7035a013c22682ef16ae030c5b1849b04fa10940ec802308321c7c1d64425a27606b40d382ef16ae030c13e8c0709362d8c027844d048a06a42128efd22720a7c559870f166510961778b572276301c5b1804f089a126c0d681a7018609f412283ad884a1c3c1d642ef809e113489d8c0700d2019c0318b5316c6126c3828d1e809f2d4c89d804f180e2d8c24d82ef1eaa01a403380631a3e1c1463b85dd224d1c160d681a7018609f4122870f16bd0bbe603913b035a069c061863909362d8c177804f0e0a44347828099012e1ddc20c902104ca0df434d8c0f18021af45fd4777980e06b40d380c304fa2d8c027824518ee2d3c6158c7b0e1f16cc3bb4705a276301c0d681a7018618e45bc40798b6600e4387404f980e1c1420c8079227601a4242902121fa3d545ab8c93009e181c5c24b89825e2ef25c2c097013206541324b79809e181a382c027164a1c14603913b1f7a2d5c24d8b7916ae09146038b63169d2de67d68c8b08a631ca382c70518011c7e29f871f09592d8e0d381ad0522030a5afcc6f187a3a4c5c64b4f834e06b4061827d0a7e150c0d48b4f0b4a1ddc6128d650b9e407c3d683ad1dfa3ebc89184ac969f14fc0d48c6f18e630842e786670b4e17ec3d684251f5e3bf461e82b109592cce637857b18792ace29f8543184a306c2bdc0610af51dde01c8fec8e1f16bc17a8ffa8e0b009c382848f16491c166038eb12235109663980eb17190eb66b280eb170901e60138b24809f069c0d686330185009e603804f004e113475880792235009e03c802717dd01e603c841920420eb489c8704875b01bc3824027809e10941d6802700522d3c5b184d716de44948188b5f09b61b045bc4425980e10941d6d13716a610cc603804f0b6a14fc309866b075a18f4148870f095e1c7c0798c450eee2e6238fc1ad03520ac403680de8e0b03cc382470f81e635921d6c07916a6301c177c1a7035a18ec061413b802e3baa03cc0792236013c09d85e300f2301c29f82ef056212ba09dc13b00a601e4603804f048a0eb488d85dd05de0a7c2bd80f3191515ee2ed8de6875b001c5ab8047075a11542338c8a875b31bc22d8c7280f3001c5ab8047009e301c1d883a70bc201e4101857b1d1e3c9c2419109056a0eb45fa846717cd0eb61d683a704060d1c6058c13177a0c8c542457b8bc2010c0238b330af603cc5d8457b808e44bc0298025048a1c7c388870f1cd61d2479a8423008a0914603857b0b660824618829f05dd1c7e7bd80f319450bbe309866b0ca901e6603804f000e2d5c021804500f204ec1778543000e2d5c023804309bd0bbe00385b5073e0eb47478f2709062e44187912b01e62ec46b28cb1179231741778321156504ee0798c4480f3013c0038b57008a010c0238b8908ce301c2da8245188a2ec403c807f08ce11343f084e7225e35947478f270b6632c45e480f51722317480d83210e7a1c7c09d4b9184ae409a5c4c00716ae011c599c0f318e5013e03b8c0716a6013c24d8b3318011dee0eb80450045013e60080f3009e1dec5a9804f01e62e2420c8b912042011c6394b91809e03cc5c48b91035606b46208e851aca32ac62285a71725310689c80e717192e26079804f17122e460378704971303cc027877b17221694079804f2272039c5c48cab1727014c3e34b9181e6013c20c8b532042010c5d8877b048a32ac2e5865d1f211dee254870581ce2e4a027cb53180e446c0278425805a126c5f3404f848a301c0d381ad009e03cc061842504fa0a443bd87051ac910962128b98809f301c003804f1cd610940798b98809f013c3bf8f7d17dd013e0d681a900aa014c0278c4117220ac406f4c399cd61092382c705039d2e6624d8c7296e7184c3368654969339c436c4b1f9cca1b62122cc07044e2c7c743824516b62d5c625806d1d0e2c7c12580e717312c7e5b982270b6a2d245ad8b1f0fa52dce29f910b075a150c5a4822716b62d5c00390010b6a07fc00b81d70c12188c2cf86910d0d2d6e0228b7296932d6c1138b290bc630e45b38b4898732d6c5948227047a178c61c8b678b6a2d9a743cb5b164909165eb824518012f7e0a6819a97b7061404a4b738b820a440fe4b5b97be2f6c0338e87044e2d5c5b98b5a97bf3a1c1178bde9d0f089c88f8195227a44b47438eaf032a14fc0c485431d0e141c7ca9130a25b447c0c48195044e14fc2a191331cbe16d4243912d1f2944ce8998e5ea27b) (ReplayFast.packedGroup 6 0x167a482c0a71dfa0a62443c2c7146d221621e9190844b261c1eb8405110e221454a8af51d4607b411282e1042a085c6e0830f184209b42db8905139e42740658cdb17022e0c0768e69076e33fc2cf80430cfa09cc07b8340920b0b846e081ed07ae0c3c4c38405110e0bb48728d1d15de1364482851919e201fc8c24c21930e3a8c0f683d7044a0b841878af5042a101454a888705da349469389cf213a032c5c08b83076e09cc0868c21012d349e0f683d705c20c3c6e08987080a221c8728aef1a3a241426c85190de6371268ec1a905c20434707853d2279089675181ed15ea0f5c2028a95044a09b42f18e7d00da01c40e389cf01962ba666d80f31a4d08961eb8405159e3a8c0f68af5152a22144438067044a241457489cf213a032c0978d1d22ee056a574cfdd1a4a07b41eb9177230615745748e089a4b07b41eb803d007638b2574c15504e641ea112caf500ce089475182591cde0f5c2028acf152a02340498ae9232e273c84e80cb1a4a34c46958d230642117468e818b1a513a8e1eb84051b13464c54a4af587ae101454a8885110e46540f6826304ca2bd456782e1067e0cf46e0830f0bbe45dc032867d0b6e00f4011859f035a39a257ac3d7080a2a548ca81ed04ca098c751890506b235bc16682a3054a2bd46918d890cd618140319161233300ec04b4ea387ae101454a919503da09941318887011a021c8cb89cf213a032c6908d23059a0a9418e8af51a5a347433591771d45465e442888722bd46561eb840523270b1c51051918ab612b28c7c063231202528c6c5df0d51462e03180992313002406f5187a30e08dc11a8cf2a30f35dc1268ce6a30b3084574515f8abe3a648af8e08a30701940b0513f879a44fa8c0c98715f145fe01d8292a27b0f5c1db913d023a09ca8bec21b056945ee0338fc4a2f30ae415985e9228f019c7a8422580ce089273dc2711cf53e063168f809cf70fec73d505b825e0c9a7f6c12d1d313a8e13982949c5b38b41d5830e962703042504a339d4614124c3d02105b23fb48878a3320b62c4c4c382711c5a186c1e09146a1fb386470980ff21f945de17180f7061d45d61e086d6a2e71abc60c517184e20f6c318916f8dca45b618482949cf7193c73d516b87460b8c8b4cf091c11459e26d849ca2cb156c639516384260ad28b0c1ed052d2f7e1b88bdea2bf04f4784508f8ca6008c7bc908e84f309e430c4493887a124a8aec37105c230c28adc6f70f3545660f9830ea2af0f6c8a651558d2e38d28a9cf4f0949454631786e2a29f0f6c317914d8d2e1b9289dc6332275452e2af864f01ba12ca885c1dd2215452616c8b14a28f152c05586d9228b39245c84fed8c663fb289fc7d70e5a0f5c2a58c3d17221b641d580ab227d450e1648aaa9cd31b4c13a83b68287050c734514180c6026289fc61b053144f61eb83b7061e07dc1394f0981b23c2278cc527097e3c6289dc0ab094144e62a586d8a26f0fbc0e24f7981b63de2899c1ab05c6386a898c54b079a44bc0d940d181ae0342869c12321a544be7248e12a25b0484187512b885243a2893c1110246008a892c6890d8d448e1f483691672302a88fc6891dff0f6477f511b82420c52888c1551d31443e16482d9154d44360558b909f870eac1ce83b11f852346488813911a10346068802291ff23fc56d8131138d442e1718022a2130f2c2a58fef1c921b6287ec689062d43ee16a82d113e543ce15a90b9057132de65b84a09f8738e47e183b6a1bb0fa41f289c6a19f0b241688a44a17301b47a84187830e0c5a84ec0a71dfa38b283dc0a31c5941de17283b6a0e3105c20c84909f673ecc18b47b58f6a1d02500c2d505922802835c067043d389613883d7004e3894149505f885214bc272505d85fe0eda82dc3d705920b645198aa703da3dca826c127037928ce16a82d91465410e1f28e30a04f1dc41ff50258a5e42e2811c5530389407e1ee80c1053130866108ac69f5309d430c4c21962e2be41e088a9114a43ac30d9025162a408c3b5901f05aa0b241688027146e2aac53a86050c4618b47d48c2112360f8c1b483fea047186c57c83c12045407e1a483ff05aa0f9480f8a36a04b0b6457c50238fae1b642a5898b20430f6482d501f86de2b7a80dc1390aa6070a5d8c3d703da2ec418b4fe38a5e04847f1500187ae049c7ffc0c103793fbe2a590ca9fdb0b5416482d1146e2aac53a81ed04e237ea7f1c42909c93f563cc854b1c92432a7dec1f50b3d3ece1d5829a9f5b191c325859e9f53024c7cbc1ed04d93e4e2ad84b29f030f5c0fc8f7384e20a527b2c6490c9a167a211c45308452dae2e88b6a9eab069c8794f11834e4372783c05322213c1622f910e9dd700e47f74ed388b23e02758c5cf203d3abe12990229d2f11947c94e8f88ca3eca57fcc8b15fd3a1e25f90ce9cdb154c87d4e3b87b241ea6f3c3c520bd37061eb90769a3f08fc7ff432b81f60caa486c51b1219338e02c8fa897230f345c84b738bca2dca658c06120990cee27f833a995716ec821428d808a0a32651c2331ec9190e1fa8e1e854f19642e982a70c85324e0d38e3a839b157c0e64b5f8b822d7a645c419204131ee0268fe298ef0f5484e4c7380ea3702637c04d1e2131761fa8146989715241e2851f0ad2399c8784c459bee06ec0518e74988304940de4c3d879a)) (q (ReplayFast.packedGroup 6 0x4141e2863b1c6a0a6434480ab23c138661128ac707a2262c855891b20c62b7c1a78e18a46f0d2c8f8523587be18ec8ee8e349c9b036c726523385be0be2918c20f07ee3942341c6ab0d061412264c4c90d0d48a667c80f31b79489e0e58b8c9c9b393431d8e35235638dc7b9871f0cfd418e1e89062a2770d3c17b4b8da44e2a9c89d8aab07be2e343749228a0ab277c586922d15be486416f91d120a948be31886e9215148b61f89086a2772a9c4c58b170a960894563922b23f244ec5c8522b955648a61668b14a44f2aac1648af8a44b0f7c5c652238a4e1382910c35b1842379a90fc1d703b2099290ec1ef017e0a5a67fc1a90d9e157c2a28e291c6a18ec26184d1094602fc05c815319fd480e2c186549c7f0fd471f51c987ea458e1e884089c33246c0828e189cb7152c8ef4e19878a2c5c9018e5b1c312a9e5538a748e0310443804aa7954e472233ec67d0d5239148b142bb84ca0aec135521b86ba2be28f7c55316192a9e8f78aa70dd20b4c58a521986a22b7a831c3f3210d2a9e553906323dd485e72d81b0a3c347840d84aa7954e29d290ac3d50dc12a9e86791ef07aa2a9c909c6e922a138be1f88373080d2a9e1698e2f154d48462f0859ea41f18bc8b743978eb20e5a380c0610e0232c2906cc192417305c77d5209a4122f22192c3ed0eba380c19281bf040603141595209875630aa863c64f218d46768ce872ea3df2c5c4c5822523de2b1a721ce430ed6481e1ae83fe9db7010c76d520585ce30aa3adc0c517910aee01f82ba8e4f1c9c3ad520395be246c16f868b020a0bea8fec5c123f9480610c82b2a3ff16ec0ff51fd807e07fa8fdce33158d47e639987df0ee547de30d84a48e6b1cd43b951f5829a3a462ad8e90a3bf477c71951f38ed647c61f283fe9c8f0f342a5872d0fae391a80dc3ed203547be53a91ed8d1638928f5c5830d35391e5c88e470db109be1378298a3d31cb40d94fe7809a3f9a8f3c72f0eb20bda3afc1390aa60c9c3af81c2a3cb16dc34d51e387e6101a8f0ce5b05f5477e3ee870b1bcd1b6e2a583cd0db62e428eec299052a476e0229014a3b3465437b51d78836105c26e51d5808a010c18751d395be47463508b0ca39f0fcc60351cd8abe38a26f5c6ab1bd546de00e800f0185428e2fe843f0929411e1ec904683fb07f401f830ea08f046482390a29c3701fc6784225a39a386c1bc8225236d386e70d91cd844a472e53a91c985a22be28e3c6f31b1d386e70d877d879e1df28e2c64f0965470e29a84f4a38309dc05b80a8a37f16ec2db8314800b0f3470c8005172146f663d84a49467156c51951bb826604bc4ed51b98e4a1ce28dbca37059e29d28dac42909bd46ce2de863ca3630b3c51051af84ee02a28b5c1db03b20ad2873cf7921cd07f6187916b03f946b62e0863c8427084c15b51ab8ca2194c2cf51a9897e149421484dc82a7054c0a78022a1cf0adc8738219004541de3689076a34f18bc25051a59a3a00ec00880c2a1a70f6486951a38e5a432a2bbc6a10aed468625f849b09c54566263854482470f640919158a2d3157c7149168a33f1ce48cec72502fd411e8b59047061d45ae18785c5062545362af916a964f12cc3238b26a19f433c8a6519b81fe42ca7dec1271dfe0c541728fbca32f1ce4392817ca32b18bc37251939c5e2aaa8c3c6cf1df5461636c91838156186c250518180d6056a8bbc26304da178c73e516f894212748b6c0471e1d453654a82c314b9386e55582c31c3544f677e80071e1d44be70b8e12a1170dac0c050798abe12ca6fec3f51bf93ae62f586a89c1f157c7074e2f859a0b0c5384e25a25e3fba70dc22514e936261fa8e3c8db71ccc36d4d6f87de277a593c4b30c96167c87b85c3093909162a084de8473461c6748d6f04723612112c245044a2c9c318915a984338bc1ff4c0f8aa6303a593c22507ae4532500c06300ce0aca36fc1492115189e5008d88848b0f5c112824506f210141bc83d707460e9483c809e848b28dc1128c210dbe0fcc13889870c4e18dc30d90750dd20db436782451c3634941728b271d863ae46ae4b27844a308436f83f304e2261c30d82450d9e389483a86e906da0dec15a8e7322ee01b468e913d164d261e1eb916e8dbf28dc36f89869a4b0f5c17f8d248dbf1b7c60382248dbf308411283a508021b7c31889868dbf0f5c8b686de98433904610517784e2178c87983d71d863ee40fc8294a27b01f448d51138bd21952751c6e90f35261e16382d7154d08964c382251d460fcc57c4ea3930e3a8c57c50fd879a386283dc43f09613a8e751837918413a8e751822507e243f473783f5074a0f5c61081ed052a027c338866d04da41ec25850fd844a0e941eb8ea3184207b414a82650ce2027a84ec6330ced186684486190b3d41ee031909c9d471bbc04f4225a3023a8c1bc837b2226089413890fd043a178c83d8a37123601f45928b26a1fb0f5c1128ea308120db41bc827121fa43ca593cb2719e6386c11f82ff19c941ee1eb8d1d20f5444e1eb8409044a394487ec64f0ddd41ee88980949d4739041124e2d85c20cf2695c07f0a420602112c2252301349e1e690fc8db71f7c36d4d2585120eda443ce9900d63822112caab044a0de44434d1d8076025267fcf09038d336e5988249167d30864438aaa970301940ad4af58bfe) (ReplayFast.packedGroup 6 0x26428a9c5510a9e277289bc4d70939442e26a8312a147032c4e24c0b87d2302a82dc0711e053e5e3968b9101560f5c14c83ab1879380661e8b9107563802760c3e91d813bb6065913688fb11f42984e69a4a6182a72fc53d096537f63d0856a9727156c2824ae980e6112a008c011000e030a34ac5ef0b3d1a0e2a8872b0e5a380c3d08619838a03ac2b544c98a3e146c487416182c212ae92f8ae8848b167c13a861883f30b0c531418793da436449b4161818a0584336866f0c9e12a43258647095637f41eb9157030e2414734806b00da09147cb8b93047207e409d82e51dda3bfc93085610de633ec341850f24c90916337866d20420f5c482806d00d639a48ab80c50ac21bcc1b68379093a10bc09d86d105ca130477685450d06397c287926124c9061e6fe83d7048a0fd4202824507ea036406981a902c219b46fe83d71f9e12ac325836d1d321274217869520b610c47d6910b0992061c7764fcf83ae4902734c6990d2204ea6fec1610cda40848b7424582c219b42b0824482c305842b08fcf24de1bcc7208fcf0c663f3c2b083d71bfa0584482806b093a12845b184290ab639a429884d7032d39a67088e68a09b14f42564fcf82c215848108fcf0efa49c27e7d0211bfa44f466c497d8a8e15244be4dfd82c215846fe926f0c661bcc24e842922a537f6810920f1bfa1bca310c3d9209909168ab86f282c349cc7e781610ac2499c1bd840106da0de493982450cea186c01390210c56188485185310ab63bec64f84ad0da2111492250a39d4210a4292913d236e428c35590f3248a0eac92d42459f9e19d430d80272042496466c8f0f0086126c1228efb1cd149d62398d1ea4e7499c1bc837b0ac219c4939849d24c612242ad8530a4e7127493184290ab639a208ac4c30229499e2b0926682c315840b0837b24cf453c37944c983f21322915c2e524b505862b0816124de1bcc1bc863324e939a6486926689930f5c06981a903ae07dc17f830902aa3c2473486ab099105862af856124e610041b68e992456058429884fd095905862af8e9920420364292816100163c3c750522ba4e603741bc92770ce24964933922b1a1949de939837924eb157c9318674a4e740842b09271a41e1bca937c63122ad336e66d82470496318a8a9cfcf0c66157c06980d907ea3a6464f84ad1bfe49bc05f9152a24f449c6fb526f8fc217840aa858b0c1549060ed8294a47348e416a9240a4db186c01349558a362552935c5ef21ed38b60a68e2ca4d316dc2dd8310a4570b1c167922aa4cf36c40798cf0a4cb281c4e289a48d1f0f6c34786e4899313242cf5251a4a22cb22b7c37d024215ba803c4c3200d494e0eb925295cf146c5735263893a3d3c256411585c60452930c5470a9224fa828c5c120a1401e17190069cef154473b81c0a4bf039c0758ceea4bb1a64188525b8d223bb292cc4290931495e2dc84dca4ab002400380dea2a7454c33a525383b2098a4ccc34907fd0d5e1ab836706a62662738c5511ce149461df83bd078225327dfc18f03123efa927c069249b00fc04c505d8aa239dc0e14305860a4172925ca5321b225a2924c11d021a3c22686c51f0a36235266cccd91a1a03b46774cd981e203cc66c524787560e7418b52458b3e45ac09d524380d601b4716524185a2264a91fc54722e948f61618a92962715443ca49b58c662c4a4cac9b505920b544ca49b5936a0b1c4cd523b8aa20fa45bc523993360b3c4d4522b9482147446e49c587de44121abc99b06ae2712868c55107d24342913c7670ad913c62a784f0a4473a743705139879a1cb43eb8b91227202ac29b521b8a3204c48cf8c0a91ff03fc6fb48d191a223fa8ddc359030146262e2869a85d70dcc1bc82ea82771d5409d859ea303018c8c48096a29b480c8c048d1a3762342356c3811b1d061e19a8155229a1ab40c3521983123a62902c03f0129480e00c801301bd04ee09d801d01bd47ee2548490a3cf099413180930c0d464e1be81f3011a098a3afc3ed0ebd0aee6ed82ba822f045c8c95197827e4812888c55f1fd93ffe2ae9110837f0f747ff417d82fa46e40df42f9962a0be416b8a3698830f7405d8c40a293465c0e142f9844e452417c51e187760bea8c9c0bd036d055e0ab81cca12b0f0436c4eab8bd63aaa831c3a91df5416e2af867f1f5941561bf90949d230f4c7dd4e4d8c66407a721c2df069e416a393c72705f50be657c82f920ea48aa17cc2f907a641648c94e199ca6184c9014bbd897e488a192c1ef064915be297856e971b0f7c1db4af5841e0ddc5de4aa7878a390a137c0ab04dd22963018af48eab006c00a80de864f0d3c19345378c360a5a1cbc105078a068c3aa82f70a6e0e5a3aac3c5020a479c6f34325817e0a4a17ccaa7044a2e344c58ac7078a0c9457c875507be486c4528adf05be18ec17c8e2b23e122961928225158e2a9c5c68a3724361d541ef8af913160f1445288a904e22f2491880c50396277c1f483ff0ed2380c0e2854d1c991d5657c8225158e262c1e28b170396277c1f4921b1c6247ea33ece470ed50c965c68aa7146e489c19242f9878a3dcc0ef82f90d121b92192c98b07e60f4470c89df20c62b7c1128ac72432478448d83ed05be0f14138863b1c6a3dcc344867d03be0be43aa875d064a41540968e90a3c3089456382df04e2)))) (q (q (q (ReplayFast.packedGroup 6 0x96c5f186b91829081602c844d04b609441d483af00ca0814790833f0b5e13f43e88f311cbd16be12d8059089a081479080930872081402c844d04b63c8494d8092840b096c02c8205012516a62d4845908ca31c22d4cc8d08a631d2220c6b918bd10e694a8c60840b081421c845d17fd10e66608c5a840b113401f8ebc8127097c602405984b6094412f822707520ebc95287490872318c6268441179a081464a80591c3a1214664833f01262ba2102c43904be4a941288faf1899016621c825f044e4a943a4825b18c609446268441179a1b442d48b9b0546016467182051dde172418d8ba9199116a612f825104b610e49488419044e4a943a48c63189a1b4c1da853d03ae12a466285d5054a081c2d4831f1d5633222d4c5411769110602e879d063a3cd464a82050882331221cd2a51d7e1d2412d8251044e0ea41d78c890f5e39ac21c833d0b5e1744651877b0b52017480b8f351716319c6308f770952316a2d4c6d10a7a15045e18b7f0f7a2f542d48bc70a0a01843588f350bca2f422d4c6d3076a14f40eb84190bd63aac94b85c10b8a2f145e785a917a51ef65e5831f0bae2e3a3bdcca30ba21dec5e18b7f0f7a2f5418f8f43171f081c5e382a509522f423dece1d1dd22f1a3bdc5d1202e3ccc6358e1d1dd2316a2d7c25117b910e6113825104b632243d78e6b087217242e8877b254510e6113825b254a1d2436885af0f7a328c105831b171e10e42f58ba98a021ac221ccebf044e1d2479a820b06362ea436884390d6217947748c988873139c27f843919831b0c6484ba98da2319c2f286b109ce140421c8c5a971f089c95287491e6a096c5c78b8b18ce12a47d78c5a971f089c95287491e6a3afc7778ba119a212a47748c9c8f7b16bc12892a51d7e1ef421b8c428f7b094412d8c3b044e32243d78e6b0f7a4a723bdc3af0752094412d87bd067e106436986d10a82075c94b859f187e17146298fa117521dec27e84dc8f7b106436983b50a7a075c2f58eab252e17042e28c3f189e16a462945af844e097c128825b254a32243d78e6b0e921b4c36883b50a7a075c00087bd198210642f58e1d0a023c8475592970d62171418d8b8f187e16bc6294b8f9946081c152929f171e16bc5cf529fa3f63032660c251253d1ef6128825b0f7a330494e80610d72327294fcbf300c22f72660cc5b00c230ea3dec25104b64a7c95483a9075e0cfc3e887bd0fa233049538c6a99831f4418f86c319814aa694f825104b64a943a48bdd19462e8418f8b8aa53f094412d92a50e924aa494f8ca317421ae45c552a984a2089c95287492552081c5ee52a984a24aa462a82a509523342954c3af0752094412d833f0fa24a9e35c86b718c11f4624284fd03161f42952c7ad04b6094412f82271912301294bc6d30da2075c20b85c70b3d16a62d4841e976b171426e4441854612a45cd4093989a0c7c1d983a90bce0ad466282a5150a11040498485150e23b465c84ed02f22f343bd8bb4a52310646268c630da60ecc36883b50a7a0ea41d781d70b8e1204755859f19920cfc2f3831f056a33141528a8499131b4c1da853d03ae322420c92910b8e3aac94b5291a52230ec62c85d125433d5c3338c5ea523106436986d1076a14f40eb92911d56167c2f392a10d723212950cf750d723342948c5c10b8a4a442e886bf18a54a463e186bf1999322694892a12546322414f92a5188630fc2d28eb1188d4a962bd8c711eae199c6464c89a546322462d8c590b4a3ac462f52a38b9e17446214c898da61f0c95185e50caa195c7ab8c7f16e63222951c6b9190a32742d28eb119654a8636986d103ae105c2e3859f0bca4a5a94fcc3b253b1ae462a5297a52e4a6e36186b718d54a5e94b8c6118d6135494cc6b318d14a5e35f9293a5264a5635c8cc0a527135435c8cd2a5234a4462d8c991eea1afc3618c71193613546485291a522319c35f8ccf2526320426a86c319794a4e2d28eb119594a462e7865d1eea17ec2d192911fa230fa948cfd11876314c36184d518914a3e2d285a3190549f61ea927ca51b019c12a8098809f08cc030804ea5170a040f3528980b208cc151804ea50f019c01f8251013110ee02f84ef0875013e2e8804e96f312f40658b78a50b0f2c30e8b4896f315442a38b78a3e30d4c8f852838ab20fd474c41eb8b6607aa8edc30923b53cbe016824d0b9e3cbc7ab4f4b80ca00f47a54ee780c6025a3dbc5db1dcd1ea601987b70f51441e1cc839b1e4231cc19e44278022441a0f5c1eb084d4a0628f856c9fff0fd47ff527f825e0fb482e527d8dd61b82703c5231c0d49ee1eb81ed1f6515962a585651cca384a93cc3d50dd61022837c2e106e241ba93bc7c922e949ce1e8828aa4e306a477d52138a3615b23e6c3d524251e463c887cca4d718d434986e4a4cf0eec90352658a9e144c2b451af878a06ca211c05508453c160158f049d1f08cc747519786ee465a878c3c521e10ec606a91ae84f3194413c439f8762009c30d839f05313f0687a8fc0973345ac5cc4a15825a28523ecc40f0fb12d262a38b48a1c30fdc87050a580e64292922c3bf2489498643089c5105d2ba627e8ae8a0c710640ec926a874f10141d39062a4bf0f2c36b525b879206d292cc55113491a3e24e84170d1d3e2e0ec8f8aa48b30840da5007821a401a920c5470a92) (ReplayFast.packedGroup 6 0x1a5459a85c70a7a106436983b51d562d1c1868b3f167611bc59e84d50dfb1acc5a2469589fe1194236844d0b5e2cea129cb43165e0ecc1d482b50466094a2d7c059249d142e3a8820c89ff3014186c1d70b762f0a129c2a513f5093e36885eb0e8d024e7af910118e5016602c8093049e094c0eb817b0b8a301460886bf17c5016602c8bf282f71b4c36884190d2901660bd80590a162cd427f809304a62cfc2e7824f1662089c36886cf0d7e2d145a59189061a2a1c59086571f21142e04984330da61b4429e84170b8e3b8c25644ff8126094c02c817b167e10cc55c442389ae442a0bdc17b0126094c602433b9ece02120bdc09302f64a5c2f6833b0d7e1b0c949433b812605ec94b85ed049e2edc635417b88c2173c049824f044e05ec62c92a1005a30e43d7417b8a16024c127822702f6108c19d8cbf0b5e05bc5e986b919a6101e27f84068b5f118402a8f2f0cae2a1c66a433b80aa024c11386fd061a0cec2d787110c0339ac300433b884605d40b78bb317460cec35c8bb88dfb1b44367918882f7142c64186fd02f605d45c78c788dfb142c64184610b9e015411384370f0a1e0c38a87b3010a03b43e1802916ca31fc5d6830d16bd142e049824f0a161afc62c450b844e024c12784610b9e015437e850a880f1b44203450b8b9e3d5c35f86571769101e2f686a6866b1b443f9420b8d66314a049cbdd0a161eb43a480590126082c20382270f8a2d1435986bd168e2cf4382831b066a3c8c59147058da21c147228b371fee2d0a285c0590126082c20385d1044e1b4c1da853d03ae142c59a84170b8e1f2c3e28b450b461acc2fd8b471d562ae67658b3a8f97199c59d450b80b2024c10584070ba2142c5a286bd167a1b443598b4716961f2c2298b370fe717ac27d86a68f97089c36886cf1eae3dd432b8b430de20dcc722450b8f8a024a105c40704161f2c23080530a1518062d286008f97082c3a487ad080e1744049822703ae1f143e584170b8e2ae42d085a3199a03b43f94ab9957211cc8244ab98da60ed429e8c8d195e3aac76647cb81261f1410587490f5a1d2c7358407044e4a3c3e5847310eb11b463a47cb8ba217ec7a2866718e918062368f468417014c2038227041611cc230843b99463cd46568c8d09522e52105c0930da21b3c21d8c11080e180402988750f5e39ac94782271e6a1744105831b0d663d1c3e54875a51e089c2e885fb059a2d3a3e5c6d1190a391464047c58da21b3c21d460180a6089c79a860101e632b2300c407252e024c36886cf0bca03b43e587c50c021acc43a8ab916be46245bd4ab98da21b3c8c48ccc90eb0c2466687f389362dea3e2c4070126014c7c187c48f9703cc65947c5a52e17942f386d10d9e3274359843b193518063318b6a88770c248c4440781260974602414d81e6329a049cbc1180a10ec5f183a9075e024c2ff85df0c02177419f814d07420ea4543840715b20d4c5764205a1762b341a88ab8829b0ebc1d4833f03ae16ec5e1814d175e32720a6c45b150e32d2049c1d70b762f0c21d8be30126016436986d1252e167c0a680f3191905361d483af040a00b422a814d067e1f141d783a9067e2e2c3e5860511391f2e5438c568f8b089c62a85db0f8a18143bd8fd119a11f16303887506b21f2c66b82a50cde33420a6c20508aa089c36883a107521b3c35386a909ce13fc0a6831b0f6e31240bd87f30c0a1f1462b47b79e4a1eda102c2270da230fc2ed8bc5190a1a9c35484e709fe0c6c1028f431e76445a5e2cc3f07520ebc34e831f067e21fa21dcbc117c6024c02c81d7167e16ec21d9297178a2cd221dcb2f07660ea41d785df0bba0cfc5a382b508762d0a5e2c41d17862cdc59786d1178a2d1c5e3820509fe1a9a5e3c5db00c2089c36886a71f561aa25e2cb37165e089c18f8f3f166e113c59d4bc38da61b4420c9210978301642f8826a976f1acc95384d518d12ed65438c6c8ef71b4c32a829f0af516be236903686433afc7be4093875e0ea419e8059044e14f42a0826b012616bc2e485ff0bba17842868321150e335a190cce107520ebc19e877b06422ebe1d983a9056a310c64c843b863e2ea2190c3b307520ad421d8bc1064213bc56e443b9dde0c7c3a7878308762f445d4c2a5151d1dee1d983a9056a0ebc19e8c3b1786316c633832309de1dea2d7c1d7075e0ea419e805904d616ec04986d30da24a5c2cf826b08320ebc1d4833d0b5e22745d48baf168e327422a8c84975f21fc18f832317852ea65978c4308aa30fa2d7c419075e0ea419e8227089a18142d78a8718ae335c5c5c31f10fd2a1e1d083a90d9e1f1620286f08b5f30ec5e18c5b0f4e31aa102c205167a324422a8c78840b081459a845f18e10816228846b166d024e368918c80b3089c36883a9075e094412d80590126081419e85af1d721f123dec7bd18f2119465247c58f8a0ebc1d4833d0a7a150428286aa8f8b38745c584d50f8a2a1c62d47c59c3a2e2c26b84d525460ebc1d4833d08b21aac2738c5f0d7e314c5db87c517a52e2e95183af07520cf45c58453178a30fc62c86bf0d56320c27387c5171f13645d64b8ba5460ebc1d4833d18b6310c5e386ab09ce1f145d786bf09b2326a5bfcb7f18d61afc6694b7f8d724a62543c6bf19351ef6234846f18e91dee1528a868d631ae462c45af8126)) (q (ReplayFast.packedGroup 6 0x2daa5d6c45519e52e8e37b82f88ebf0b7c1a886a10ebd2e3e1bd809e9717105c20d84de96f31b3c0d38e2896d70b841b68312966f399c2b648118182128a3d9c417217d1dee41780cb10c11d4623a8d4e8dfb0fd482246bb87e63b222d7c5ad251507ae01c81ea8a7f3e746c643078bbe0bbc29f83070dfa16bc20c8bf30d763aa22d7c2ef0b2e164420c84170836155c2a285af17b24134257865505622f74114877a8dfb0bbc29f841b1832187a183c1630dfa177c177853f060e1aec20c8417092219bc32246fd85de2272322c557193d0c1e1778419082e14f42d78beb18322fcc5ec8bf7095a00e4337866d180a0c1c3a88c088c3f155c2a2453f834e204429f8f1285df106420b86450dfa187c1778bef089e1eca37ec41917e6114c22781e71809187e37e86450836187c2b885448c3f106430f81e708451bf632284191b5e2cdc22887b31b89191637e8419082e2fac6cf8d9117ce115c35d8d948bbf105c2e98d930bbe174c0f386450f6b114c6d946458ba610646d041e7883236846de86fd08aa11342c885890c16181c6ec82270ce236dc6778db504c2097c12c85ab1b0235946b9803900c238340f345d38bbe11342c88589168e174c305461f88c6113c6d145d38bbe2d1c59b8419082e1ed432b866f0ce2174c233844f1b4e33b46d485ab04c2097c6bf8d6100720a0430f81e68ba7089c5a38419082e36446cd8d9908b6174c3088ceb04b235c403082a50c8a3cd25a3c419082e2d1c6c884591b2d2d1e22784651b491ed63da85de966f106420b8d9f089e36ba3dac44d0b221624303461f8f6a187a330c66121f92b5617083d721091f2e1b88e2c8f87074c0ea86fe8f7f0fbc5bc47b397ea2fdc35d8dbc8dfb105c6c945df8bbe227235dc5711c51177e2ef86bb0a5622a235dc5df0a961bf43d086ba8dfb105c39687d70db72e445a680ab23ed1aee28785250d6b15a42a788a28cc339245a646158d1203fc89845eb815617968a28b4c8bbf105c20d84dd093a127c344861b01561b6a194c32d0651175e3098615057113fe03387be89db169c2fd44eb879618742a386d889d30f4c6224423884636fc6d884591b4511d623a8d4b09da36b223ac4eb09d2354221cc6f71b79108e2118db308ba3682211c46f08ae369218fc09f080a0f543774307847e3012129c5a7047e3ac20f3c2810476079a0a6c04d00b2322c81e4059829a094c65285af252e01647f3831f18be0c2465786bd0d6a0c1a18fc6bb0d860c1e65985df194d05360a680590b5e3f9c1d083af0845053612985af252e01647f38309029a17b476785af252e05342f18c04829b094c2d79297029a2e3c653414d829a094c02c85af19663f9c18486b3195d053602c85af1fce0c242d792970bca177c2f58253029a32346578c47194e32b42d1911884a716bc02c8fe707420ebc12983070916135426b8313032a0272183c5af252e0c1c2f58b8a861b0f347188b4c860f0c1c186929b060e10e4186c2530b5e171c02c8541063d0c1e12985af00b2171c2a0830709160c3418fc40b16d50c3612985af060e12342458cb909fe325494b85c7082e053436986d118c6175c3e18c4c860f094c27f84750b5e4a5c02c8fe718f601340a683a9075e0c1c1868c97192a316c31985dd0bbe178c64c8c9d067e310c32f831f15a90c3629e866102420c32330c3a10a7a0ebc2a0831309aa19842ef860d0a0618cc3d98c650d7632ea330cc631972175c62685ed0d7633222ebc22f0bae3f4466485e519890c1e2d7825309fe01642e3804d0a7a1504205830709c20654186cec50135094e07980590b5e3f9c12983090cc22cdc5a2830d16422cfa129c6610b5e4a5c2e3841700b21b4c1da853d07520ebc0eb80f3166e2cc4186817b1d56179c59f8b2f067e2d1c18f82528cc310cc36985af082e1b442e387c30b5e4a5c33080f308661f2c59f4661829a19840798b2f168608cc7e8466181e616bc94b85e500b23f9c5a386b916620c2437e44758b5e4a5c2e485c7029a016429e81d70c3603cc5d18bad167e19842d08475166e12b42f48b2f04663fca23acb3f07660ea40bd85e7165e19d45a182b508e92eb602c85af18f6186c1d983a105322ebc5d685af252e01647f3804d082e14f41d7854103ae12bc32980630146037c04a8e852492050c07e4bafa09a2eb602c85af0902493a5d1c5af252e2e3e18687ca971717948264b6b860e13825a5c53d1d892cf603484851c3a026c796819506812c8e0ca809a96431acc35e8b47066a2cf2566c06517b52ae61198bdc93f732bc35986bd19660cd465247f380b63df23e5c5dd20991f16337904c8ea33ab472c87508f873b8c82647b39986376c6e747518b9e19847ab417580aa00a40ba808486671b442f683330d510c1e02483068e0b1c1422d845518e91c1659d844f166905360a6844d00b214f42d78c7b252e1774306863324c516be02c849f16b612720a6cc05029a16bc380cecb1676118464645af8b5e018c29e814d095d1a5664a8c7d089e329a0e8c1d10e0116be226805924990536226814d0b5e1c1223ac233054a280a0a6c475061a053223ac69508e611d43a887b30d721acc5db87c5195d1ece29e841903ae1b4c1da85c71d5632ca3a8c6d118f21d443f98c848ea31ae43598c590f8a320a3a3c4d519a21acc667470583ae) (ReplayFast.packedGroup 6 0x165a14ec49f07521b3c301829d0b1643d472984a904fa16a438742b1893a30643338beb08ca0ac432c866d112e127c14ec6b5076614f41d483af0a8200ec301871f1e020acc2f78c7304aa3e1c14e8f51167a141a38fc00f00760ebc2a080a31f7e025a35ac0691695196660687050b96119433387b28563003c60c8471093a2fac23286d30da214f432c86b50e3e2d0c3368b5322262d141588b21095d1c7e02c8b2b047e169421246b5893a2fac35a870580b22f6235acc1908ca199c582824b08ca16943368c0d084b10947ba465980b2099c5ee84650cce0ecc1d48233145219b415a89fd054a03cc5a1460380761b4c29e83a90caa179c25780630b37025c90c8efc8b2f32cc1998c46884b10943d74471801e306436986d108e207642f182570b3e2d9c38f44dd85062d62238cc190da60ecc1d486b508e21784254866f220511c62f085410e0a1374382805907660e8429e83a90d9e09842cb82b5052a19645a18cbd195a332c2cd84710cca211c3018a648cb31ed402c8d65188e32a414082a50cb21dea3dac0590cbe03cc5978b2b16820a94140877b948e20ec301471f8b721272382c3b307520cd415a83af07523c9c1a38bdd0e3e1c1460a471f9e4e2efa382cc0d06462ea2301c60317851ad660c85df0f8a09841138bf30da614f42568dd90bba16e432a8705053e15ec5ee45df8f8a18322cdc05918660a0466545978ce215d43774591854a291a26ecf4f1e5613722c1c5830d4d16261f483bf0a921a0c0da441b86b62d1a20cc00f05320a540518e7e882f003c1fb827105c20aac89981ad073e4754011924324010c1e36786f085df0d8c1b48a0883cf003c38f8b568043008467982311aed0086125823319cd005e2778da2801f079c00b8021105e0fa418388a9001e105c20d90250a5e137c40d80ff0a921a0c6fa40218042177c17788b68043008440d42ef83521b3c8e6415d877e47c2010d021001e16242cd81b917722f6a00bc0171129003e0ae8017112a003c40d82d905a222c44088852801f06bc007841905dd003e287800f0a3e1f8a007c021001e2e2c8eb86970255106600b85df0a921e8439690cb083221143f7888f21e2455443144198a921e8439690cb035e15841df81b50832005c63188530acf1bdc9124419815606bc20b90e318c50bbe2a482ef083215a42a684ac8a0712f42b644b59f6e1e82175c3bb06b60ffa0aec307115104ee3788162803b1e7c9324017802e316c35a4017802e0c1c3da88a8802f0c1c454801d18c2218462180170d6a165c2c885890b36200c458882f1036147c25e927f0ace21fc437836d1c8204ec3bd8c6b1a6100760d4855f178e318a00bc5910b2e0bac2cd8589003a04ec34e886105de106401080171006322c25a855b18fa0574266c3f1163d0076430880305d6007434e83f50352106420d8c8b191a31f4631855d0a061b3c2664c8d86da3a2200ec3f50d6a0f442c88021002e003c00e8e7d210e3e2a645c3071152322c25e886f103631e628f85d285d70bbc35a8c5904e20fcc1838c4307a216442c48017081210143778c8b0d9e0bac3048f5119020ca2175c3f30d6a0f4420282ef18b209c4010859b05d6095c64083b690c31ad4177886118f23162645cc43116121864308c43059a22c263cc6b507a20bbc2c88c7907e609c48558c5721e531e635a8591002e49cc73e4c6b85de164420c859b219a1a9a62cc3f31ca1310e62186b51022318a621d22f0d69304639687a125012c7e1b6874c9147468c3d0489d9ac608ec11f82291bc5226628990d890531dcc28990688d6b105c60881e718b2214c20b849f05de106420b849d0c3612c40628f7f03ce221416983071152005c007801d0186037c1e983f311621f3444c850f113a20a42a383cb163e1ad244ec8a3100604c42878e770a8e22da3dac5491035079e44e8307115212e40f387b496f30f4c14547a98b561ea244cd0710ce21022322c05905023592190c3b318f10c1e32282ef85de0c8418388a885df0c844548ea905de226419088a91886155c5bc42ef86420bbc45448998a56226262bc3751c812ece1e78bb297b7105c20d811b09c5174e59b90f08643174c62b86570832105c5ed849d093e19b46f68def1be231ac2e785a50f6635941908b5a99130a043874321844e3d5c7c787ad00020c823d9c5a5007208fc7c745d3882e12742e98c570cd61ecc20c8417116e151c25c889d0922193c287877b24c1174e62b86330ba6206c3368e9110a62254160914b10c1174e62b87b30ba622da640c0270cc6300262bc8b11886316c16988529887105c6218c5718c531f643f86a1114531e602c82948a17142c3c24c6b8832105c6f68def08a637c2266c41708363dc426684e298d31bbc82c4c6587920a0c0da4c63916e177c40d4c618aa220ba62fc05907660e8414a4c5b882e030424f4c598836105c8124c578c761272621c417182346dc24f4be787a610125a3cc0b1c0a2cb23fdc1311aa51ed65a38419082e364c3da8da08fc71fec2ef87e297b7105c335849c97ab3a6c1ff4bd3a44e1f725e8c62f2121159e2b38e6721e12f3e6ef82291bd12f36082817e979701647f44bb19762182a5e3c6cf1c51204620b863310212f163188f729783385c5964bb987c21a6a5dbc379013d2ed61f081bc97670db47e54baf879e))) (q (q (ReplayFast.packedGroup 6 0x135c18784d505e62842102c04f07520ebc19e824f040a13541058cb308ca3212105c20b08ca1102105c4d50d61081602783a9075e0cf41278b7e809f01641d783a10e0217c402784d5075209942028f850d5e0cf45bf8f1b0d5505ee03a82470be2000c02c82650006091c03a822d1455024e00784e880eb024c1028067012605ec60c8003048e0bd403a83a9075e082c10f8227048601645f98bd9181a2fdc5df85a700be3b4a121c3a90a7a019c0bd8c190006091c17a8075076a12bc0e48c190da605ec889866d0941082e03a86d30a7a082c889866d095e1094250420b880e01d410582270666090c19a865d06421ebc3828e63084a347c5b08ea716a23fe426b8b64884b00ec76a433599a21ae463343338486303432e832106662fca190c05909da0c82199c7ad1d7e3d4c5c1420b8be23cb401d820a8643307c35c8c3681273064001824701260bd20bdcc190006091c17a807502f61c040bd8205848e17c4001805904da336c60c82f507420ea420286af143e14b446a836917c505ee60c800305ea091c02c83a107520ebc0338093080a1abc7b1830f0a5a019c02c83b30742027404b820f007608141498c1f16c209fc534409380ea2fcc22c8bf680eb0c842f78075075e0ea457480930be20cd40ec817b066616fc02c854104da3d8c271433583b205ec2de8321066719d45434321875e31cc27d83a90bde2ba41a08e6f0c9e2a1a121c5cd0b96334210fcfc50682087a11bc02b00a20212116c059046e08b460f423780b2090c11b8c1c85eb091c00182f4860f3c2c26f42f597fe1b0c5f1422d848608b461d4247980a000c60c80590da60ecc36883a10d9e0bd419091e5060e2a1c3388295066a091c1998425226e0bca212c05907660e8414a8a0b13d210ec233845b084a0a046118f4f184d109663f8f4f192d0cd6007925311490cce123805916622cac2d091351689091e02c8247166208ec595424780b208f41238c1e860f306400185410d9e1b4419091e524ae003c02c86d30da20c1a190c00f00b21b4c36883a1075e49a4183c3071786167c2f1832104c61832190c5ff0bbd0c1e2c98e6885eb301460c800307520e8420283070d9e1bcc3e28f1b1f290bce02c82f5183e30d41798ba685eb3b1c17882f517550a762da829c85b7019c12c8f6a853b19c431e41cf839e11cc2328b34839f21d459d40b384aa2c8a027c5a90d29000e2388c190da61b4429e83a90d9e150414e8321039e0104027861b0b7e126c31e86570cda1094001825500ce13fc04d81950aea138434d8e3d0d5d000e29e854100062dd45b684dd08de2dbc19a84d516fa1acc5bd400387660ea415a80590a7a15042c880031aca30b4237845918520ccc61240038846000c0788ca680070d243678bdd20721d043a987170e7a1d242e5827f00620a9479a8a49040e0b6c00183e5061a02ca2c8ccc5195a11bc22c8cbd19320cd43a344dd96ea2db422c8b68884b11c414e804f0936306436983210d9e16fc31e866d04171c146068c051a3e2d52027c29d039e0104946820b08e20a74382832107660ea4212829f056a0acc2548a6908760a046618c97189e169c333804e884b11c414e81cf0e0a1644105804106421b4c21285971cbe170c2f385a70caa195c5348281173a4a2462744258416164414e81cf00820c8429e84af084a137453445918d6a073a211c23f04523132105c1cf0a7a3aec60c8471053a073c105859104aa108c02080591709108e10584228b23010404d81950845082e02086d1074214f42a0820b200a026c0ca85750b22166c72f8f310a0e391414586ae8b2314f42a08f870a0e31ca105c70506420ecc1d482550416329c6618c4d050219942e184a90cea331415a85908b87329c0758b9a841709542e18c4708de312419a84d5041631522e1c70504aa010419083b30752166c1598e5f0bce180c2e182a3172a11bc5cb833509aa2e843598b9e8b87003c36986d11076167c2e18645172a2e7c2378b97066a1acc5d0464581d627ea301c2811811166e1d983a909520ad42cbc4a1084b14f41d4859a86670cd426a8c370d6630d20e7c29d064211c40e78333084a1c04534433380b20ccc24d877b04fe19645b64333887603cc2d041cf853a11c460c80590b2e073c2d08333185a0a0466145a180b22cac1408b4086673064238829d0b2e073c604843b08e6092c33380590b420a041998267183a28a4944867509522e1a199c05903b205ec2e18c350d660ccc61b443b8c8a32a20e7c43300b210947598d65167608fc015843b039d137602c860309ba30ba301c28104fe2dda21dc73d0e9210ec62381d902f6170c301443b80a610ea2cbc32100b21b4c36886cf0b7e126c31e866d20c6099c2128597167603b45b6459787660ea415a871f0466165a38fc059165e3074628927516b9165e02c85970e3e1dee59580ed16b11c7e13f865981e62c722cbc9ef13ce11cc1528b42884b329c0798b3e864301641d983a10526126c19042b18cda386214ec471180a127460c80590562359463a85b3047e0a74656842500b2359463a85a90f7a11b459d8069032a165c81c919916d9165e02c8d650b6600e487f429d98ea01646b286d30d9e19b414e8b3b08da196413e8e1923660a7c6578fd70eea1d245a785968cb311b402c870f1ac9180e65785978d66) (ReplayFast.packedGroup 6 0x3f3c4528fb902b514f62888b70857f2cb429e876b0d120afa2cec12b1c0d0afe39682be850b3c6c14243118a5a15d2187c36f0fa10a6e1888615061d0a1640b82850b3a164c35388b3113e0a6c0ec81dd03ae0d241b4835d067e1ffc3f3886a8537152c0ed81d705a2213c3f7872d0fae2e445a687730156186c14d886a8fdf0efc0ec81dd0e461dac59683ff10560f8c832833f068e1ffc0968e5b0a320604435807d06de20e2142c59d0b261a9c40b83bf03ba075c459889f10f61fbc2a583e50d420574922830d0a7a1dac344868b0e5a21ac87e80ff062e0f5c42782851ad51fbe1a9887a8fd314b4779429b87ae0a6a050c64f01411f9e1cc912c8f67151c1e0835d17821dca30ec547247e184e732926484ff09fc77546098aa23a7a29ed12f07fd108e28c86a10d8d100e2a8851f075b151c2b442bfa1fa03fc703429d8a32184a141c87f11120b4c4214015802a0fcc42782c310bd005600a86cf11660054141858b0b3a1b3c34d884f0742102415f86ef0cae0a74345886a853b000c22686cf0b3207640eb8c3518a609fc1408b7b199a0a7424d8cc7190617443d942bf802a000c29e8f12850737fc422415b83b2075c55c84231859005600a81db03ba0f541db87cd004e186c372859302b643ac817415b802a076c0ee83d5076e1f340ad8c811091056e0ad8026802b162c2ce87ef075a0a0c00a82bf079e0f4c20187e70d36182430e87f90c3619ec4178d4710a6041440488128c3b182430d87e910161874433867b0ff3164c2c582610c163d3424784e48fcf0eb414182bf07a60f3c30480150fde164c2c581d90b3a075c0ca837f0d361f9c41d84e51e9a35723f3c58b0b3a1a6c00681d70036218215fc0150fde076c0ee83b702b7075c1408bd6802b0a0c0ed8015003e077415f837b19f60f3c3f3883f076e06a440e815b17110afe14183ad03b6077415f88a9076d0afe2c5859d07a6100c34d87f90c120afc418837f10791826006801f031e04aa15fc1d903ae2f3a141c84f080a0f4c1e787ef03b2076c2ce81d7100e227404f91e50c1219bc15a8283057e216a141c283057e2152141c1d7001a006c061868b050518260eb81d9113a089c2c9858b0c11202e0eb886910362052403c7ef0b1616740eb83b9079e0f4c459880b100e20cc2a5869b107638cc41b82829017167490f91e5001a075c00d8847101622c4430c0c30505211e435800d03ae006c0618283015e2182141c2830502346240dc105050234da1d6c7ef03b6077440d83b7103610140eb81d91652069c2c5800d003e16745eb8281106237fc1d68ef10ff21a6c41ec8471a8120de05587dd0e1606d23f7c0271c721fbc40dc3d3001a006c401c0c319b10eb60ec81d707591fbe40d83d3079e200c006801b01861fbc41b481b87a6003400d80c31036487c2018d1701e236f240dc3d3001a006c06183cf0b32098404f829d0b3a075c6888d871ad2206c8f2883d05e23732458c68b102922a600680150036069c0618b56914b076c0ee83d11f9e49b41db486790ce1a2c45548978c760f7c7e7489587ea0f5471c488f87a218cc7e74823965a0b64411487f85a20b644244809902a18744044875a27247ca2cbc72d0fae165a437c68905f5184e2a981310c25218e1e2922090c3340c1788d0690a721a430e88668dc71bdc371484b8a8e49923fcc83d0d16212a3f4c7e90d161fe2423c83d0fce04144044845908a213a41bc833106e162c2ce869b0d16344a422c2cf107120ee419868b106d20be3fb861d0ff1206e141827f1ad120460558ea090070b3c0ec81db05aa0b1c16b8843107621241f990828fdf20c40578806864f0b7c19347e38d2e40223e8c20f1d1109ce15c827305651f1631d86ee8f7b0ae48b580d08f6b156c21e84ae8ef7467487e475387ea49e23a3cb3903851d0631d901e8d6f36346c186b71b091c7e2ac85788e2f144425c856c8e0b04c428a905c8e0312e494046d3812e33a235ac3f31bfd1ace28a85688cb30f4c0dd86591bed1ac62af86959c12221c17a46658a2a2dc232cd2830b7e190a322c5511dd9134693586cf0352157c2a284c1096612bc32285a109a21b92322c4b3095e168424e40d5887a2e4a054c271016a0354054447989de11e231ece031be5003e2ac8e1f001e3a62309c3e90c07467c0e145ff86d20f045a345e78e5a1f5c87e8e230dad177e345835d24ed173604780890045170e1188f348b7f028c021800e8b7b1a5c8d091568b5346f418a40a184e20284728423782d208da2d0c6130bce073a2cfc72b0faa165a2cdc54b248a460c186442b885602f424f45979722460c5a6400f801e382a2c8c00f1ffd15060079126848b003c12244fb801e488a0a9c00f02a5050e007814289d3003c87344dd801e46aa238c00f164d11060078fbc8877003c7d64425801e457a203c00f1ef10cd60078f088667003c84740d1801e0342190c00f1f850bd60078c4485e7003c5cc4273801e4452134c00f2111093e0078f6482ab003c0aa411f801e047a123c00f21ed090e0078e74845b003c7e0421f801e09ca105c00f1dc508160078e9c839f003c2cf4023801e008a0bdc6ef05f101d603484811df6112a027ced72081000e60c8003048e0bd403a817b045a17c402c83a10a7a0ea41d7804f040a3c84574833f0bce12cc3e88269039e)) (q (ReplayFast.packedGroup 6 0x4a343204203847e126c6e785af0e7a3afc237405b8b8e01340bb8dc91826039c67b820304a2019c0a68bcb1b5a17a402d8dd1250e11347be80e30f0234543dd8b5b054e373a101c0e719ee05dc6e48d7919461d3c3c1848902ee3724240820304b6493a27bc8351b8512266d6846f8fe636ea231c0e719ed05de6dd883b02ee018c3ba417788c635ac0bb825f0ee905de2318d6b009a05dc6e184890996304c40d8c1508de36b48ff85d51b7635e427b8dd11826305430f865e89ef08bc11884f68cbf3f4425c82248bab177481444f799ee11fe5918d8c82ef3054609846f02ee36b2237c47f156505de2318d6b08de33dc609881b1af208c46a181770052014c22f8f4088df013412f848d2281118e6dd80311af23d64418422980820262101cd8d0d86370c26a86bf1ba506162658f6e806306146ce85ad19ee00c46d688391a6212a46e88dbb182a304c5998dc90082120403481df04062e143dc846f1b8506166dd88391a6200c46d6883f0b5a33dc0188dad0452175432f8463191e345401d8fd91b92121c0c24463907234c40188dad0b5a33dc6098c1508ca118c6e48dc31f2a13dc7b7483f8952374241cc0eb1b7520de81c85af1a2a126c6e7477981ce34c2140c4671b7500c6018828119ee116c6dd428180620a0422bcd9d089e36ea140c2810062113402082291b76115c6e18ebd1e3e135426b8d511b1a374c6a1803501ea05ac3a140318b5a00c467b428185021dd667b85ad81e636ea140c281006300c46dd42819b9211646dd4031845200c48258dc883cb3ec4758403184523a4c6988063006234547d7873d0eea3f5c6ce849b1fb6373c13085ad0b5e0a046c6803503ca350c178866b89b6374a018c2291fa237446478d9d091a3fd401885dd0b5e40cc6e78dd30cd640ba29fc7450ef23f5a0c2c229107214fc0328099012e09840c288371b1914fe6d682290a7e098478f8dc3107b142423a8a268a7f3544114853e907320e46e884a91b7620ee0758d30907336ec1148fd11b5a03cc67b80690cbe17540788d1500761ee46ce8fd91b92121c7ef809704c2363441c8d51202e3fe43a54839830a20de7fe8d428f7301a40ef82031826305459984811b92026404b85a70f8e09940c4805d1aa1196e77085c28c831afc6c646118cb6172c23285a5083e18443ba87b90c8120d63618d8c9067123c418c0f319ed20be26085448f93151c34587c90ee51fde24e84310fed20ae1f086e4904743c47338664903b3f9c252416d877e1da43b58e030e5a37cc0b681b289d30fdc27447e38a4e1f8a20dc3bb0835206e02c8fea902f016475745c380a6170a40ac03d1599204e1e891e2901f0fc464642db891e0b6a27fc25509fd1fce22c87f28b6f16dc7864321874a0c82405c05920051ffe3148fa88fef06a48b446f587f233fa274d16b09d1164e1018a148a830f642a04245887609122bbc3590aed162e02c8d248667164c199430580b20c121d9c3ed1c850c861d9832085df10c424f42a587e2301a142c1db0a921fdc2c586f5050a1fdc0ed82a50e6240841778a23145e27d450783bd08350bbe81090b307c2059c8ca838705de136428f8d828deb076c2a487ff0bca1bd449e47ff8fee076c2a4858b85b20b4c49b858b13d91fde2a4894103b6069c3e686cf1df61fdc214849f018228e416989f68fef1fdc14247f9897212f451447f782ce34342b08531013a386c515470f897e149406a46f583b643b436785490ab63bec788893909722fd22f2c6cf0b33069c77d458b9c6a18ec06081bf20760a5a142c8db050a0a9473c81db0f9a289416889f6854b15244a042858a920a148538940850b15241428e79127a0b6449b4285850a288c16889f4850b0b645124283897a4a020edc5471475056e1388e4c80372f542b4400d909e003400d83d103b6075c14980c107a23f3c30d81db03ae0a4c05588b30bca205a006c00d109e076c0eb815b1f9e0a5c6fd83df07ba02ac435828311160774407428390d602ac164881710b607762a591f91721056e006884f112218cc16487f910b102863678b8c803f0d24813400d801a224414f884f03b2076c0eb8c590b320f4435d8c5f00060a4c226849b0952056c0ec81d7003e15ec60e870f187d007e613870f18e1003642780a1001a0da43ff400d87fa075c00683df178a0a0a006c1dd001a0e641f18fcf0c360c3431982a4801b07740ec81db03ae0ad432782a50a96003430d8b4d0fba1c2c5c880ab05260f5c4358de705b21fda006c1db035e0ff4142800d003e075c14b8dfb015604ac4358b910e661f7c70986890dea37520eec1db03ae205c1ee80c10525028642782d507fa07740eb8e7901420a0c40b83bf054a44e43b5858b069221d416c8823106a2bd443c458b85b2164c2c581d903ae479c41a42a585b222aa050c1d903ae18cc050401b80360a94448480786960b7c8f0401b85b222b4168801b07c2201c4274809a1660f8431791672329201e3188fce8fcf157c78847558aa2191425e870c80370a9400d82828cab0f7c5e2401b801a006c8d3889701850a96152888f00290a9615286cf002a16661f988a4854b1f9c41587e710be16642c986550eaa07640658d21054a34b23fcc2d9059a215a3f7c16104490a0e44b82828fcf06a436788948fa306341c2415b87a2089c0ec8c5907e6) (ReplayFast.packedGroup 6 0x12c3d7804d9d6236ea025c02b1b3a01e40268d7900ce012c7b58d43006e00b461c8dc8809701e40268d79005a37241288d6b04aa363435f8dd3009613646a14079805a37240268d791b8601e412a883480f3370c029805f005a372402d883d200a20d202fc02d1b92017c03ac23f1ad5017e0268d7900ce00b46e4802b007e09242378d8d081613fc272405b809a35e4033802d1b92016c02f823f08de00fc6b5405f809a35e402f92871ad5017e02d804d1af2019c03a8f6b1a862c6c7af8c7309fa017c68a803b01663634809902c80eb01346bc82511ad636ec03a8dd1095220ea03ac02d1b92199c0158d9d0b963f6202fc02b191e367202dcdc300b601346bc82551b1a00b43618dc880b7370c029804d1af231cc0338f5f23ea026a029c02d1b9200ac6ce803b007e345413f8d6a809b00b46e48233009a36b46dd804f805a37240158d9d0b4a0792026c04f009a34c2027c02b1b3a00b46e48e8f1b7501360168dc90ba200ac6ce85a5095237443e3865d00023e3a025c02d1b9200ac6ce853f1d4d00b60268d7902e2013c029802d19ee00ac6ce85bb007e40346d6804b1b86123c02f8d4300b60654205809b0c16374c03185dd1f4234c479e8dd080b700b467b804b1b8640646a8848f009e014c026805b1af1017e0168cf70096370c80c8d51091e013c029804d1af240c402dcd8d06860c741178a128097016c6a190310095016e0168cf700a640346d6804f009a35e40158d9d1dd21dfc735842080973634029903b0095013e0278053805a33dc02681851af1013e226805f1ad616ec027900b1b59013e0158456805b01346bc802b1b3a016c6c6802d08aa11ac6d68dc3006235ac2dd902a805b01346bc823100b636340158d9d009a35e401680851a8603dc6b5825d00ea014c02785ab00f103de02985b30456013a042c05b1b1a01346bc903102e101e67dc8dce80eb01346bc82311ba200b402d8d8d009a35e4029805f1ad640c46a1865b1ef500b60268d7902e201d46a8805b1b1a01346bc805300563674016903104ba350c0b48231010a1c447358fa11ba6476c0768d1480eb016c6c68dc3009a35e403a805f1ad616ec12e85c31ba2177430588331b7501d66e18f271b5a01347ae8d7880b701346bc805300563674016823500f2016c3a787130f063c1c0428dc302de3544793807480f300ac1408d9c80b71de402d8dad009a35e425485c31ba1016e02f8d6b03ae01346bc823500a600ac6ce802d0f3a32c47a18d51053e0c6c03c87850e2a016c0428d4302ce012407b8779066a453203cc04d08c501d67748dac80bf05dc026c04d04b21dd202dc45502e901363ba804d1a2a03c46dd404d80563674609880b1ad616cc03382210bc6451c1fb831b009a350c01d805b1bc20aa41798fdf1bba02546d6844d091e04fc6e18d5100be01e202dcd310076019c11085e3228e0fdc0268dbb00ea016c6d684871f3208b202dcd5100ae00ac6ce8c13101635ac2d985e3228e0c6c033804d1a8610cc22780791b86123c059805b013501e623a87d880b7304c4058d6b009a350c2f18d8d0336016c2478f2b1ba501d601d802b1b3a304c4058d6b0bc6451c033804d1a863a546c6904f1b5a113c11d8ffc80b700ac6ce844f047601e2026c04d09ce16b467b82db1f2a370c40a8474809b00ac6ce804d206235ac2d980391d2a35442d68cf709fe11342438dad00be3f8421a404d8eea205403382210bc6451c1fb8c13101635ac01e8d8d03b200ac6ce834105ce008c026844d1b7603ac69880a31a2a08ec647404d807a3772015c02b19ee016c6e4804d1eb235e2026c075009a016c6e484d71b8600ac67b848d03d23d2c23a85091aa200c46b590311b1a08bc2c941e980b637240158cf7030b097c0b8c0311ad501d60158cf718263054599805b1b9100ae026805b1b92135c0158d6b2062370c6c684db00971b046e9402b809a012c02d8dc9182a00ac6d68aff02ed00ae11e804d09ae370c22f8055086600ac03a8d5108ea05c419d4075806235e4026805b1b92135c6e18e951b1a01d43354177806235e203ac5b100563c14178824103d1016e02684db1ba6016c35e8dc280b7135c026c1851b5a05dc6e48dbb0cce11640bb8dc900ea35ac026877500b634c40318303091611bc26a8dd30b4606146d685cf04a617ea237c227049211fa129c0751ad61dd4181848b00b634c4031804d0f5a094c04c402f805e0422129c77500ea35ac0c282531b590c0e0bb8dc90eea370c03a8d6b0606102c11b44639dd235e2181c4f71b91094e1288faf1af1061602d8d3102ee37246098c15030a370c2538e8d046f1af46e94185982a304c0c242039bae0c0c6e9407580b634c40bb8dc91a8600d403a82371b9e080c3d78e632072126c68a42039b92094c67b8dc9047e080c2548462846f33dc0188d791b9208fc01a81df0cc616bc3a28e630e261ebc10184ed046e172c6a88dd11bc244847e6420388e636ea03acdc90406398c3d7807484a736b41298dba80eb00c46bc823f0b4e304c60a8dbb1d6236b42f78074840708fc41b405b82ee372402d8d6b0b4e08fc10180e719ee12046d68dbb0fe63cdc75844639ba2172c32e84ec8407016c6b581771b92350c01a820308c50a9e3338dba840700c46bc8c13182a01040718d15040636b48b28e8d1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x105420981a50aa23f22088c4c702a204447cd41c78aa20bc2049c8190126093c11b854f038e22d4178c1a5082610542a386cd1f91071e0e3882702d306e408b839902d1071e73c90a7046e153c3668547038e2084168881e838f069c0dc811721820e641d080b702863a640e3853b05e10e461fa816887171054208840c85230fec06881c6849f37e4049c801049e04c40498805026620341fc911085071054209856905221e7c1c6838b0f29024e1278133026208dc2a780930722102c4168133025a22d443e82831f3d102e207841508261b342a383c11f920a445f28bf902d6135c5d24391825a208443983f91fb90bc620a841108263f247b78bec85070f84859828301ed0aa62a386130ee50a36146854485231054209801b07220e4c7e4409387a637dc098882d025a3e8c049828380de103c2088d9109ae368a127c2371032093c20884150a9e13cc3c787a30ad2151c1418291104e08844464291882210542a784f30f1e1e8c2b68291112600361f0800c852320843e684bd10490a36261811e850708dc2a78411082a13cc3c787a30ada1e4c394836901e60602127c411082a153c279878f0f461e4c39d81a503860e4c1278547055222d43e68283115d08de09d88a680cf019c0db422187a600361fa800c840b0f4c1fa8220827704ec44982051032103c754852d100208dc45a86eb24fa1e6c26c84d510da041469d42379d5214b44008fb511363c6c450840f0d9a152c148882d035215645fd88af000612ec2a284cb1b25081620c81af1f6a429c81081630dd608dc45a82051002226c436851706c617cc3458553051a1e4436542bf8dd6489211bc6ed115d04ee78d833b1d52228409d8559105a0bc4205413b8842228428b8417103204ec4578fb50af21b9c00188b50a5a0afc41681a907f23a640a782370a89093e20a8411049d101e2078411080d0cee19d88a082773aa42058fb51d523c6c2ab813b000610842f98657081e104445082f1105a06a42a284cb093a365c6c88635225104ee32b83fd0275105e39882d110a108de75482370996186c2f5849e857f200420b88a10aaa1b9c15f88b4885b3bec25f81ad035610b40a5844720e510b603c80230862137a206c139203610342794425808201a404b44219f6a226a20ccf1b1141105e2a9828d081a302a205c52d1001101e5f48bf11e92300a19dc87d06731aac02d43378e5a443219ad0eb0c3617ac750431d887a2e4c8c88a33098a131c33791fb02de10b408f424f849e1e34279428f851e1b62102c82d040a2062181c6ed22c50bd60d28415082614e439d81c285e3154c60585190e721e3c14642bf879a1bb444983e906d20afa16dc0b7017a01a401142ad87822cb2154c1c307d2224a153cbaf10f90a460d284150826154c28c87630f1a0a32147c61b21d50a3620a8411026213ca140c55d20e509fe1e78ee484d30a1c18242538d121b2a128c27107360b9c14a8e37008a008a127c413082a1d8a125c3f7216d06c61dd8105184206c2124c3cd169108ae214852f204a43ac24f84c3098201d405b822b0bfa1262123c3c1208645d2122c06f0fc100e62ac81531d31005601c8014848718cc72e4241804604ac05a81ba847f155c256406180c2142c774423b897a435a006c00d0d6108de00687f6846700342df422d801a1342115c00d0b99088e00685a0801f00340074221801a1a52102c00d0cb1080e006841683ff003420c4093801a024a0f4c00d0b2107960068bc283b3003412241d7801a1a3a0e7c00d09f5054e0068152828700340a14185801a1bd20bbc00d09b905d6006847082e30034220416f801a10ea0b4c00d084905560068406823f003419a40d1801a034207bc00d05e902ce0068268813700341274085801a3b7a040c00d02a901e6006811e80eb00341234067801a090a02fc00d0409014e00681ce8047003401140159fae16cc7fd400d80a6003400a405380a6224202dc6a10055003613e800c80a70b44006404f9c06167a026c4bd2509012e25c9212806f380c322403383e23dca018c5f7010211ea016c339066e0eda015c02d1b9200ac6ce803108ca36ea018c7751b7600dc6e780331af200c46b5803f03ae00b46e485d100b600ac6ce86671d2e013c7478d151b5a34c40518b5f052201a42a08f0e806f00b46e480331af2174402d802b1b3a169433185fb25121ebc3d68d311cd63ebc6d68dbb1d5a00043e3883e8067016c025802d1b9200ac6ce8c1300ce00cc2e485cf1b5a12146e18053006e373c6448d6b04a22f2c2e28236806f00b46e4804b0066173c6d684851b86172c6e8802d1b921af41014033805a3724153802b1b3a016c0168dc9223a00b46e4802b1b3a00cc01b80391a2a350c6b5825120762d6c6e98dcf009a190202dc05f00b633da02fc02d0496372202dc02d1b9201d402d8dcf00be35e4113802d1b92304c60a8b5b0b8200fc8288d1503fe0a3c14482491b1a162c19480e320d60ab4698405f805a08cc6e4405b844e00b46e4802b1b3a092c119823f049233dc6bc8d6b1b1a013468a80e30f5234c46f08dd0809b304c60a828d044637446dd802d1b9200ac3088d9c8097012c67b802b1b3a00b46e486010f5e00ac6ce804b19ee00b46e485a504963dd40738dd11a6212a40268dac809700ac6ce802d1b92169402d8dad00be) (q (ReplayFast.packedGroup 6 0x14fe138914b01ba2f2416c82d5145d0cee26e8731130a0cec1f28adc8a731b446f2448d87d22772049c48d09b9001604980048a17024c38144fd81261bea26ec91709ba13f457944838c9e15cc11f84830cf113f6209850b130a0cd437684fd0006155c2b98a6f2212186c65b8ed1093913f637686330cee19ec2ee86330ae613f424e842f09ae13545d8450b930a142c27d451d8be61b22285cb0f066a3f5400183f309fa29bc899877d06f202742558cd909ff02fc0aa44fd9cb62b1227dcaa5059a2c3a27bc3cf20b10ca630d80270b6a0f4440982711ce6316431182570bc642e402986d1065113c6169894a89bf0fec0d4863307ae09c47c0900f20ee317c05f809b22661ef226ecaf3082613467d281a71f6a000c2ab8f711d51129e1ec803888fb152c6f34413882611f4253914b0919131e25e8b0e894f11f41f5c2d9161d0d961b28a30864f0fac193447d88fa2bca24cc0d12381123e0608ea0891b0b24552448995b61aac243d1d1005511f6209847d1616088448889810a9608948ef8ac088fb11f40e5841282a739846498ef9016e054c148447d9622104c48b82210a8e2a944c2851f08fa15b425c847f866a2c0223ece5b158a0f343d0872d0fae3fbc5c886d914de02ac30d916108d70b1c518441388d60b64587841308be11ac23784718c9e1bcc84e446f85a229ba235c41315e5118e2c480e381c603c491d445f954a0b24579445785a248f2209c4131619105611291ed1581104e20989dd122e105458844438ee6258a21dce470f41104e48b89dd16222a942098644882b154420a8a3100fa10ec56e812f1d3e0d5439c87250a3e060221dc54708061e843eb877308322b1220ac5470a3e49fc2018add0f420dcc3eb87730efa2b12209ce030f3e100a208c41114860b3c4ff441185860b1c4f84039837637dc02183f90072028c70f4233a16608cc72b440f81660942203c3f106e62f9a1cace350c763a342514393851a08b21c6c69707b61f0408f822c85370f5c0f682e105350e2e0f6913886770da42cd42a786d2006a141c6310abe1b3c0d490db1c690a063b4879f0faa0ffc1d686c1247d08de31d8e35018206fc26d84a2834731945a6413b84e21d02089c113236903962b0915a812703940d4813b0d9e024c450855d1d05024e153813b01260a0444983bf046e15240d184150826144c9328fc905061eac1c9836906a61dc422b8800854f04ec36780e503523bec21d413b850204ec37988b501ca06a420882a71df6000c21e8ca081cb03944164281850203944168c5d114210ec04982370a92068c20a841108260a9c45a87cd0a26499419d8fc90f3e0dd4203878b17c21ae427842a7914210ec04982370a92068c20a84130d9a144c7e44281846e024c14088b5054e143c40085150a3a228444d84bf235218548da42a7846e024c2a4841508260a0445a86cd03463f24072882d087606a477d833500050a06140880101ca20b40d486cf1df6024c11b854903461054209843b114215a47e48c4b0f3e1e841c9838d072a21b43ae872d03661a5c2bb80ff054d0a06140823681cb039411b8551012615240d18415082622d436683cd0a721d9439987dd049f46140da40e5846e1544049854901ca0e2c127856907260e343cf87a120ba380c39681b301fe103c29388011bce3a7c0b5886d10fa0a0c34b8baf1125103e04982370a920e2c5fe824e87170e2c07282370aa2146c44d845f01261e6c43683c5046e15240d1840f082a104c0d9872b0e5a1e543b58393190e2eec90384db242a224a1c5c44307d203941c5850f046e154428f851b1002226c3f1886d06ba1d1c2ad8462888703941c582370aa2146c2214463825a10f48394443812608dc2a4889311361ba445784430ad61e8439681b308bf03fc8954443897a08da1c5c23701260f1428f88010fc621b2072c093046e1524072838b049e04ec207841117fa2fa423e8bf0871708dc28f85130fe9039611b855101261524221838b11060efc1f4845f07fe49143b4876f1c061d9c0e280e50ad5117e1a9835d10ee4574432438b888608dc2a885130716024c2a4824f07260e3493287ab0ee2115e449887d240e115a221c2370aa22284289838b088621f222bd15d10d9110e1ea828a888318cc875443b846e153c4504421861237ea20cc36d0ef9105e293842c812704ec04988a685e30fd42ae82f10df910360469197010e008a049c0931031102e25f87b5236a08cc75040898112395c1ccc0b7017a008a0a3c4471725024e0a38093050237e445a42818a3e20020a3c093028e147c140851b0a261fc489587f4850340842a386cd0a1e105420987eb0a36144c3b987f10fea1f5414087e5034a2c4a17ac5510a8e0fa430c41478126429c44981b90772046c2a386cd0a1e10542098147034a15441f482f50f2a04b43b489990335051e0dc83990816051c416440b8a2622821d4c43f00e90a062ae84bf022604941d08f550102008c22182808743157425f81a71c120ea42a242059df61b4400190eb00ea149421490d4838f149478e4093840a206404981c70bca22d2178c2331d31081604988a0838f228411b81c7105a1574178820511250bc6178902110d90bc62a385810afe15f434585df06ba1dcc12386a305b21f6c3ee87970e0e1d9c3d886cb0ada0b5425c85fa849f) (ReplayFast.packedGroup 6 0x268a258c9f906ca265a20bd18b18ba02721d3cef901750e8677e806b0e1d020618e83d101020e9a183c68b226109ae26286a884c749fc547406580ca01a483942418ab6105a10fc55b1726141c22286a503b1054613582630b763762040c081063a149400184bf06fe156c938815123023ad42a2415186fe3a94255803b1d6e025a06ac49b1b25020625f831d08020dcc1bf8151010203543da4151863a087c1208401060e12fc18e837306fe18cc90e84a102a23bf48a68146860f12fc374840106f20dfc2558633243a025c009806500d23bc4284830709c1087e25f831d08020dcc1bf821f0102035421e8f1d1e7212c210fc003043e12fc18e837306fe156c938914d23022e4c66c84a916c5087e25f831d06fe3a9425580bf012e01940348b9282a3156c74c8151023d02061e8855d0dfa3a640a88081008f1bf466c80a303d2011c24940818122096c10f808101460a4a120c31d07a20de41bf8c411df20e846fb8241097e0c741b9837f028e01ac5c084aa81ab453406a45c38da2131c62f403f84e2280404c803f22fd110e77e806b0885170644280028b7f147c48545b387ae389a2d8c57702a916be090912a855f15848aa86f881a710f40b082af01a516b604e81608b570f944e445a386a625b22cdc92f0c8a257a2c8c3e510c5118e2a484628b17151c2a489768b1310c405f84a4863b0c74205c525097e102c06a431d8b12156c18e863107be1b94349868d03b205bc22284ac863b158400186f32415034e21e855b063a020406984ae8b133f4c906442d8a4e156c001842c8aff000c905457d8afa15fc2298bac8aff36942368cec8afb36446cb846119d515de0d5915889f70d4c12344f185920b6447a44df887a12b226dc1ed1bf503de1ee80f6898f18e43148052891b2af48578afc85eb1f543ee8e030ece0bd2244c3bb246d05060a58140817702d405d447f8c6238da237c2e7014111ae862882b0c621bda10fc3a5110e087a068c55d07f6382474c815101a1117e84d81550d75110e22385088283050401144158282042c0cd43a187420f7406c80f6872703ec912803681f703ec01b835f0dd20e4a07dc35f006e1bac07d844304e239042448225082903ee1af8037088603ec67d845784e2390420ac373246903ee221827106be39041f980370dd20fac1ea80fb0c76261a07dc2710d9e10540d480fb076d110e1af80370dd213ea20ad153130a152431d8e3701561054263856a882b15243d0872d036a0f1456240fb9c6a40fc07d81cc87d700dc1af87cd0e620e4e58782d314dd03860708d3486bf00dc1af908d07d50d1e096820f068d0d7e1af8b0c82eb19fc0ba435f87d62bcc20a8393006e18bc1af84a087270e4c57983eb22962a941608a6e882b0fac01b862f093a00dc1f5862f1056104626d90b287270fac01b862f15e60f7c398845f1c6e0d7c1c5ce350caa17141ef862f1c6e011413881a909be0fec80a80a118361a0404d87ff00a50d7e05589850b12277205dc0bb0045044e261811286970f840d386cf07250c0e60890de81c701f41af8180812702fc1ca40379622024c01b80e308de0c0c72a837f14de0b3c5184303812600dc071846f06060fcc221837f17ce15dc1a5430388220e2c1bf8e5483bb0fdc84b40e3806e024c07183d103ba0fcc8558303161e0b5c51841dd806e024c07184fb0dda414c23540e388be0fac22b8af305aa168c4c28a31091a193c918859b06a62b7201bc09301c6077401b83f308fe29ac1678a2d06fe2f9c20a898088ff024c07181dd006e429c2c884b908fe2612221c44313e20b4c517444385ae0b3c5364037806e29ac1618aa0806f429c01b841107ea37fc221857f12ad110e1618a6e87170e2c55182d314850e2e16682c314d90d2e278898283bb2c341a580e301260e2c84f81cb0b16427c1e88443097a03c44c181dd15850e2e1a580e3012611ac2d589dd154a2614322857d07161cda2d5c59f08d711ac552434b8126429c071c5a30b56038c57982d1129626ac2d78a6a81c7168c2d585ad15e60b6416a80e31612260451689db044a193c91883e915822b6c1a5859a81c7151c24689dd0d06038c5c889848b5b16b41648957154226dc2d7c54b08c516b65778a9312e627342a385510c8a1cdc701872d0f3e2e44078856a8b57115c237c46f15e5115e22b815b07d70fac57945a38b46452c22f453f821637da22bc09308ae14fc1648e79148514fe22b853f0125168e0e585a315260b6455145a385920b3457845a1878a06d22cfc3d11c7d164e1cc8e608aef38f42bb45918a8e072c8a9856b0f421cb44c28fef14dd162e13883d10c66090c14a80bf0c9e16067c48cab18b1110e2a384431c8e1e842b5856d0aa2146c2c044438a8e249c73884428aff290c8f68a7c806f00dc4db8a430aa2429c4ab910921b2186c28d90eb153500de2a3857f22a600dc25c85810c8a1cdc537872d21bd160619a89d68aff429c2a3894b124e0f2c1f780cb0c8a441439b851b0fae0a3c4bd457d8a8e277456287350c8915e63968e008aef29bc8f68ac4806f15ac86b879f006e26aa2aac4b921ad15062fa83610d9514fe73c8a5a86cb154438686448653193c33b83290cf1024e588891709ba024c237433b883a11ea049c4dd01260cec29f83650c9e0faa1b2c48d0e6248c44c283650b35))) (q (q (ReplayFast.packedGroup 6 0x121a2fac51f0a26230a2f7c513121a0cd448a45eb94de1a8452b45e985820b2c53b429d8c760a722f3c33511c1141e164850715051796632857e8a0f0b2428385e507fa158431d82830539141e16485e5064a141c800895e8a0f144c1eb8b710f421eac3b882d502ba2ac45038a8f03da141a2f2c2d11495024e36780928bbf144c1af45db8abe06a4141817587b645448d3919502c205d42eac03b1e1d17362b085cb87b61a5c8ec879a8b931bcc6f5411fa4ca00da088d0d30222047c3da80030b31171e4c88223119117162b0890d0a62371228ec99121be29ea28bc0950f41011e2938046890f10bc24e40fd873603f222fc00b000e05920acc0070255051e0ac84d9028d0e961d283ab06ee0cf2173c68d04d5085e1bb82171f19043e173810f1fe10c0634b91a8853b0f6c37141f78a2e14720ebc6ab090e2b7a0eac369053901261f09093009104761709046821b043408e802283a7074c0ea876081f307dc01140bb8176075c48340bb85960b1446f40a19c8209c41f980a11cae43bc85980f90602117c05d45c3848a12ca156c67d055916f61e685e68b770ce41f545b187be1b948ab91dc80670f7c31b803288df09c41fb846e8b570d9c46d44f189e223ba2cac0f5000915e61a785791bcd16162bd853524fd160635087c88aff151c84a457b87da1a8460741798be219c40bc4579820a4672274c64f09d101561fc83dd035209c402a455d8a9e1aca283c2e10a0d14a61f382ea864f04cc35083268a1701f484545078fae1cb469344df84ee094a26ec26905d50c4e1d5839d0625080e367917104050946383912480ab015429c862d0166026c8be405584e20fe41ee81a71c6e0a5462f80b500aa0edc15980d704a106060988180896b04cc1aa44b186722722149c6890525125e6a7813302622722249c3a3187905b61f7870482d70efc2a4855107d205b42b4801b02d641721aac07d06aa0602240c4031cca13aa23fc8a30ad9110e77c84e884271934109425387ee3b920bcc253105505ce02c805482db0efc0bc816d165a1cac0b9863c82f337d41df816d02f22cb21c2c38506ae363a1e3c68b078d10d609783590c0510b625e8bd309d5109604a895e8847147c46944178a36147c46742a3854634a2207c51f0a3623c2202c3631799100616181e3859a29e20b5c16b0969071e32381e283630d6c0d84031897600c20b6c54902d9029e05381c68133165404c43a787ba0e9a194c6ed06510fd636a84dc80c3176c030427f87e209fa1d0c6d1105d0e4e1f485aa87070f7c23f432580420e4a18ec48108490c3e1388bc885d30fdc18742a787d21d1a149c359084500d601a874284070f5c101426b87be18c4372426987ce0fa44de42238a8e088a121c51f06d20fa4118c5470782006a111c3c10a3e0a9a100c549077e006a0f1c64b03c507e6285878483cf1bcc6de41e380be19b441541d7858223920e3c1c7152e0b4c51f41c7859a0b0c52f40d383f22a62053c2d905920b4452340a381da33a2024c201009201145da40998b0a088a02ac27100a902563eb907d0af101e625f81c680430c740109075012a008418e83d1013247240518063231e01e44828b8f23f9028e3da8095013210b404e4099804248a204ac31d012a0084829409581320c741e880211c5e089c04a844d110a10f47e691c9229a028c31986050cf5028e2ca8e45005635ec6a987a71b5d02663da8095804215fa040c26b0a1101e60538efd0525008618e83d1004209c403c909f0102090c31980bf052a1604010864f0103158418e802100f2020484f827107a21bbc3679235064a023e2ad85b080ab086402a81e7076d020673986bb0bd2170c1204079863a00842b08e4100da317c77d806d1cba02fc1e88271052a09e41f981ab03ce0bcc0aa864f0ca61aec37781d7213501b631987c480ab0ba410d840e808f01e40d0402180da020418e83d1080a008402380630462347404a920524aa0a5c1fa86710a4a034a023c31d00420204202806d07a215843f78cd907ea0e82010c081080a01b418e856100420154031843d0ab60f4462e808f0a523b6477e8905095a0a4c8408b7306f638f428483a3102a011c1894055880a00840318081063a0f442b08d1d012a481492a803d052e0a4c1fa83ab062e011e36e86ee804302042028417063a01b4226843d018a3364051809900aa00842928cd90926011c22185b90fa5026621e8529092e0264249405599b2139c02a84bd1406236439880bf0a3e24f40f48549138a268202accd904fa2fd46d08cef1ae6015421a857b0f6e1dfc166831b1cc623641ac807b1b0210041c1826905da078a20bc55b0a0d078e0f18d64880b1ed403642318ab60f4462e84df0cda241204cc5b91d862212036c31d010201b43748099097a12e43fc82c715390266040831d00da1ba4306855b0132105c1188507004233646778db314563bf4230806f1b4108c618e806d0102026420b83d119b20fd417885bc80db026418e83d10102158420b86ef0fde0fd466c8efd00da495411884b90ab628ac01086710cde47fc5b182968463158418e80810132105c37787ef07a2336467783f509623bf4118806d1ae50fd61fa8c5d21ca0e0c2024507963637842564099810212ac2ad8ea500763adc04c44b1a4b2076c2b587a10fae12c48578a0506ca) (ReplayFast.packedGroup 6 0x24bc7ea89b2890327844d88615125910962ad80210c02104e9368cb6876b1bbc906424f89d6268a04ac3cd0aa2441482e85691cce10b200fc3d707821e843d5801f012908061008349049d0eb62ad8601076a0902181c5470a9224b2144c28905960b044d7428993a20b144d442878c260d7a140c02d1505093e1eb8517075900b60168289049e0a0485383250a8e49943d0837b079e1092140c00d005a0a2412789bd06f60f3c36a90a70502250c14385130a360c0c01b4287879a04842a885470ad21e7c3d08e030fae30f436b82e10d122ef41434281937a1b5414084130a1e144c01b84bf0242388471244138aa24362140d0a7137a15442a386d5050249942b480370b5e2552140d0a70f3e380c2cd42638a2600da127c00d051226f412782630a1e144c28d802d0a8e04841af8bdf0825098e14483c10aa20fa41408e031be607142a381a50d9a00b40b385690f421cb43e1842d1c2a257a127c02d049e146c131424f801a00b414489bd0aa2151c2b487a10e5a1f5c70a824f12a510b602b85950365104e25f81210b5e1384542868909f50c0e2d78a4084c7098c2d78a90851300b41448ab0860303ec3cd42898fc645742fe42878aa24364521901b1479098e2898a92845f04e42bd402d9506003401688f9137a098c144851f045d098e14389bd136a0c0420187a10fae098c170836d0a8e292c88f925e84c70c0428f854704c50c063e68ab08513008467d85fc850f120414383cf0512008419285e50a9e0c0418188f5117a23dc25e8b710aca1e7c3d086891c061cb480d90fd11da03fc5b5430386020a1c24082890042179419283cf02620c0c1f882e106da37fc2d487a10f461c942098c3d0a1624ca209c50b14090c0e207813102be2a2c25e8d4c86030a1c2408289004212d44654289879e0a242a884130a3e0c0c2a3840324fe1e8418082e106da30f42164481850e4004144855114962abc0268ab0882723d446e804d11ed103e098851f0b090cbe0d3861286032a3451e848115150a264dd88cb1372176c4d34287937a40848aa822f081e0c042f2422f8aa2163a0f3c51f0a8e121c1d6402d801a00b40f38633004208bc87585c4845f1584006802d0de649bc0f3c1e70a1e103c209835f03d710a48d490d50d2201d424e41e78b9a158481081e70de6371460b86130a623a8489e80eb1a65079e2b085cd03cd029e277802a805b15840069173014e0c941eb802104fa455437c85c5182e13c42148d9f03d635b40f689950262354c0af82e1050e00b41db8d7b07c60cbc3828d8f045e076a143c289050e1292209c4e70bc90036006850708262a6462e84c39c1e17f2209c00d1506130c209800d0c2110b6216895c8c2323e431185e50c221cc425ac5e50b521e8c39287a1064a0f3c2b091550dde2edc4af84b505c20db461e8ab0896b2a3c25a8a068c23188c81085a90f421cb44af90df149516a62b684bd12b61994551442d92b610b44a14303955a2924181895c88270034261841311d61f345408547044225443088a7d066e1572209c7cd156223e42a385610f9a188c20990210aba1e842d4863312be3e5c1b685fc8b5314542a7858f92be436452544c3801a141c54c41e38b1e47aa022c6ab00b62ada006c1e309860e447078007001a0dfc0468cd9008a45da006c00d058e2842261c00d0a0e2af20f1c00d0a0e078c2d48731064a23f455e89670f9a199419b8aca860712f418141e3801a078c26145db8a3e10b20f1c00d0a0e176c0f187cd1579078e47e81a90ac2294456589670a3e442486c861b0a9a153c0f184128bb7141c0068221157916a61668ac889870b341618a4e866f165c3d0428d83520a320bac547097a09242b5861b0f420cdc251411183ea4972069c51315cd003600685071b12034c1668afa81a7034c08883250a9249943d08175058e28920bac3d7035e0df404a85db15f904466c48e1512f100360ba85070b5204443e6800d098516a62e681118b52242c2d489790ac21bcc2df811115fa18b457d8547006e15743d087d70a8e06a42af89b514c60f2c36c861b02de19cc8759079048a12b2316c42d2002298a2f3c16f095916a62d481a90bce4084161894e8bcf008431982f18abe179a0ddcfa505e206ea314c55f074205bc4bf83a9895a0ea487545a98ac21bbc74884c3859a263a1c6c7d70e5a0f345c890fd0db202ac07f861b0b51078e77d816f094212748b68e5e82eb141c0ba8623071a130c3cd80fb16e21e8439690df0d2e38d40f144c38c460e342618036849f0f3412744c38a922dc43d0872d0fae1e8c39290df059a247c57d8a7916320f345c890fd0dae1b6405580ff0d12186c5d7927b15c612d451c438d871a00dc28a861912410e362af81a90d9e1514261850f0719188e0d486128c2b12f459b90de8c273bec2c4c40b000505d60d785db0a9218440ba80370c260f342c48b710f421cb43eb824e8c27157c0d48a7b0c66179e0b790eb096612b412286748b13145428885e70c66157c0d4816f066a162430984b282eb157c0d781a904fa05d401b86150792152430c8b710f421cb43eb918524b5186628a8511066a243a30ac54f1242145486c461380060a32308c55f0352180677d816f0b8117f6355802b151e1a8455245e58a3e144c47944878f421cb43eb85e482df192c1d0816f00ea)) (q (ReplayFast.packedGroup 6 0x24d2093c50f03961df408a812702c21e6a093c0150ac21bcc67c8d8f06ae049c0cb812d025208d41268d7b058a372a094c1db20ba0fb450e41278242005208ac77d002a457408a411d835a137a08ac015023a0b841fb850f039615843798cf91b1e0484293852f024e065c8a990a51b3e04b46d7845512fa15a43cf8e03022a08d41268d7b1b96086c8df860a8017359c11c807102ca3d440059010824f13541d54115933a37cc50f40cf8a8e147200ac01505da007c2b080cf22e604541558c17024e080c3794127855e005208ac015064a014c0b840cf802a0c9402982ed003e10640b84053802a0f5c176801f04e209fc2b080530c660c9401084db0b6638dc6fd8c5f22aa033c3798c1704a604a41c240cf9f0209c41f9877d083244cc182830905fe1aac17985430d0e026a029c01507ae0bb400f827104fe158402986ef20ea033c192802122e604a460b8252819f1584176801f04fe005402986ef20ea0f5c13883250a9e45cc60b825313aa27941c9822280a709c414e8e350c7610843be4015822a014c00a8561019e408409385ef0be9049e08a850f002a07ac2644115822a158400a80cf00a6049c176902104f6248448587fd11920fa404a4127822a158400a80cf00a60bb40b581331242151c150812720ba04dc1f5416b82d6151c490416b86da0b841e785510ad21e843eb892111d2497c61e86891dfe2322099c561019e04cc197827a8267158406782ed065e049e2a885690f421cb4150905d220a015c093813512421ff400288c8824f1fb44808095117d0456029827f11a5033e3e685ca80a7033c2a8811504864084067811508061e843eb872d00a6151c53181a312f104568108115019e0fa40b5855100a615842e585c6822b158402985cb15f9033e810827f00a6033c00a81150daa158449789b30de6079c60b854d0c02454a08ac27f13a9033e029827f0ac2172c4f240538a3e33ec0da8547019e15442b487a10fae1e7c7018053034e0054176801f04fe158431081270c260fac0af87051cda04541c480c507321b6436b861b0d1243ac29884e109ca1304217809b0439033e67d805304fe27244d98359065e1aac1f5815f02661a841678d5706f22692029c51f19f606d402985510a8e15a43d0927f0b2e25ba029c51f036a151c13f805322a6033c2b44053802a0bb400f83cf0d6a1df482c80530b59082e49790cb136506d600a830b041633ec0d387cd036a0ade30983ea841733ec18580150f9a26442a482b70a3e082a15bc7cd05da007c35a851f06aa152414282b712d90d562a8927f21b225b2185c0150f9a09fc4f242b7825e18248dc835485430fb448141b392d206cc529423d82e2245a105ca5524fe239a029d1a9061644aa00ac0530f36305c00a851303e7184c01b401580a648342e284291b3e11343cd902104fe0bb400f84f7047a089c00a8d6d03e60a841fb8ea121d63c3c10542a1806e454c0b8812913aa12041c98369046108f61768053241a17142148d9f089a408475090eb234a2d6c67c8d6d047a0052094c15f0ff605c2029c0530ac20a843778cfb094a03ec28a817080a7158437791570c4a0a841e7926b0d2e09fc176801f19f60ed407d86ab02be48ac08a82b700a614c42148177087e41ec25681550a7604a21dac561094a1bba190c61b004e184a047c08f0f69093e4d0824f13250ade24b8170843b415c15b821d064104a609484e2875731ec26b8314859747a43d042c580e23a2a105c5d7235905c627386ab1dee00aa088c21307b2044415982b90c92082c34c81708543172c37941118756044419041b3879215240d9428986de4822040c0810a0909fe17681cb003d029630c88c8803f007c67d80a484f7151c2a488c6814b02941808281001a408446988c90a92144c1f7905d026f04e448140bba03604e4701879f20c2499429a85630af50296180801f0502003428a83cf09ce158405d816d0a8e152409b83f106da0ed483f869717661bbc4c89001014904de09b80ba836b103c5724137a04205b42a4840f12dd039625e8ae0814b0db417083cf034e188409390d31dfe02dc7e3805904fe185c052827b0b1a3da4266880f102e19d205dc0bb0f9a4084181855d13ca033e3d08597125d02ee67d84e70ac2057c35589e301761bbc4e481330d42356a05dd155058a26ca00fc2810602007c05d800d11a6033c2e68920819f0f042a386cd034a0f9c2a785130c3a499411890d120ba1a243d0834906ce0b0415080cf026e1cb43e186ff000a0b7477f88bb1b8222e205dc90b003f007c1808281001a453c16480bb02da40842c540bb93a6151c2ae87a12042020e2cb8924803f0c042a784e70502003405d80e5003e020c1f390210596231448e89130401020e46689070f7e242200fc51501061cc400f816d02d6302c2a38e03131a1e7c281401f87ce0c0c2ae82cb1256007c4f040838a2a1cc42c5816d0aba274c49289d10f421e941e6872d0fae1e240d981b50db21b5c07f80ab0c361a2493d84a31336107421489cb096e020c2fb847a81770c04140800d01ca0a2405d44258a924992144d0210512151c2f4858a851305b414443b581fe0fbc2a784e702da04c429a8603181e0d2434e874d20b63a22180c3b5060200da1dac425076912d603a84a0876b15841da84a5a2ae49b48c3448793c6) (ReplayFast.packedGroup 6 0x50a043c3fb05223a64085853f0a7603f2041c3772179014628983510b0100a611d892e80371d5453c40058052021c1768005001a014400d8303060200b493287a10582025404189d2812b0bb4002800d003624bc176801506f60f3c0028301001a014400d830324ca1e8471e849313c9021e1768005001a006c4d9405185da0014006801b002a457418084e70961006e1808513003500a670a80148037005470a80290a92151c00d899080530bb400290a30059006e18080290a26006a014c2ed002a3854043915d000a00b418084e70a9200a416080bb128d006e17680151c2a021c8ae8005005a0fbc180854f09ce059c882856920ba03343cf87a10272380c3968051058225a40d9925b0162006a028c0151c2a45740288946810f00542b08ea306f630c41d1831e80ef12f44c7405982d6295a028c2ed000a0c0401683ef0a92417409c8a56800b00141688050800b001400a81cb213e275202bd0a7125d0146002807680171cb4005402992d202ec4b9401b838a070c02b80f502121c6427e887102722202005ce030d9a06940e281d3085900160b280150242002c04a800500b2033c1f5801b24ca151c8308513024e08ac25c8ad68037006c1f48005019e0fac00a81210016016404a837d02ca15443cf87a11c061f5c80d81c5018a1aac9158111074638ec344923f05a2295200dc005019e0fac00a81210016016485381650036007429a854715a200a4117401da4ca0faa00dc005019e0fac00a812100160164853879f1c06406c5694005812a002c0b28005010e380c00d8037003a0b44028401b800a05940058095010e380c3b49251002a006c05385470a92168a053c0150016059404a8005010e0484701879f05a215440698568810f00542b783e907fa0df42a881210ac237cc07281c5025a03140cd81970426149c043844b006e1bcc35580a71b5d00160b2924102ca033c01b800524c9033e00a80950c9e17041204005800a002c0b28551002a1e7c3d08e030e5a1f5c08c80372036039406785132495033e0b280cf023d03961be80e4823f00540b283cf0a3a497c344906f21be25ba08cc7a10e5a00140b280cf097e005429387a10fae1cb40b281210a3a388492f400582ca0144002811f02ca01442a880050ad2005409080d38a3644ac5344005801600541be81650aa21e7c7018005006e034c072c2e107ee083c8cb86df067a464c011812d04ee1d6c0e040d3a036295a002c16500160bb400a8167003629ec52b87a10e5a1e7c701855107da070c0e2884d129e015c09a8004812b002c0b28551002a048404a80590232048c09983bd01a60fac932854701ca04e41a982a681cb0394830413382ca002c04a80150242016408c80d307d649942a380bb14a9048e00a90a701a60fac93285130a8e049c56841198f3e0464168879f0232005404a90a702ca0582069c0d30029046670180150242002c04a805902e2034c1f5901b05b22b8a069c37d0a4e046202cc3d906fa048c02c8fc6812b0054005837d02ca15442b08133012a0ff48b98241006e034c17083f7041e0ba419e869d025a37cc39c851324ca1e3c8e14095826605942a8809481a749942a38549017625b204ac00b002a158404a858b22e615bc2b4824101a504ce00a800b06fa05942a881210f3e1e84701813307d237cc0e2812d033603142938289006e406c0bb8a5682671e843eb816502e2025409941778fae1cb486f896d09d62b8a0b8c09514c5059634b80150242002c1be83191862446c18983a305ca0b8c0fa816482d72b8c11d896e82cb05dc0aa82b882470df41ec82e1232e047436f8123004504de16c8a788233401c08c83d921a606f405b8399028204da0b0c7a10fae04ca09bc087033904ce57d84eb15f9006e1fb801a8253156c257843d15d9006e10787ca80170054005801b0d9e0f6c094812122ae1a5c8288315248e0c5c0ca83a305c613948bc804102a904a61708371025100a628983ea80370054090801b001604cc1e7837b03fa0ebc0144133802a15848b9802880a3151c2a4894c8037408400d800b0396014404ad09f002901de0e589b280a3005409080770b1604cc2a880510ad21e843d287d70f1202541e590d924be1b6449b86890c36417c2138971094617e425c833a812b15442b487a10fae0bb400a81671082252404a8e1307da1a249258371071904ce4d4892521924362094c10d03f901464bb90d914c1006e810801a8053144c014401b80360ff42b09173002a09042ef401b87fa15848b98015003600a612080368037153c00d846305aa0b44498401b83960c0c2b480290f41002e00d801500160dec00a856122e60902014c72d0415006e00a800b06f6072c1af80290a26005485a837b06be153c1b8834900a2006c16a81272495006e2a7801b030d01461bd923880530bb400a800b06f60d7c1b8829f0ac21bcc3558cf90056144c0b38dc50fa2064c6a98d4501ea014427780291b5e3d7c6bd83230bb21c74106412787da04e4117853520b9006e2a7828507d2417400d8139077a27aa08ac6e923c5043617086df023a0432005c0151c22072c00a811500161f8c09091570d2e065c18a845f2141002e00a8e15022a049c28781cb002a0484293852f032e00dc306800b0a9e076c2b4879f0f42380c3eb824f2036286c50c89eb0f32)))) (q (q (q (ReplayFast.packedGroup 6 0x5161b98d8081f3144c1ea8281003603e431d8e3512be43ac34485a1153e150405585f3140e1b1434e829904ea085c02f4143835a037a09fc59907d504f63228e030f3e04f4564813f0a92263c09a891f0e022c142478400827f191439b872d21460d9425c8b0508163a8458780ab0a2a168448f8135131d04f63228e030f3e1d5425e854920c20c9400d811d0273069c15b411d91922614380840b12fd03f616c8a9881f30a0407e90a71531034e1eb8371023a034c1708fc70dbe03e209bc645097a380c3cf90608183151c2a783bb06b614542ae81bf018208c43d080ff071e1d5c3eb82f70db2077c29b41358e62006a099c72d0b4202ac014412985520c9200ec5470039049e03f8d2b0be611e40fb4123855200da08fc515030104662a78916822b3c5c0fd81b6822743ac4bf411192f2106c497410d85522482005c00b0ed5042e2b085668207270c081854f0601041e1bd913e820727544f289c304d2080207ec26924cd03a631885b081c3158463440d386e2043202bc55f00ad03362af828c81630f4c0dd40ad87aa0452053c55123dd02560d5846e80b30a0453f405382ce014a00fc2ed003d00b6176802c80af43bc1a540298d9e0e5200ec54f1051006e00e801b006e1624120401d80521b3c1208a6f0037006c02b85490052001493287a10e5a294453488110b41006e00d844d000600a41208a6e8037015c00e80290a7a1e8405884b70052006c02b8549014d006e02b853d0f42007401480b1003a0f5493587cd00ae14f43d287090f121e84396879f1c0614442a7844d0a92429c0418029000a12dc4d9901b0be6294400d809500b246bc2d08103021e041c05580ad0762033430d84a30dca09e420e843109aa017c018847708f6055410d81d101c103361ba866905ae18fc4fb840d21f2393c12540b194f21f342cb8a7a814f001407e8a5080af00a400e90a7129d00a6014805707921524058801d000a029c3e690eb0c56034c07f80cd0111034e297905f236a130434d40a78052015c2a480b10aa2102c75080ab24b61cb43d0823b24ca2c3a02bc0b100ae029c1e58547051e1f743b386d524ca042a026c551009902c6014855101a603a405890d881d300a42a8855501a70074853800500ae029c36a80d312c20aa408540d3814e151c36a80570052154400e90a7000a04443d087d70ee6259a053c057003a429c053899120aa0072053c01d214e029c167893e814f044c02bc01d214e0b4c4c740298052034c053801d214e020c181805701d21dcc3ee870b21bd03a6069808313c903361d68262814f00748538083000a029a014c08313b20014041801d214e270c01480e902320c0c06689e48233007482a8028819b1dcc06687dc82271f3400e40cd803a429c04183030e161d9c06681118ad21444085c3ad006d03a628d801d214e020c0698303000a270c4f289a50d161dcc2fc83611aa9034e00e87cd0053007485380830052121c4f240298106278c00e86cf010600a412091528053429c01440578106015c00e40cd8a66082a053c923066a270204ac01b149502262a882cb0ad1012e1e181e1014d007600e808914c5007604a81a70c26001404a808901a6012c066835f0e2e08ac5758547003903363d087d70919012e04a808901a60334115804b15d9033604180950112034c06690c90f3e380c77681a71532184c5e8835f01762b4c08d810f176a0e6405b82cf029228941bb840d21c1034e04482d315f5033604189d501130254168808301a626cc0448137045603a402580cc8113025416880d3011208ac0258a6881d300140258a4c81131b54041809505a2034c4d983e90aa2158437b909102160d7c16480e90ed2380c6f981c5203604b404440e9800a499c16c8a4e81a70b4404187ab0ee226cc1f480d28113144c06285610a0615b425c80e9022208ac297811316321bdc0448cfc82232c1454f8b0715b2469c8e0810f073243bc1f083330432044437b81c7232a3da415e411187c2424431281ce8217046c743849b1769029e1a69232812b042c08880950232483c1d680a7066a2bf2085c09515f6047c04a81230aa20b4c53084bd0215048e041809513a9047e08c809501061b3c08f8a5f13a21544120889915e1047e04a82d314c5042e9428a62812b042c231809481a7499c069410f827e043a04ac111018a001404a855107d20714701876905a2499c4a241118222298c04181112192046486c90d7097204a42ef411992f2044607284630217020c084c2d113650396168894e814f2bf457680a715e5034e0028a50819b1ecc53340b18006144c1208b00812b24bc041c0830352184c01b835f01f60f547dd408382d2025405880d3010612e406681090f9a0aa407241098212039431790eb14d1042619a8a5922960b2452040e58352033c533408381a61524058809501061f3407280fd8a9e20a453d40e5819a0252041c0d30a92153c2b587ab0ee202c40028a51012a139c531815d05aa0b249338a5713ee292c1f1814515ea083c04183a50d0a1a9c32682b481a7253c058c09501621f342a780051132259c4c880511c1e25ba058c095016212e42a78899035218a2067c55f074205bc1d440cda2960032058c54f21ae0b444bc40a7866e14f204ac169012a153c7078058812b0c6c2738338810f045c043813d0932) (ReplayFast.packedGroup 6 0x1f3401884b9160e0034327842b07a6110a018c7cd00622b9406689e5016216ea018c07b034e147c2b6879f0f46380c392803100f61f34006851f016627940988e6d0a1603148638a3a8097016c57e862f009612e48758aec809701ec02d8afd06c6059c2df83e1232a1a24006815b14c60f0c029804917a215b43d087a30eae1c1c0bc808f15a60e0416f804b05f6289407f826504da43b45da82112331023e03d816700b62bf42df836307c24654344856d0f461c1c363869d001a056c531800d07ee15b43d187250f421d5c1e1807b216603fc16782fb02fe289416e834680b70034054805b097a12e458c81cb160a1b3c21589e3011e0fac05d8ae3046e29e420382cf1471016e05e805b0191033616f807b069e182439b8e030eae1e7c380856d160e1454214832507d643a453d91a901fe0f0c43740c987a60384006405b834e0adc27386ab0192016c57140c9801a04ec27382d30d5617ac01540bd817a2c6439882d314f502f609c807b0a2a15b43d187250f3e380c00680c906c602cc4f180bd1cd90326006813b019202cc16989b2819301ec28a856d0f461c943cf8e031cda0d8c05ec0e7023d02a657d84bd015102ce1e981528153158421c40838396003203dc135034e020c00a807b11f9020e09a800d027623a404180a585a2242a041c135001a04ec47487cd05a6247a03ac3dd034e01d2016c27107ee14e404d802c80eb02a4327802d84e20fdc29c8e51043605cc05982948053156c7c980db0191007e318826b04e248c48ee401d864a006a006c01d0352003400f80290f9a07ca014c0a5003f00b40b38029003e038a016c02d09ce007c00e84c311f100b600f801d064a020c47c4029801a00742af81a902de0e84016400d803a007c0d48aaf017a00340718074801b007c00e80bd12be15242af800d0352006c192854f097a15ac3d0872d0b4202ac0148ab102ea0b642188391153102f611080fc80eb184c552402d896612b40168075087e000c06680bd05dd00b624e90eb086200b2064c4ad0b8215dc22285450732131425a402d8006033200fc01d001a007c36a81a90c26048a00fc01f003a00340d4802d044203243e689911046184c58840c9803a007c0168221001a06a430980c9130a2c3c25e8c788193208c4c784bd06c64a043cf875d064e25bc16b8d8106e62502016c0a5005a007c00e800d10460b244bc40a5803a06a4143402d805a007c00e800d0352029457e85290ede1d9c38080cf160d00b600f801d001a06a401680c9050d00b601680df95fa0b6458c40c9904625e416c898e814b1f9c00e402d80ae007200fc02d003e007400686d5035201ee0868613122d00b600e800d003e04a400d401f80f6248400f890b005a024e16888e8803f007c03d89210d9e232400e81a90f9a247c04988e904763bec08c4093803e01ec49088c90a92007400681a9064a49943d0855f026501ee164807a805b00742b0802c80f7006c00e807b0b3e024c1638a3a8127007400d81a90abe024c1c8407b803600742b08afd005b489414186f6803f007409a82c90442242a00ec01d00f626f200ec07b005a029400f801d125e031e46989c321e21cb43d083350e022762052c01d005a01ec497807b00360c942a386d50a260aa493281031386041c3d0401d80f600744f287cd05922752016c1a700f604d400f89c3005a279415482b680f701ec00e80c7019202940718037064a081406f8c17056232da071c28112be208c47c40a5818e032403d80a50039037e1028f93232206b403780de814b1914701879f0e6e1cb40528325006e147425f85472146047428785bc814b1914701879f0e2e038c2a390a302da0292071c6450e6e1cb4071851c819301ec00d83250192006c192807b003a1914701879f0e2e006c42580e388822c1a063c07b034e031c15b80c985020aa455840c7834e0adc398807b0c8a380c3cf801b000a031c47e84031595031e00d810d02da151c1618a7a80f70074016807b0f9a257c2318a9880f700b400e80c700f643b400d84c90c8a428c70185490f3e047203dc01d005a1f3403d40c7805a0074192922f00f71914701879f059210944bc4031840a0faa016c3e1003a18bc8ca91672165007601689e3003a0c9400d802d13ba26cc19784bd125e152423f840b082d00762a784bd005a00744e18005002a04848aa900113ca0c0c49782490ad6186c3d087a50e5a1f5c3c48b911c2602ac344927b1fc6128c4d289d9083a1444018401d805a26f425e801d11a614542b687ab0ee213744ea84bd0a2a15b43cf875d064e0d8c16b89c9028a269200ec02d097a01ec00e89e480f700b409a892f0a9212f42a7856b0f421cb42d080ab00360b644ea87a30e0e18ec71a86890a2615044d2837f1fc900b603d802d0602031c32287371c061cb43eb879f0e2e00145829155200210a458c86db131d031e03d802d026e0c0203dc13d0aa22abc03d8325154a292c11d832f12bd01ee09e807b15620a0455784bd003901ee09e8aaf097a2174140855101c614d42a4895f026a23e428a81310ada1e7c3d287a31c061e2c3c487250e0e0d8c73684f509e6049c08f817f0192031c34f843700f604040fc40e3827a2abc25e85510ad61e7c701901b151e03f428987ab0ee21e8c38387250f421cb414080f911f204c41b180e3140e)) (q (ReplayFast.packedGroup 6 0x4760028a44823700145544119800a262208bc0051511044e002896a8223001455a410d800a2c32085c0051251042600289c6820f00144df4103800a273a080c00515ed03f600288fa81f3001455d40e7800a246a072c0051231038e0028a7281c300144d640df800a29c2069c00511ad033e0028a0c819b00144f940c9800a267a063c005142d03060028a20817b001451a40bb800a25d205bc00512c902d60028a368167001449d40b1800a2562054c0051529028e0028b148137001458b40818102192c8c840959c2a020a007c5591c3e3d5400740938146341a047c00503ad022600289de802f11d400b802a810f00144c5400b87d2152c1df8ec1054e002c3b44083803a0fac6fc8083010e06240ca818f1e3206e48608e8707363c2c85682db0a11021e00e83eb0236149c08b8199036e02dc0a04083803a0fac08d90c10a4e10540cd814b073101ee0028b0280ef001487d405b800a433a02bc00523622972029c005221d0076810801c809b15647f6401da0da001456390a7003900b60028ade803b0074016815b009700541688045800a29d2016c02d000a1b5437c82f8805b007404380052396001400e81a707ba09c458b89df174611ac318865507061d7c8ee81f1016a00b456f4033800a2b3c3af89ce806300145634029800a0892010c005174500768368005228641b48538014803700148e94015800a2be2006caab000b00340e5801b002a0074006800507ae00840148e470f4200cc5b840298042006c00a800d000a09c484f8029125e25e417a857f0c36136c16a89408043006c00291550042006c00a800d213e27942318afc8043006c00a801d000a00a40068991125e008405d896e80431b3c04a80d28037011400d8021006200a4006896711fa294486f872d0f42193c3328701158a221455f404580960114010800d239e006c01888fd00a62b2a00dc04d0042003400d91cf009600c4565803300ed01360258021001a006c0188abd08c639ec4e14021809a011401080310052259c56488fd1faa2944029c3250a2a01da026c01d0a9e0114006801b07a200842a380310052259c5648e47097a37f2022c029006200344b38abd08c6072c4e14021804201340258549006200345648acb11fa015c25e856d08fe1e8c528870708ae016c55b40218062013400e801b00420f441458044809b00c4026805300af147c47e40538066013602580310a922b2456584bd08fe042c528404b8052259c018c04b0062014c02684c9066a147c490404d8052144c01b851f00f5012e029804d07aa00341f98031180e012c00684c90a260c9402b404b8052012a03dc51b0816230202bc0570aa201ec2114057881629bc11d891280a700cc01840518d26026a026c0310a3e013400e83250126242a026c5130061012e28f88c88067144c00e4031806600c4026804b00ae1524006892115ca15e493f812d039a2792025c04b009b01342a4801d16e21e8439685a10156006c006856100a23974036907480a3013400e8b710f561dc41548afd09122b92026c01d005225bc0288990806300cc0188053009901de006832507a210ec5b8405380a6015e02b83251cb647b44744053801a0f142a489211046041401b808902ae2792026c0310066012e014899100520aa485787dd0ece0472018c031006601340298057064a00dc02590e508c6031c4f2405790460432029c033003a014c00d800d0ac211c2029c2a901bd0136014899112f204a40724033801a00cc2a483c500a6013402b83d500ee023c08285d30f9a022425e89e300f703741164077864a208c5b88ef712061e8c71a835104a1015e0198053009a152402b804b05a223a42c88a56809b1524006801b003a2dc43d0872d0b4202ac026863b1cb9013600685490099014e019805300f6020c03b808f21e2174c3e6872d0f421c0425e8b0508162c3a047c54911d21f3423f84bd123d020e22b800c80f7015c025807706be4394231810880ef153c41190d911d1015e00683251046242c231810b0716234a029c00d0066006c62b800d0036152400e8b710f421cb4026c5a101560e0c0854033805200cc46480570f9a014c4c7807712de15b43d18707009a016e19282931c69015e0148033119225e416c898f01ca00a4006832507160442029c029001a1f344c78457009b0b4c4a740338052006c00e80530f3e1eac0198e030ee225bc244901b12f224bc917859f009a263a029c01d003600a438b863b022500ce029801b0052003416a82d91282263c019923105ce026a029c00d003600a462b8978809b0b5c4a0404b805225e453190d9001a072c8644031801a315c00d4029810600c403d80531386003403d804b0062014c014815b05a22942014c03100f6014c55e851f001a012c014803100f6014c02587cd1596151c93f8ab70aa215a43d187250262142c2038a108097012c018807b00a6270c564804d0e622942025c03100f6014c0068ac9159604ec1698a508063003402d800d00ae056c02581090061016e8a58057834e184c1f5807b0062015c02d8b1901820b4453c405b85b200c202bc0310096015c16c89e2805300a41f5404b80f600c420d81388053069c3278028806300c403d8167034e0aa430983f48063003402d804b0f9a00c425c8b072296193c4f2888507d6023c05d8ae4811f) (ReplayFast.packedGroup 6 0x20c113803f02ce195c09b812d06ee06340c9807901aa337c66e80f5005633b40a98cf3006a339c02e85d10a4e0d7c03b854b00660b2409082090e961c6c553802f248900ce01980f8806b149c639402b831a337c0c98cdd0cae0ddc03c86d50052059c0158cf3029e33ba015c0f5044e095c12e8ce719ca1c8401585b7006a33d206ac657018200fc0148137025a0ddc03c86d503260634113816701da03cc06a817b04ae09746a68d3d1b4235cc6b280f50e4200ac2db80351b7105ee32b80790daa05ec0c0849b02690356079803f02a612ac66c8db3095205e406a867482a700fc2558527048904b667480f31b0103062968188807f14b40cb8195023a049c02b82710052020c293835f007e16c43188020807f00a402b8127007e0b5406480bd019e0504059403f826e00a407c80c100660404345812d07ee362c6c2803f02a63caa0cbc52d0a4e04dc0ca81911a72062c6a480f50a5a059c1af8199005613bc0cb8c730686023a0ccc227068a35fc0cc8d8504be357c01a8ddb1b1506660a78d80832f14b40ca81371afd04763f4811c80a7014c05182cd0151047608e80b71cf2065c1af90e50059065e2738e0f011d04760e580450586003206fc0a301be0b4c08e418f805203e405d809b1c661f743858633172202ac40e82968313005416a80b4830306046cb814d1b4906060b581791b2105ee685816b1a1d000639f800102f505de2d2877f1cd606020acc2210111050e0ac8da51b7e050c6cb4159831205640bb8d908313368c0a48d94830f11342fd4181889a107a0bdc44d086d002e23d800a82f311b4005417788d2002a0bac521001505ce25d800a82e3119c005416d88ca002a0b5c4610015056622e800a82af116c005414f88b2002a0a6c45500150526229800a82871144005413d889e002a09cc473001504b62fc800a822f17cc005401f8406007a050c1a70141045609e81c88227004c0ac403781f60d7c8548036821b01ac8614017802e1d42085c27107a20fcc1db407f80fe002a084c5e1206a112a066c2d305ae0332083c2cf01c5031e32b83f100e6458c6038e5b02ad01f60d4862305e101ee345922f017901ce014803080e3006c2e44061892a15f4005404d83c202f201cc3cf07e609c4899877d02aa0a541bc82b3029a3b72005c07b1e36002a008c36f0535003e8b784a100223ca2005c039121e003c4bf804d15da0da40308b070016396c5158abf0a960b4453481ed07ae01c407f814915b20424123830d248a1a2430d80ab1f6501c633082c90c363dcc54f406180f62c0401c890f001e25fc0268aed00c2050c4ec871f00f5018637382d916090136007897f160200e4487851900f6013455f8105078a0d8c03089d90262486c202877b071e1c8c583875710de49f2030c039121e013455f8363001e25fc0828b010a3201ec3a99283018e2c1a026ccfb020d00e6836807a801f041c0078aed16f23e94110831b080e2c0448789d9026203fc515809d06d601f490d8cdf07de3c0c039807119da0184673400f960200e4583810b00f617fc4ec855907f23a64443814f0aea0e640db8125099e003a01ccb0100f60f8401c89d9021a0134487410d803a2c02085c01d121d01368cd81d480172c04583807b06ce089c1fe800b13b2041c832804d0072129c1ee8abf022a0e1c7258a68809b041c583897f06ce2c0400589d9035201ec0019065121e396c55f804d07ce2a7c15582d114d101361b38b071602002c4ec807b20ca243c28c83c107fe1db4392850b00f60fe4026400b87820fa45a38553121e00744bf8aa7001504261f28ad8820f1aac0158b010d422b62070c6af18d902de8539273005901de05b81130ebe042a016c077010e0224016802900621d7c0868109020e003401480310ebe043432b800501c204ec8c34109805200c43af810d059a041e05180791cb60eb407340e18cae008400280d11ce61944329805f1c6903461698044818f04b43bd40b18636195c14f844d044e18141078d0f1a0a174410387490f5a13b47ab8d0318de342203cc07901ce026c3678241011d01e604d816b00f2028c0b680e1002a0b5416481070162042408b80d1018d041e014810700b2033c068c0d10ca902c61f2863107be05c40ef8139021602cc05880d183de0344047417187ca18c432a8297016202ac0d8413985be0d3c1e2839704de04e2070c05b002a0b44070416d809609ac34480770206042409090b3005203fc08388071c560baa03bc623011d015e03b805682d7026c3e680a280f3028c03c87cd013501e603c8029026e059c356407982d600b409b808f002a00a401883bb025e0fb41ff87690eda00a43ae872500620ecc695869d00f201ea0b5c0a30dd2026a0b4c20f06e60fdc04f922d073a0f5484186ee82cb161c2c1416183c63da20aec15d06c60d84069415d819e0dac07e415781361bb458c415387ae0f7c0f1405980b20b2407c414b80fa02d20a4c36f15a905161b1921a82870efc891414187d22a9a070c1cb01c104e60829217027102662ab8edd013212ca008c0111e623b72037c06f027b06a40a1413b8356104c27f839e81bf0b3416180de82730b7c082913a826f0054014835d006104d6379867a800b00140bd4133800a2342094c00505f1049e0028626824700146b74121800a437208fc00511c5))) (q (q (ReplayFast.packedGroup 6 0x4dc00f86570c0a361400c835f0a32360c242848b1afe35f42e781770b4a061c72c80008033007c0c48605000a00a409b85250c1e1adc3878501092210447854017804600a409b8017070e04b200bc02301ce005c03f80190de633e200cc0051012007a00bc4ab000a008c014801f0cae181466c801916be007436a82330092005c03c401d826a007a00cc26d04ce0e04196820f042a0cc408a4005807a12ac01e80230052009400f80e7000a016400e8387006e04ac00c83812406193c9188802807b008c0148025003e039c0028059003a0e1c01b812b0032044c1c080871ec200f4901864f2462030c02280af016100f600f802301ce001402c801d00520e1c012803702263d8475284411db500de01b807f19ba3b9c68d80eb1a7900de3028d3d01e6337404580f101d6340468d85d51dfa18cc7c44025804600a400e838701ce016401b8025012234f40798cdc804b008c0738029003a0e1c01b8025000e089c02c807f19ba096c1309199008234dc69f8d011a76169c87f901c806f00f40218cd8803b008c0738059026e34e400e8043007a024a00ec0230052001409b80e700b234e40898f151a9200dc387801d06bd00de03f86d2800b008c0148137003e195c002807907021b543118070803f007c09486f70dde0f5405182d7245a02d200fc1290dee1bbc00f802c803b04c4044401b8036101c268832f003a052c013401b89a20884197801d01e6057c09986ab0036356201ac36306b20442010d0b307a6007c37086d508120fc484c81290cae01e200fc01f004239e405040218dd61ba401a401f846e1ba437580de802f395c85983e10d9e159c1358ef50d26136434684d3074e04fc0ec821f0892005c6ed849102850056097817523750016002801f00f900160108015000a0f5491640219c1e008405180cd004206140024021802a08840438021018e009a010c037005200540ae8221010e01cc02c83c50f9a0134028847d0e5e1d6417e401f802a0884043861b003e00840258e0f0f9a01440298037806e034a029c0590cc1014602980e4809b02a40398e5b009a038a025c01f004203340514021802a0884043827d016e0084063806d0251007e00f8045002a0dcc036809e8043047c31d86330009007e161801502d2003200ac04b002a015c05680290062008402a80871cb6026c13582e707be014400f40ad808e009a055c0771bb102a606980fd03c2047a02cc059010d02360468d92814b13e47b6408d99de05346d0408399d6055c6c840778b7216d424e406199d605b4679405f82e2365a02ec16b19dd00ce0198cee807300e402e8d97027a369202ec16d029e364202cc10500e5013e2098612807336846c981491b6500de167811e804f00e401b88d301ba009c48582c911f100e6073803711a6156470483f91e3608f201bc027121600dc16c891e806f009c01c88e9006e242c1f480e70c661b9c490804f11f209c40ad88c9154e23f41eb8dfb03da16ac156404f804e0b244854039804e029201bc16301cd009e01c804f004e0c8401b404f81ce134401c8059123e013c47440598aae0ca48e2864f0dda15cc24180db027645bc33c84ad0c560794084403981ce00e4833891e809f039c26888c91faa248463b927d0dd6189402f8653047e10fc2f08173022e37c2013c91700b2234c2a980e709a223241e882bf1242013c1f9827100ba00dc2cb80c50c3618e439b8273004e406c29c8902809f248446988f9009e3bb202ec0e700b2234c48b83f304e201743298e81047d017613883f301ce0afc49083d109a2232401b85970c36131c39b80270a720a84811405981ce190c06e80e717f6247c01cc2cd11f100de07382bf1242134446483d11cba317c72380ab017e02e439b8b910e661f7c709868900b200dc46981a90c864a0c0f480d702160cac72040379206397405f8c5f01ce134480d80370aae12742bb80390b39016607382bf1242106434588fc80a7195c03c8119017a031c08340478046429c016805300460fc471e804716f20a941ba80b7005e021c8f6803080a7008c05b8044808f008c05b803581a2028a011c02b005200d4041805b00a6049c02380ff005a067c1bb810f03420234011863301721282023c11d005600d402d805300520164093804700af0b2400640478cae00a40418103017602a40658307020201e41ef8631033e0ddc09b89051a4500d60108029010600b409b8029010600ac0878057033e0ddc10791c7006a18bc02e839d04ee3e34372840d008e0aea02ed20f1791015e0148083023a015c13880e90136017416a80b301920504067405d80ae09c407480290106063a01ac271061e0f7c31881fe805714bc293802a805f038c161811b015a026a015c52d005600bc1ba808e805f00d4015801d0a5a02dc08e808f05160fc41cd833f0682062c01f820f005d00fe05a82cf008900d6296808f0a5a00ac00e8029016e0a2c1ea9107007e05940b08fa7006a06440c58f5b0bda1a9c260917b043208a4271403f80560a2c1ce839b013e00fc1078c2b03ba062c0a8403f805614b408e828b07aa00a40b09107003a02dc017818b1eb6096401f8db91b8e053c6d5403f87aa00a4018868b013500d666c84ab22da018200ec01d07d500ae296802a806736cc0bc8d92805f336489e84aa8057008408e80c10052) (ReplayFast.packedGroup 5 0x13e0348030808b0d8c0a2851902620e24027403b8032009a011c0390046000c265803b0a8901060d3854480772fbc600814f17e9007600e84330032007c2578063005b3b9c020802c803b10cc02384330075004e00f8013003900d601e80348067011401f8032800f001c05585e32161013e0bf838f0e4d013600f8024807700ec0264045808a0232023c02f015600d201dc04702ae04e46d24033806600ec030404d9b4201746d9404b803e170c01a404980d200b68cc849e802700ac0098049005900ee019813900bd00b6009802b013a00ec675802d0c1a33cc0b68032805b00ac009809d007600265928ceb005600240098cef008a05b46798245005a02940b7403b8026000c265802b013a0124592803a809301fc013404799e6053c6764045810604f40b88cec8087132c01d4023804600ba01fc5e1000d00f62ee80068033007c00c4001857e0002007c00f000100ee30f8000806f02640004035847e0002018cedd000100be0b18000805b3ca400040299e360002012cf130001008e2b88000803f155c000401d8aea000200cc3110001005e000855700d2021476840138a560002006cea9000100262918000800f01dc3034001808e001c0738087003e000400680c70011003601f800701ce01cc043801f0002002415280c706e6396c0174009805a001e00090a701ce408400f800107a6006c004801307e2101c204815d000e03ec05381311df23e9407f8125229213a41f7800c800f001c0274013803e00040d3808f0ab6004c22385e680270f4c77c8592800f039c8108007006a023c01884bf003e0004047855b1cc231041d3844700260204032806b0955004e0008fa501fe007c04784470ab6195c03c801b0a1e135c292818300721ca42f887cf00261a7434586c4802704342868ebd0955001e07380092042007c00083d3003608841f8840700ea10240ae800d0196048c0098fa501fe134c0be8007026203ea009c0090002408400f8075001a032c203801b0442005c8c7801319e9005e00f80011a5e004e163807b019d00260ac8000800f39841d381471f49001600480070031000600b80050026000400480198076019a000c005003e202400f8023000a062401480010702005c00e801304c204d400c80250cda34cc07b805a804b007c0c48001002e09843798678803b13a43278ef9073a077200cc01f0312000401180290702004c00280c51d4a0e9c863805a802700640c480170002095401180290702039c00f8013000e022c03184e90eee14c46ba82a3001900661978004800304dc070802301ce00040ba8d830a62166400240018312089c00b802301ce)) (q (ReplayFast.packedGroup 4 0xf4025400180020014013809500550016000802b0002002c002840b07d6015c00c9122800b01fc0288167001e001404b8ee7009d003e0018cf1003a00ca005c02100aa3e9407f81a7001633ec01a868b008a184c01c400b9f4a03fc028801b00820d6409783ed004a05f429980cb078e004c02986b50069001e08b81731b65000600081af009a00a400b800e800300bc00080230c76127471a84d500190006017803b0002001c02a80130b2e396c3918035066a004403f80150081001e00383350b2e1e1c0ba807f02e6045c005841d003d001e000804d02e6045c1668ab104e2001c6d9402d807e011a004c009063a0122004c03101b200b2003c009000d00fe004803e807b002401e405780122bea02ac0091631014e0048aae8083002457140398012010201bc00913c500d60048ac8805700244c7402380121bc200fc00d006600ac01c4017800600340118037006a007c2188ed1002e126c0d5815501dd00de004801f001a008c0018035006e01bc76840518a1e003201ac02b0065008e0048035004500e6023803880670024019402b80560122020c3eb130500961f68434803b007c2658040803307541dc88fe8013007c012800d0032009c00f801d00a2000c03f8009002e2c947684009803a014400c80490011014600f8bef0bcd) (ReplayFast.packedGroup 1 0x760134000802d000d0006026800d0002059c01b800303520024021803280030004014804d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27058 : (runProg 6 (evenMask 217) (s27058,get4 s27058 0) p27058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4119 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5335,Z934,Z934⟩,⟨Z1639,(R (R Z6326 u16 16) u80 80),Z1639,Z1639⟩,Z2664⟩,⟨⟨(R u8 Z160 8),Z4529,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u24 Z1108 24),Z5519,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1848,Z6556,Z1848,Z1848⟩,(R u113 Z2928 113)⟩,⟨⟨Z462,Z5000,Z462,Z462⟩,⟨Z1336,(R (R Z5778 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2235,(R (R Z6902 u16 16) u80 80),Z2235,Z2235⟩,Z3325⟩,⟨⟨(R Z590 u16 16),Z5178,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z6110 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2502 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z5368,Z985,Z985⟩,⟨(R (R Z1734 u38 38) u42 42),Z6362,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u1 Z195 1),(R (R Z4691 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1151 24),Z5572,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R Z6600 u64 64),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u106 Z501 106),(R (R Z5056 u63 63) u127 127),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,Z5964,Z1370,Z1370⟩,⟨(R u60 Z2262 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3427⟩,⟨⟨(R Z617 u80 80),Z5204,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1488 93),Z6164,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4325,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z5421,Z1003,Z1003⟩,⟨Z1799,Z6414,Z1799,Z1799⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u102 Z293 102),Z4911,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1203 24),Z5638,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6648,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z542,(R (R Z5087 u63 63) u127 127),Z542,Z542⟩,⟨Z1409,Z6012,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩,⟨⟨(R Z746 u16 16),Z5245,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),Z6244,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4420 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5462,Z1035,Z1035⟩,⟨Z1828,Z6508,Z1828,Z1828⟩,Z2852⟩,⟨⟨(R u8 Z354 8),Z4956,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1281 93),Z5703,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6766,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨Z562,Z5117,Z562,Z562⟩,⟨(R u60 Z1428 60),Z6060,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2435,(R (R Z7401 u16 16) u80 80),Z2435,Z2435⟩,Z3589⟩,⟨⟨Z894,Z5308,Z894,Z894⟩,⟨(R u93 Z1536 93),(R (R Z6307 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2604 113),Z7581,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z5341,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6332 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R Z2676 u124 124)⟩,⟨⟨Z176,Z4538,Z176,Z176⟩,⟨Z1128,Z5527,Z1128,Z1128⟩,⟨Z1858,(R Z6568 u64 64),Z1858,Z1858⟩,Z2946⟩,⟨⟨(R Z483 u42 42),Z5010,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1348,Z5853,Z1348,Z1348⟩,⟨Z2239,(R (R Z6936 u16 16) u80 80),Z2239,Z2239⟩,Z3335⟩,⟨⟨Z599,Z5185,Z599,Z599⟩,⟨(R u29 Z1468 29),Z6118,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z990 24),Z5378,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6376,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u102 Z2770 102)⟩,⟨⟨(R Z244 u101 101),(R (R Z4708 u63 63) u127 127),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1186,Z5579,Z1186,Z1186⟩,⟨(R u103 Z2022 103),(R Z6612 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u106 Z505 106),Z5068,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,Z5974,Z1388,Z1388⟩,⟨Z2277,(R (R Z7075 u16 16) u80 80),Z2277,Z2277⟩,Z3439⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5211,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z6184,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4354,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1007 24),Z5429,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1810 103),Z6424,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2817⟩,⟨⟨(R u8 Z305 8),(R (R Z4920 u63 63) u127 127),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5649 u63 63) u127 127),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2128 109),Z6668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z546,Z5091,Z546,Z546⟩,⟨Z1413,(R Z6026 u64 64),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩,⟨⟨(R Z773 u80 80),(R (R Z5257 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R Z6262 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2575,(R (R Z7477 u16 16) u80 80),Z2575,Z2575⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4462,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R (R Z5472 u63 63) u127 127),Z1039,Z1039⟩,⟨Z1832,Z6524,Z1832,Z1832⟩,(R Z2861 u64 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z4965 u63 63) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1293 93),Z5712,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z6782 u16 16) u80 80),Z2197,Z2197⟩,Z3305⟩,⟨⟨Z567,Z5127,Z567,Z567⟩,⟨(R u60 Z1432 60),Z6068,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7406 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩,⟨⟨Z907,Z5314,Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R Z7631 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R (R Z5351 u63 63) u127 127),Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6340 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨Z183,(R (R Z4550 u63 63) u127 127),Z183,Z183⟩,⟨Z1140,Z5532,Z1140,Z1140⟩,⟨(R Z1865 u104 104),Z6576,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u106 Z2982 106)⟩,⟨⟨Z491,Z5042,Z491,Z491⟩,⟨Z1355,(R (R Z5862 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2247,(R (R Z6941 u16 16) u80 80),Z2247,Z2247⟩,Z3352⟩,⟨⟨Z606,(R (R Z5192 u63 63) u127 127),Z606,Z606⟩,⟨(R u29 Z1475 29),Z6134,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2513 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4254,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),(R (R Z5407 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6386,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2775⟩,⟨⟨Z264,(R (R Z4720 u63 63) u127 127),Z264,Z264⟩,⟨Z1193,(R (R Z5586 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6622 u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R Z3051 u127 127)⟩,⟨⟨Z519,Z5073,Z519,Z519⟩,⟨Z1394,Z5988,Z1394,Z1394⟩,⟨(R Z2293 u124 124),(R (R Z7080 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3456⟩,⟨⟨(R Z692 u16 16),Z5220,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R Z6202 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4367 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R (R Z5442 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1820,Z6436,Z1820,Z1820⟩,(R u103 Z2829 103)⟩,⟨⟨Z340,Z4932,Z340,Z340⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5661,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u106 Z2170 106),Z6696,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z551,Z5102,Z551,Z551⟩,⟨(R u60 Z1417 60),Z6036,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2386 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5264,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z6280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2579 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4469,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5499,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6536,Z1836,Z1836⟩,Z2877⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4969,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1322,Z5739,Z1322,Z1322⟩,⟨Z2210,(R (R Z6786 u16 16) u80 80),Z2210,Z2210⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z574,Z5138,Z574,Z574⟩,⟨Z1442,Z6076,Z1442,Z1442⟩,⟨Z2467,(R (R Z7413 u16 16) u80 80),Z2467,Z2467⟩,Z3619⟩,⟨⟨Z922,Z5321,Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,(R (R Z7807 u64 64) u104 104),Z2628,Z2628⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4187 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5359,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2731 u101 101)⟩,⟨⟨(R Z190 u72 72),Z4584,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1145 u88 88),(R (R Z5541 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z6588,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u106 Z2992 106)⟩,⟨⟨Z497,Z5049,Z497,Z497⟩,⟨Z1359,(R (R Z5871 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u60 Z2252 60),Z6956,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3412⟩,⟨⟨(R Z613 u80 80),Z5196,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4310 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R (R Z5414 u63 63) u127 127),Z999,Z999⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z283 102),Z4905,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1198 u88 88),Z5598,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2048 8),Z6632,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u60 Z3061 60)⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨Z1403,(R Z5998 u104 104),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5231,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1500,Z6228,Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4406,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z5454,Z1025,Z1025⟩,⟨Z1824,Z6496,Z1824,Z1824⟩,(R u24 Z2844 24)⟩,⟨⟨(R u103 Z344 103),Z4948,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5671 u63 63) u127 127),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u106 Z2178 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3182 u64 64)⟩,⟨⟨Z558,Z5110,Z558,Z558⟩,⟨(R u60 Z1423 60),Z6048,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2412 109),(R Z7375 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5276 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),Z7490,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4498,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1083 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1843,Z6544,Z1843,Z1843⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u65 Z440 65),(R (R Z4978 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5746 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2220,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2220,Z2220⟩,(R Z3316 u124 124)⟩,⟨⟨Z581,(R (R Z5147 u63 63) u127 127),Z581,Z581⟩,⟨Z1450,Z6090,Z1450,Z1450⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z7421 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3639⟩,⟨⟨Z927,Z5327,Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2648 60),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4120 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5336,Z936,Z936⟩,⟨Z1645,(R (R Z6327 u16 16) u80 80),Z1645,Z1645⟩,Z2667⟩,⟨⟨Z161,Z4531,Z161,Z161⟩,⟨(R u24 Z1111 24),(R (R Z5520 u63 63) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z6560,Z1852,Z1852⟩,(R u113 Z2933 113)⟩,⟨⟨Z465,(R (R Z5001 u63 63) u127 127),Z465,Z465⟩,⟨Z1337,(R (R Z5782 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2236,(R (R Z6932 u16 16) u80 80),Z2236,Z2236⟩,Z3327⟩,⟨⟨(R Z591 u16 16),Z5179,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z6112 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4238,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5369,Z986,Z986⟩,⟨(R Z1735 u38 38),Z6364,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2764⟩,⟨⟨(R u65 Z221 65),(R (R Z4692 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),Z5573,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z6602 u104 104),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R Z3025 u63 63)⟩,⟨⟨Z502,Z5060,Z502,Z502⟩,⟨Z1380,Z5968,Z1380,Z1380⟩,⟨(R u106 Z2269 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3433⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5206,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z6172,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5425,Z1004,Z1004⟩,⟨Z1800,Z6416,Z1800,Z1800⟩,(R Z2809 u63 63)⟩,⟨⟨(R Z294 u72 72),Z4915,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5639,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6656,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z543,Z5088,Z543,Z543⟩,⟨Z1410,Z6016,Z1410,Z1410⟩,⟨(R u109 Z2324 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3493⟩,⟨⟨(R Z747 u16 16),(R (R Z5246 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z6252,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4428,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),(R (R Z5463 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1829,Z6512,Z1829,Z1829⟩,(R u24 Z2853 24)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4961,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1286 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6770,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3208 u110 110)⟩,⟨⟨Z563,Z5121,Z563,Z563⟩,⟨(R u60 Z1429 60),Z6062,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2446,(R (R Z7402 u16 16) u80 80),Z2446,Z2446⟩,Z3591⟩,⟨⟨Z904,(R (R Z5309 u63 63) u127 127),Z904,Z904⟩,⟨Z1553,(R (R Z6308 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z7582,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z5342,Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6334 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2678 u124 124)⟩,⟨⟨Z177,Z4546,Z177,Z177⟩,⟨Z1131,Z5528,Z1131,Z1131⟩,⟨Z1859,(R Z6570 u104 104),Z1859,Z1859⟩,(R u60 Z2959 60)⟩,⟨⟨Z486,(R (R Z5011 u63 63) u127 127),Z486,Z486⟩,⟨Z1349,Z5855,Z1349,Z1349⟩,⟨Z2240,(R (R Z6937 u16 16) u80 80),Z2240,Z2240⟩,Z3337⟩,⟨⟨Z600,(R (R Z5186 u63 63) u127 127),Z600,Z600⟩,⟨(R u29 Z1471 29),Z6128,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2510 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4250 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R (R Z5381 u63 63) u127 127),Z992,Z992⟩,⟨(R u102 Z1751 102),Z6378,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u102 Z2772 102)⟩,⟨⟨Z247,Z4714,Z247,Z247⟩,⟨Z1187,(R (R Z5580 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u103 Z2023 103),(R Z6614 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z506,Z5069,Z506,Z506⟩,⟨Z1389,Z5976,Z1389,Z1389⟩,⟨(R u106 Z2279 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5216,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z6192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1008 24),(R (R Z5430 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,(R u103 Z2819 103)⟩,⟨⟨(R u8 Z308 8),Z4923,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 Z1210 24),(R (R Z5652 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2164 106),Z6676,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z547,Z5096,Z547,Z547⟩,⟨Z1414,(R Z6028 u64 64),Z1414,Z1414⟩,⟨(R u45 Z2339 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3500⟩,⟨⟨(R Z774 u80 80),Z5258,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1509 29),Z6268,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4466 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),Z5494,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z6528,Z1833,Z1833⟩,Z2867⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4966,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1304,Z5715,Z1304,Z1304⟩,⟨Z2198,(R (R Z6783 u16 16) u80 80),Z2198,Z2198⟩,Z3306⟩,⟨⟨Z568,Z5133,Z568,Z568⟩,⟨(R u60 Z1433 60),(R Z6070 u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7409 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩,⟨⟨Z908,Z5315,Z908,Z908⟩,⟨(R u29 Z1564 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R Z7732 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4174,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5353,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨Z187,(R (R Z4551 u63 63) u127 127),Z187,Z187⟩,⟨(R Z1142 u88 88),Z5536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z6578,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u106 Z492 106),Z5043,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1356,Z5864,Z1356,Z1356⟩,⟨(R u60 Z2248 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3357⟩,⟨⟨Z607,Z5193,Z607,Z607⟩,⟨(R u29 Z1476 29),(R Z6138 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z996 24),Z5408,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,Z6388,Z1765,Z1765⟩,(R u102 Z2776 102)⟩,⟨⟨(R Z272 u38 38),(R (R Z4730 u63 63) u127 127),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1195 u88 88),Z5588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z6624 u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z522,Z5074,Z522,Z522⟩,⟨Z1395,Z5990,Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3458⟩,⟨⟨(R Z694 u16 16),(R (R Z5221 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z6208,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4368 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z5443,Z1019,Z1019⟩,⟨Z1821,Z6440,Z1821,Z1821⟩,(R u103 Z2832 103)⟩,⟨⟨(R u103 Z341 103),(R (R Z4936 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5662 u63 63) u127 127),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u106 Z2172 106),Z6704,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z555,Z5104,Z555,Z555⟩,⟨(R u60 Z1420 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2395 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5266,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z6284,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2587 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4471,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5501,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R Z6538 u104 104),Z1837,Z1837⟩,(R Z2887 u104 104)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4973,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1323,(R (R Z5742 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2211,(R (R Z6787 u16 16) u80 80),Z2211,Z2211⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z575,Z5142,Z575,Z575⟩,⟨Z1444,Z6078,Z1444,Z1444⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3620⟩,⟨⟨Z923,Z5322,Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2645 60),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4188 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5361,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6350,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734⟩,⟨⟨Z191,(R (R Z4587 u63 63) u127 127),Z191,Z191⟩,⟨Z1146,Z5545,Z1146,Z1146⟩,⟨(R u102 Z1969 102),Z6592,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u106 Z498 106),(R (R Z5050 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨(R u60 Z2259 60),(R (R Z7038 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3413⟩,⟨⟨(R Z614 u80 80),Z5197,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),Z6148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1000 24),(R (R Z5417 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1791 u39 39),Z6408,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u102 Z2780 102)⟩,⟨⟨Z290,Z4906,Z290,Z290⟩,⟨(R Z1199 u88 88),Z5603,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2049 8),Z6636,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u60 Z3062 60)⟩,⟨⟨Z536,Z5083,Z536,Z536⟩,⟨Z1406,(R Z6000 u104 104),Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3467⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5233,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1501 29),(R Z6231 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4414,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,Z5458,Z1029,Z1029⟩,⟨Z1825,Z6500,Z1825,Z1825⟩,Z2846⟩,⟨⟨(R u103 Z345 103),(R (R Z4951 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1223 24),Z5693,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u106 Z2182 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3183⟩,⟨⟨Z559,Z5111,Z559,Z559⟩,⟨Z1425,Z6050,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7397 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5298,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z7495,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4510 u63 63) u127 127),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1091,(R (R Z5508 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1844,Z6546,Z1844,Z1844⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u65 Z446 65),Z4986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R Z5749 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,Z3317⟩,⟨⟨Z585,Z5151,Z585,Z585⟩,⟨Z1451,Z6092,Z1451,Z1451⟩,⟨(R u49 Z2490 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨Z930,Z5328,Z930,Z930⟩,⟨(R u93 Z1593 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2651,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4123,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,Z5338,Z957,Z957⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6328 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2673⟩,⟨⟨Z165,Z4534,Z165,Z165⟩,⟨Z1114,Z5522,Z1114,Z1114⟩,⟨Z1853,Z6564,Z1853,Z1853⟩,(R u113 Z2934 113)⟩,⟨⟨Z471,Z5007,Z471,Z471⟩,⟨Z1344,(R (R Z5785 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2237,(R (R Z6933 u16 16) u80 80),Z2237,Z2237⟩,Z3328⟩,⟨⟨Z593,(R (R Z5182 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1464 u124 124),Z6114,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2507 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z4239,Z35,Z35⟩,⟨Z988,(R (R Z5372 u63 63) u127 127),Z988,Z988⟩,⟨(R Z1736 u42 42),Z6366,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u102 Z2768 102)⟩,⟨⟨(R u65 Z226 65),(R (R Z4706 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),(R (R Z5576 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6604 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z3041⟩,⟨⟨(R u106 Z503 106),Z5062,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1381,(R (R Z5970 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u106 Z2270 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5207 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5426,Z1005,Z1005⟩,⟨(R u103 Z1808 103),(R Z6418 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z300,Z4917,Z300,Z300⟩,⟨(R u24 Z1205 24),(R (R Z5642 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),Z6660,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z544,Z5089,Z544,Z544⟩,⟨Z1411,Z6020,Z1411,Z1411⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3495⟩,⟨⟨(R Z748 u16 16),Z5247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z6256,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z5469,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,Z6516,Z1830,Z1830⟩,(R u24 Z2856 24)⟩,⟨⟨(R u8 Z357 8),Z4962,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1287 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6779 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R Z3209 u110 110)⟩,⟨⟨Z564,Z5122,Z564,Z564⟩,⟨Z1430,Z6064,Z1430,Z1430⟩,⟨(R Z2456 u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3593⟩,⟨⟨Z905,(R (R Z5312 u63 63) u127 127),Z905,Z905⟩,⟨(R u29 Z1554 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z7586,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z5347,Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6336 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2679 u124 124)⟩,⟨⟨Z181,Z4547,Z181,Z181⟩,⟨Z1138,Z5530,Z1138,Z1138⟩,⟨Z1860,(R Z6572 u104 104),Z1860,Z1860⟩,(R u106 Z2978 106)⟩,⟨⟨Z488,Z5015,Z488,Z488⟩,⟨Z1353,(R (R Z5856 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2241,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2241,Z2241⟩,Z3339⟩,⟨⟨Z601,Z5188,Z601,Z601⟩,⟨(R u29 Z1472 29),Z6130,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2511 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4251 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z5403,Z993,Z993⟩,⟨Z1754,Z6380,Z1754,Z1754⟩,Z2773⟩,⟨⟨(R u8 Z249 8),(R (R Z4718 u63 63) u127 127),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1191,Z5582,Z1191,Z1191⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6616 u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨Z1391,Z5978,Z1391,Z1391⟩,⟨(R u106 Z2281 106),(R (R Z7078 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5217,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z6196,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4365 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5433,Z1009,Z1009⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,Z2820⟩,⟨⟨Z314,Z4926,Z314,Z314⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5653,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u106 Z2165 106),Z6680,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z548,Z5100,Z548,Z548⟩,⟨Z1415,Z6030,Z1415,Z1415⟩,⟨Z2382,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2382,Z2382⟩,Z3503⟩,⟨⟨Z776,Z5262,Z776,Z776⟩,⟨(R u29 Z1510 29),Z6272,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2577 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4467 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),Z5495,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,(R Z6532 u64 64),Z1834,Z1834⟩,Z2868⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4967,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1307,(R (R Z5716 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2199,(R (R Z6784 u16 16) u80 80),Z2199,Z2199⟩,Z3310⟩,⟨⟨Z569,Z5136,Z569,Z569⟩,⟨Z1440,(R Z6072 u104 104),Z1440,Z1440⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3616⟩,⟨⟨Z920,Z5316,Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4182,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z5357,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z188 u72 72),(R (R Z4552 u63 63) u127 127),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1143 u88 88),Z5537,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z6580,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2990⟩,⟨⟨(R u106 Z495 106),Z5045,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1357,(R (R Z5865 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2249,(R (R Z6944 u16 16) u80 80),Z2249,Z2249⟩,Z3359⟩,⟨⟨Z611,Z5194,Z611,Z611⟩,⟨(R u29 Z1479 29),(R Z6140 u104 104),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2515 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4298,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,Z5410,Z997,Z997⟩,⟨(R Z1787 u39 39),Z6392,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u102 Z2777 102)⟩,⟨⟨Z281,(R (R Z4731 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1196 u88 88),Z5593,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6628 u64 64) u104 104),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u60 Z3055 60)⟩,⟨⟨Z524,Z5076,Z524,Z524⟩,⟨Z1396,Z5992,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z7100,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩,⟨⟨(R Z695 u16 16),Z5224,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z6212,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4370,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5452,Z1023,Z1023⟩,⟨Z1822,Z6444,Z1822,Z1822⟩,(R Z2835 u127 127)⟩,⟨⟨(R u103 Z342 103),Z4942,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5668,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u106 Z2176 106),(R Z6708 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3158⟩,⟨⟨Z556,Z5105,Z556,Z556⟩,⟨Z1421,(R (R Z6044 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u109 Z2409 109),Z7323,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5267 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z6288,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4476,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R Z6540 u104 104),Z1838,Z1838⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u1 Z408 1),Z4975,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5743,Z1327,Z1327⟩,⟨Z2212,(R (R Z6790 u16 16) u80 80),Z2212,Z2212⟩,(R Z3314 u127 127)⟩,⟨⟨Z579,Z5143,Z579,Z579⟩,⟨Z1445,Z6080,Z1445,Z1445⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z7416 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3632⟩,⟨⟨Z924,Z5323,Z924,Z924⟩,⟨(R u93 Z1582 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u60 Z2646 60),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R (R Z5362 u63 63) u127 127),Z981,Z981⟩,⟨Z1712,Z6352,Z1712,Z1712⟩,Z2749⟩,⟨⟨(R Z192 u72 72),(R (R Z4588 u63 63) u127 127),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1147 u88 88),Z5547,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z6596,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,Z2999⟩,⟨⟨Z499,Z5052,Z499,Z499⟩,⟨Z1368,Z5956,Z1368,Z1368⟩,⟨Z2260,(R (R Z7053 u16 16) u80 80),Z2260,Z2260⟩,Z3417⟩,⟨⟨Z615,Z5198,Z615,Z615⟩,⟨(R u93 Z1486 93),Z6152,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1001 24),Z5419,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z1796 103),Z6410,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2782⟩,⟨⟨(R u102 Z291 102),Z4907,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1200,(R (R Z5607 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u8 Z2050 8),Z6640,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u60 Z3066 60)⟩,⟨⟨Z539,Z5084,Z539,Z539⟩,⟨Z1407,Z6004,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨(R Z722 u110 110),(R (R Z5234 u63 63) u127 127),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1502 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4417 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1030,Z5459,Z1030,Z1030⟩,⟨Z1826,(R Z6502 u104 104),Z1826,Z1826⟩,(R u24 Z2847 24)⟩,⟨⟨(R u103 Z346 103),Z4952,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,(R (R Z5697 u63 63) u127 127),Z1254,Z1254⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6749 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3195⟩,⟨⟨Z560,Z5113,Z560,Z560⟩,⟨(R u60 Z1426 60),Z6052,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2421 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5302 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4511 u63 63) u127 127),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1095,Z5515,Z1095,Z1095⟩,⟨Z1846,Z6548,Z1846,Z1846⟩,(R u113 Z2921 113)⟩,⟨⟨Z455,(R (R Z4990 u63 63) u127 127),Z455,Z455⟩,⟨Z1333,(R (R Z5752 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2224,(R Z6868 u64 64),Z2224,Z2224⟩,Z3318⟩,⟨⟨(R Z586 u16 16),Z5155,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1453,Z6096,Z1453,Z1453⟩,⟨(R u49 Z2493 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3642⟩,⟨⟨Z932,Z5330,Z932,Z932⟩,⟨Z1606,(R (R Z6323 u16 16) u80 80),Z1606,Z1606⟩,Z2660,(R (R Z4117 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z5339 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1654 u88 88),(R (R Z6330 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2675 u124 124)⟩,⟨⟨Z175,Z4536,Z175,Z175⟩,⟨Z1127,Z5526,Z1127,Z1127⟩,⟨Z1854,(R Z6567 u64 64),Z1854,Z1854⟩,Z2942⟩,⟨⟨Z476,Z5008,Z476,Z476⟩,⟨Z1347,(R (R Z5788 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2238,(R (R Z6935 u16 16) u80 80),Z2238,Z2238⟩,Z3333⟩,⟨⟨Z594,Z5183,Z594,Z594⟩,⟨(R Z1465 u124 124),Z6116,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5376,Z989,Z989⟩,⟨(R (R Z1737 u38 38) u42 42),Z6368,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2769⟩,⟨⟨(R u65 Z232 65),(R (R Z4707 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1158 24),Z5577,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2021 103),(R Z6608 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u106 Z504 106),Z5067,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1383,(R (R Z5972 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u106 Z2272 106),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3437⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5208,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z6180,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1006 24),Z5427,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1809 103),(R Z6420 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u8 Z302 8),Z4919,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5646 u63 63) u127 127),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2122 109),Z6664,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z545,Z5090,Z545,Z545⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R u45 Z2332 45),(R Z7291 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3496⟩,⟨⟨(R Z771 u80 80),Z5253,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),Z6260,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4454,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5471,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,Z6520,Z1831,Z1831⟩,(R u24 Z2859 24)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4964,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1292 93),Z5711,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z6780 u16 16) u80 80),Z2189,Z2189⟩,Z3304⟩,⟨⟨Z565,(R (R Z5126 u63 63) u127 127),Z565,Z565⟩,⟨(R u60 Z1431 60),Z6066,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2457 u16 16),(R (R Z7405 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩,⟨⟨Z906,Z5313,Z906,Z906⟩,⟨(R u29 Z1555 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),Z7616,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5348,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6338 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2680 u124 124)⟩,⟨⟨Z182,Z4548,Z182,Z182⟩,⟨Z1139,(R (R Z5531 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1864,Z6574,Z1864,Z1864⟩,Z2979⟩,⟨⟨(R u106 Z489 106),(R (R Z5020 u63 63) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1354,(R (R Z5859 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2242,(R (R Z6940 u16 16) u80 80),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z605,(R (R Z5189 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1473 29),Z6132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4252 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z994 24),Z5404,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6384,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u102 Z2774 102)⟩,⟨⟨(R u8 Z261 8),(R (R Z4719 u63 63) u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1192,(R (R Z5583 u63 63) u127 127),Z1192,Z1192⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z6620 u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z518,(R (R Z5072 u63 63) u127 127),Z518,Z518⟩,⟨Z1392,Z5980,Z1392,Z1392⟩,⟨(R u106 Z2283 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3454⟩,⟨⟨Z671,Z5218,Z671,Z671⟩,⟨(R u93 Z1495 93),Z6200,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4366 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,Z5439,Z1017,Z1017⟩,⟨Z1819,Z6432,Z1819,Z1819⟩,(R u103 Z2823 103)⟩,⟨⟨Z317,Z4927,Z317,Z317⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5658,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u106 Z2166 106),Z6692,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z550,(R (R Z5101 u63 63) u127 127),Z550,Z550⟩,⟨Z1416,Z6034,Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5263,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z6276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2578 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4468 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z5498 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1835,Z6534,Z1835,Z1835⟩,Z2871⟩,⟨⟨(R u8 Z366 8),Z4968,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,Z5738,Z1321,Z1321⟩,⟨Z2209,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2209,Z2209⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z573,(R (R Z5137 u63 63) u127 127),Z573,Z573⟩,⟨Z1441,Z6074,Z1441,Z1441⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7412 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3618⟩,⟨⟨Z921,Z5317,Z921,Z921⟩,⟨(R u29 Z1567 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2617 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4186 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,Z5358,Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z189 u72 72),Z4574,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1144 u88 88),Z5538,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z6584,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u106 Z2991 106)⟩,⟨⟨Z496,(R (R Z5046 u63 63) u127 127),Z496,Z496⟩,⟨Z1358,(R (R Z5868 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u60 Z2250 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3375⟩,⟨⟨(R Z612 u80 80),Z5195,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),Z6144,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2516 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R (R Z5411 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1788 u39 39),Z6396,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2778⟩,⟨⟨(R u102 Z282 102),(R (R Z4732 u63 63) u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1197 u88 88),(R (R Z5597 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,Z6630,Z2047,Z2047⟩,(R u60 Z3060 60)⟩,⟨⟨Z525,Z5077,Z525,Z525⟩,⟨Z1400,Z5996,Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3462⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5229,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1499 93),Z6224,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4378,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1024,(R (R Z5453 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1823,(R Z6448 u64 64),Z1823,Z1823⟩,Z2840⟩,⟨⟨Z343,Z4947,Z343,Z343⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5670,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u106 Z2177 106),(R Z6712 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z557,Z5109,Z557,Z557⟩,⟨(R u60 Z1422 60),Z6046,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7351,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5271,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4491,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5504,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,Z6542,Z1839,Z1839⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u65 Z434 65),Z4977,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨Z2217,(R (R Z6791 u16 16) u80 80),Z2217,Z2217⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z580,Z5146,Z580,Z580⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7417 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3633⟩,⟨⟨Z926,(R (R Z5326 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2647,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4195,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z5363,Z983,Z983⟩,⟨(R (R Z1733 u38 38) u42 42),Z6360,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R Z2757 u38 38)⟩,⟨⟨(R Z193 u72 72),(R (R Z4690 u63 63) u127 127),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1148,(R (R Z5550 u63 63) u127 127),Z1148,Z1148⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R Z6598 u64 64),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u106 Z500 106),(R (R Z5053 u63 63) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5958,Z1369,Z1369⟩,⟨(R u60 Z2261 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3422⟩,⟨⟨(R Z616 u80 80),Z5203,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),Z6160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1002 24),Z5420,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z1797 103),Z6412,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2787⟩,⟨⟨(R u102 Z292 102),Z4909,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1202 24),(R (R Z5616 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6644,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z541,Z5086,Z541,Z541⟩,⟨Z1408,Z6008,Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R Z745 u16 16),Z5242,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2554 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4418 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,Z5460,Z1031,Z1031⟩,⟨Z1827,(R Z6504 u104 104),Z1827,Z1827⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z347 u72 72),Z4955,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6764 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3206⟩,⟨⟨Z561,(R (R Z5114 u63 63) u127 127),Z561,Z561⟩,⟨Z1427,Z6058,Z1427,Z1427⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7400 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3575⟩,⟨⟨Z883,(R (R Z5306 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1535 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),(R Z7565 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4512 u63 63) u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u24 Z1107 24),Z5516,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1847,Z6552,Z1847,Z1847⟩,(R u113 Z2927 113)⟩,⟨⟨Z459,Z4997,Z459,Z459⟩,⟨Z1335,Z5774,Z1335,Z1335⟩,⟨Z2225,(R (R Z6886 u16 16) u80 80),Z2225,Z2225⟩,Z3323⟩,⟨⟨(R Z588 u16 16),(R (R Z5156 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,Z6108,Z1456,Z1456⟩,⟨(R u49 Z2497 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3644⟩,⟨⟨Z933,Z5334,Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6324 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2661,(R (R Z4118 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27058 ok27058)
