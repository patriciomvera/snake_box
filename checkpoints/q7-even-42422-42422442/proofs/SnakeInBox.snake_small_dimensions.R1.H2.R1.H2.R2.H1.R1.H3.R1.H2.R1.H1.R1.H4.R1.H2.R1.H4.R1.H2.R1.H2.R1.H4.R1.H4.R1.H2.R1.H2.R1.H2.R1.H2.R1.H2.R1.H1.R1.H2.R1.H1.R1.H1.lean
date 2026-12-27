import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 114360215797796) (lf 57349)) (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 900805694897848348) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 16845488142) (lf 1663131) (lf 1663131))) (node (node (lf 22541129293831) (lf 3195205) (lf 8707691956389057855526) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 15033172003) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12953559225) (lf 8264952085320225423400) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480967) (lf 3506553) (lf 1108013059601662040) (lf 10671480967)) (node (lf 16040452263) (lf 1135006070465789968) (lf 16040452263) (lf 16040452263)) (node (lf 114912455614601) (lf 11543642156) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930162339885) (lf 1153003977105915912) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118207768879251) (lf 774708756574732316) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 98966247473176) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482309) (lf 109964048269376) (lf 16443482309) (lf 16443482309)) (node (lf 7986913369) (lf 747674509863337996) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3473693) (lf 12348751928) (lf 1335443)) (node (lf 1400995) (lf 12080144436) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 7895963155152276619294) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1044920335768289302) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111941) (lf 3539277) (lf 8560226100085774745656) (lf 110512261111941)) (node (lf 128105521160357) (lf 819738698689216528) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940559313576148996) (lf 8265105207707556298792) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 94560953065488) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7516815376) (lf 1466419) (lf 1466419)) (node (lf 59928551710733) (lf 963865983540887598) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 7674674271766769500168) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551489900690) (lf 107212853608476) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 123155503644696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 123158724870216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007723) (lf 8559964868217642598414) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 129755660517446) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 963875879145439267) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 15570526312) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3440993) (lf 1153055657374416952) (lf 1155085)) (node (lf 1417261) (lf 1134992876326060048) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 810742496027377708) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 138002668650576) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268876947) (lf 1335312) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 85772107743256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845521) (lf 8265006135112823734324) (lf 16040845521) (lf 16040845521)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573011789929414664) (lf 1134993975838007326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542169) (lf 8264898035527627112476) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 1135030259722092640) (lf 6510288983) (lf 6510288983)) (node (lf 17249042656) (lf 9076626824669780443150) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 134155988795496) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 13423370312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 963857189192777758) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 891802896575283236) (lf 1876163) (lf 1876163))) (node (node (lf 85771370446980) (lf 3162479) (lf 1153052359644790852) (lf 85771370446980)) (node (lf 15906218125) (lf 864785690750451728) (lf 15906218125) (lf 15906218125)) (node (lf 48933703852101) (lf 9298023798844391161900) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541313192) (lf 140753058881640) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 17044108140563) (lf 963853888912908312) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 6420241640352802766872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 12080513076) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513980596) (lf 81373255860236) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 878301994438541356) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 95667980976156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 1044920334828765192) (lf 1007711) (lf 1007711)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 17181212708) (lf 1106053)) (node (lf 10551960982613777399822) (lf 963877534318641198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 1008892084881031196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1130512367651176462) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133852274697) (lf 3342661) (lf 1153030367398641702) (lf 40133852274697)) (node (lf 92919941079177) (lf 138546787516483) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 819747498674798632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3375485) (lf 1108019656671527000) (lf 9346855575561)) (node (lf 96218744414351) (lf 1135007169977434128) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 819750794793762862) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 107761266884616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615582834823) (lf 878301993364799516) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 7896071238244798824472) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184259268) (lf 12885524544) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986683961) (lf 7305793435686459179020) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3408159) (lf 135252279214136) (lf 872488965)) (node (lf 55528894308389) (lf 900819991971561526) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548349) (lf 6715389548831227346974) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 12349300792) (lf 1843423) (lf 1843423))) (node (node (lf 900812293645844612) (lf 3424599) (lf 1062950674377670712) (lf 900812293645844612)) (node (lf 15637749897) (lf 1008889885857349648) (lf 15637749897) (lf 15637749897)) (node (lf 15369543813) (lf 123156577386536) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 109955995164688) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 123152819290128) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 117659421818926) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 1153022668803866632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 10469269532) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 117655261069388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 101164599672846) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 127557308317776) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1135012667535654947) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 864777994974527518) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 15973179502) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3539297) (lf 8560181070686570725444) (lf 42333143932939)) (node (lf 11068532857727317475340) (lf 86866519113744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 9297969755648862617644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 127553751547992) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573477) (lf 7895918115857467949080) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040648847) (lf 109963242962996) (lf 16040648847) (lf 16040648847)) (node (lf 8389566579) (lf 1153035862943596552) (lf 8389566579) (lf 8389566579))) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 698140414741495816) (lf 5973401625) (lf 5973401625)) (node (lf 17248813248) (lf 9076842997451894620174) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 17181802604) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 123158389325900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 1134993975838375966) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3342703) (lf 8560226107782356140102) (lf 1171471)) (node (lf 1433647) (lf 94565516541968) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 109962706092076) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 1134996726496591896) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 774702706307989528) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 7896107283534492270646) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798679) (lf 101164465455116) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 107213927055404) (lf 1286173) (lf 1286173)) (node (lf 864792845495992488) (lf 810733702350274588) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 1107970729612066824) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 11140792358) (lf 1597573)) (node (lf 999903581552459918) (lf 13087653934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 8265105201110486532124) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1130504671472320532) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605869319544422404) (lf 3260743) (lf 9076843010646034153510) (lf 79791760605869319544422404)) (node (lf 15637749927) (lf 1597552) (lf 15637749927) (lf 15637749927)) (node (lf 680003) (lf 8265006128515753967656) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445))) (node (node (lf 1224988445433233416) (lf 3473789) (lf 1153055660864077932) (lf 1224988445433233416)) (node (lf 12953444525) (lf 105560632983568) (lf 12953444525) (lf 12953444525)) (node (lf 1044945627757707400) (lf 100067235512366) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 127552476479496) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118208171532435) (lf 900827138327379996) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 963853888912982040) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269451923604) (lf 9298167925027583557696) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7047159865) (lf 891789697939456012) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 13154058308) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1135007172595253302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 7895981169550786134046) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 16845930564) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3277145) (lf 8707908139066776682552) (lf 1138699)) (node (lf 7181033515) (lf 774704900767711248) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 6641611587432091074604) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465157) (lf 123151745310736) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 917520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947084) (lf 11677859886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792662171728) (lf 8560172030501967134728) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31337759301641) (lf 774708756708950046) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 711654508132024348) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 15033172044) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050138345532) (lf 9530179598) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3457325) (lf 17181573200) (lf 1105927)) (node (lf 56628540203047) (lf 12886237248) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 9298023791147809767454) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 16846340214) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217707533) (lf 3342691) (lf 936856480538820676) (lf 42334217707533)) (node (lf 11611234445) (lf 819747494782369808) (lf 11611234445) (lf 11611234445)) (node (lf 57729259987013) (lf 7896026213243641315372) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 138005084799064) (lf 7584161833) (lf 7584161833))) (node (node (lf 10268876933) (lf 810737553325326360) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 6420223625954293252120) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159822) (lf 1135006070465986612) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724936101522781798452) (lf 1107960283043397640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 828746454143238280) (lf 1008913530189774888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 8264916049926136627228) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 747682759421771784) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 114359142055956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 17181868148) (lf 11208351879)) (node (lf 57727112241189) (lf 1335372) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 8264916056523206393896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1130538757407031332) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 3506545) (lf 1107994367903858758) (lf 25840603766799)) (node (lf 11142112669538808283150) (lf 864786790262095888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874249) (lf 11543347244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327047) (lf 10939990040) (lf 30238650327047) (lf 30238650327047)) (node (lf 30239992635415) (lf 9297942723055982067736) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206729) (lf 117659958689846) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 9395961868) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606860) (lf 94568939651116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845361676440) (lf 100066027552796) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 10403020812) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 7674674279463350894614) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 17181229094) (lf 1597575)) (node (lf 352291) (lf 963869282075697204) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 9298167905236374257692) (lf 1564827) (lf 1564827)) (node (lf 2072797) (lf 1130538756333289492) (lf 2072797) (lf 2072797))) (node (node (lf 110511187370119) (lf 3539273) (lf 8707746009480191049784) (lf 110511187370119)) (node (lf 12416524453) (lf 702645106632753168) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 963862685006004264) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1044936279022436408) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 107212584452112) (lf 1204243) (lf 1204243)) (node (lf 11678351528) (lf 1008916274136809488) (lf 11678351528) (lf 11678351528)) (node (lf 7181279307) (lf 105564793733166) (lf 7181279307) (lf 7181279307)) (node (lf 62129856929839) (lf 1153011673687425032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782210711) (lf 963859940924637212) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 8265105198911463276568) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 138551351017536) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1062926485121859596) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 17181474884) (lf 4630683653)) (node (lf 99517145063557) (lf 900825489529700416) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 720923) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3539291) (lf 8781713129760258621496) (lf 13624254603)) (node (lf 15772000427) (lf 864776894657298448) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 783720900679024684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182836931262867980292) (lf 138546786885648) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 6420169582758764707864) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415695) (lf 8264961099116549947444) (lf 14027415695) (lf 14027415695)) (node (lf 7852679219) (lf 7674737322161552801800) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945329673) (lf 86866519416862) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 86871887822876) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 9298167937122211463254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345000124) (lf 17181032462) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 16509747288) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 109958679560259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 963857187447865374) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 1062957271447437380) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 11274616848) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 864785691555921964) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1130534363923857512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12147990677) (lf 878307490654584856) (lf 12147990677) (lf 12147990677)) (node (lf 134702859460757) (lf 7379454317788934766616) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 117659824472116) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 1153052355618258952) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165338640520) (lf 783720896249823267) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719529) (lf 7084333436405832597532) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 1130511267736879112) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 135249863294996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 1153029267752779812) (lf 13356032135)) (node (lf 31338833158153) (lf 14362632278) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926223028280) (lf 783718701655769128) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3252619) (lf 1107999865461997648) (lf 96217938911371)) (node (lf 11745452175) (lf 11677319184) (lf 11745452175) (lf 11745452175)) (node (lf 114912455614661) (lf 1008900882047959084) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722662957) (lf 1152999579059339272) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 84023517438318590189256710) (lf 711654507528044572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 810731500911099928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728659) (lf 1135007169977909302) (lf 1728659) (lf 1728659)) (node (lf 1112522164304265398) (lf 134149814779916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 1135001672419401772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 8265006121918684200988) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 1153022669743390742) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 11006574628) (lf 155653)) (node (lf 10551816850382935736334) (lf 819750800632234030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007679) (lf 9298059818845317169180) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40133315338247) (lf 3227973) (lf 9076626837863919976486) (lf 40133315338247)) (node (lf 10920940896786378424328) (lf 15033720928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 141300197728441) (lf 98967321215016) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 3539321) (lf 140753058463832) (lf 11745222791)) (node (lf 12819226767) (lf 12080021520) (lf 12819226767) (lf 12819226767)) (node (lf 128106595147913) (lf 138550008840236) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 90169080578056) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301511) (lf 878296495806578716) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7084369463003828371480) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832672917) (lf 963875879145537600) (lf 14832672917) (lf 14832672917)) (node (lf 7986913337) (lf 7231952416195958210572) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3490077) (lf 127555697705016) (lf 1597587)) (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 2056363) (lf 8264898036627138740254) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 11007123492) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261243017) (lf 3244369) (lf 8707800052675719594040) (lf 110512261243017)) (node (lf 128104447385737) (lf 864774695634010128) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940561512599404548) (lf 963862686750916648) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 107213926793232) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 138546787221520) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 95665028431918) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 828737104132898824) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 1134996726765027356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 1134990677303492632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 13422690376) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 1153003977508569102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 135253218738246) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 963875879145463872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 8264961087021922041886) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 16846225512) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740152582155) (lf 3473761) (lf 1153056756886061112) (lf 24740152582155)) (node (lf 59926403915789) (lf 10469212176) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 7896017206044386557996) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1130531063778312272) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 548880) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 6198817661073102192664) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 105565196386356) (lf 16040730767) (lf 16040730767)) (node (lf 16577880243) (lf 1153030365385375752) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 1135014319085289502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 756690506821730332) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 15033303136) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042624) (lf 1044913185855569934) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 135255500439656) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 117660831105100) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131))) (node (node (lf 94567463469188) (lf 3211631) (lf 1153055658179723332) (lf 94567463469188)) (node (lf 130304812884133) (lf 900814488306286608) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 105564659515436) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108407095464) (lf 140754334580840) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 47830433718291) (lf 963877532842246168) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 6641602569237720039448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 138550545711156) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 864785697394393132) (lf 1302683) (lf 1302683)) (node (lf 101716973658265) (lf 7379508363183486566428) (lf 101716973658265) (lf 101716973658265)) (node (lf 778267) (lf 1130531058946473992) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 101166210285606) (lf 1138821)) (node (lf 855771350710796430) (lf 107214061568046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 85769423781916) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1044920335231418382) (lf 6510321693) (lf 6510321693))) (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 1044926379995103270) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 138551552344176) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 100066832859176) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 140748629696550) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3391869) (lf 9076897090125446414440) (lf 44531361898509)) (node (lf 131403384938639) (lf 12214255632) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 7896026214343152943150) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879239) (lf 864780749122306076) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 8265006119719660945432) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960373522580) (lf 8265105220901695832128) (lf 120960373522580) (lf 120960373522580)) (node (lf 7852597337) (lf 882782498684698636) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 17181376568) (lf 1409359877)) (node (lf 55528894341157) (lf 963870381587324982) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 12349038648) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 1098979471933505592) (lf 7379454317793297612932)) (node (lf 1400875) (lf 1134990677302771728) (lf 1400875) (lf 1400875)) (node (lf 1026930679425286276) (lf 1134999473396514856) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 107762542116932) (lf 7449927719) (lf 7449927719))) (node (node (lf 29138736029715) (lf 13086851088) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 1135030259721961488) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 1008901981559586862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 7305793433487435923464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13745439023113) (lf 10940022812) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 6715326497336932417564) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 14362001484) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675347548) (lf 107761669537806) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 129756331606096) (lf 11074183301)) (node (lf 1368103) (lf 1135012667535679552) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 16509747227) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740152582149) (lf 3162467) (lf 8707755023276515573828) (lf 24740152582149)) (node (lf 11068532865973856059404) (lf 86868935032848) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 138004279394392) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516339658901) (lf 711652308504789016) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 8264852997332330070040) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978771065159878) (lf 963869282075770932) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7852679221) (lf 1044909887320686600) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094462613) (lf 774711505823563816) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 6715389547731715719196) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 10402988040) (lf 6510288969) (lf 6510288969)) (node (lf 141304157438144) (lf 1153051256509267982) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 135255903092846) (lf 11208302727)) (node (lf 1384489) (lf 13087146060) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 10604118046) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 3408241) (lf 1044943972181147718) (lf 17043571204107)) (node (lf 25841409253391) (lf 1135001672419213328) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 963864884029259820) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1130538762373087342) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 1134990677303123992) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192721) (lf 109963377180726) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020865789331144716) (lf 963864884028997667) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 9297969746852769595420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 1130538755527983112) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 135249997512726) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 127554489745446) (lf 1138823)) (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 963856089681149980) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 1130512368053829652) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869320014209030) (lf 3293511) (lf 1153049059096592422) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 16912769148) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023080250851340) (lf 3506557) (lf 1153056760912593012) (lf 1225023080250851340)) (node (lf 12953444521) (lf 1135012667535654928) (lf 12953444521) (lf 12953444521)) (node (lf 1044949476249747592) (lf 864786791067549742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371817644) (lf 129751499767816) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 118209782145171) (lf 89620667269148) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 83570400526360) (lf 135801968418967) (lf 135801968418967)) (node (lf 134155184144532) (lf 123158187999296) (lf 134155184144532) (lf 134155184144532)) (node (lf 1693418338862825560) (lf 8560181039900245147660) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 127556503011396) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 12215148598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 13288824902) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3359067) (lf 9003056044246666379320) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 783712100156669968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664485213765386246) (lf 6715398563727063498796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 138001997561926) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 123158389325840) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 16912449552) (lf 1482805) (lf 1482805)) (node (lf 100344827939107644646129676) (lf 138550143057966) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657386792662138960) (lf 8707745983091911983112) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48929945346057) (lf 819744752982736926) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558569) (lf 7895918118056491204636) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 917580) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 127552879132686) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 15570108504) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 12885450816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 2097307) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 24740957888517) (lf 3178857) (lf 8560226106682844512324) (lf 24740957888517)) (node (lf 15906218155) (lf 864783491727163408) (lf 15906218155) (lf 15906218155)) (node (lf 40136939708425) (lf 9297978762848117375020) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 138005219033176) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147957909) (lf 810731500307120152) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 6641584554839210524696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065127054) (lf 12080218164) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980549875) (lf 140746615881736) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122707067016) (lf 107213658914856) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719541) (lf 774704905331245084) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438467608) (lf 1130494775062216712) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3219847) (lf 9932832788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 17181884534) (lf 13355835527)) (node (lf 31338833174537) (lf 622659) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 774711502401011752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 140748495478820) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750411) (lf 3539313) (lf 8707908146763358076998) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 95662612267024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333745161) (lf 8265105209906579554348) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 630578720528236552) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47830836371463) (lf 10201096216) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633159703) (lf 95667712540696) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034097864) (lf 1008906379606097974) (lf 15034097864) (lf 15034097864)) (node (lf 135805928259798) (lf 127552744914956) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 103914386137229) (lf 107213927350316) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 7379562406379015110684) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 16845471756) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 828744800714293270) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 107764488110136) (lf 1204363)) (node (lf 417827) (lf 1008913530995081268) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 123155772080156) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 738675561106538518) (lf 1810589) (lf 1810589))) (node (node (lf 110512261111943) (lf 3391821) (lf 7674737348549831868472) (lf 110512261111943)) (node (lf 11342749833) (lf 711652306021711888) (lf 11342749833) (lf 11342749833)) (node (lf 1613893) (lf 92366493548584) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 107212852920336) (lf 1543675923) (lf 1543675923)) (node (lf 12886327468) (lf 1135017065582231568) (lf 12886327468) (lf 12886327468)) (node (lf 5167996939) (lf 900815588086579246) (lf 5167996939) (lf 5167996939)) (node (lf 62129856897071) (lf 8707610875103090622472) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782145159) (lf 1008913529384468508) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 963853890657894424) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1135017065582264392) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 1107962482066653196) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 114362497499206) (lf 4630814725)) (node (lf 125906229469349) (lf 105564055633984) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107757) (lf 95668115193886) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1269848) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3318163) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 11745452171) (lf 900805692213133328) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 9297942734051098345516) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931263069331460) (lf 138546787147792) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864341) (lf 702645109854011416) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966988999) (lf 100067638165556) (lf 14966988999) (lf 14966988999)) (node (lf 7986896947) (lf 891787498916200456) (lf 7986896947) (lf 7986896947))) (node (node (lf 48932092846101) (lf 107212987531294) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655849) (lf 6346436651858344083484) (lf 3825655849) (lf 3825655849)) (node (lf 1108003719927611542) (lf 123159664394326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513899808129212) (lf 1153012773601722382) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 2097240) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 109964249923656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 86868935409694) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 828752501791981604) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3359083) (lf 1098986069003272260) (lf 95118293049483)) (node (lf 15906218149) (lf 783720896249823248) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745223) (lf 7896071249239915102252) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542568) (lf 1130537662458789992) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12147925125) (lf 900803493190197272) (lf 12147925125) (lf 12147925125)) (node (lf 134702322458773) (lf 7895963151853741735960) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 1008905280094470196) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664461493) (lf 1153055654153191432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165338624136) (lf 783720904101576748) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288719513) (lf 783712102170083356) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1130512367248523272) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 17181081620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 1107975676206186532) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 14362001475) (lf 57728185999397) (lf 57728185999397)) (node (lf 175926223011896) (lf 95668786282536) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3375481) (lf 140751447720016) (lf 10671480971)) (node (lf 16040452267) (lf 900818886352863248) (lf 16040452267) (lf 16040452267)) (node (lf 128106595147973) (lf 9298167914032467279916) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 81372987424776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84023517546404981246148614) (lf 878288799225069596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 7896017195049270280216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 12214730806) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 135249326424076) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 990895282651873428) (lf 1135014320024813612) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007677) (lf 9298023790048298139676) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 140747555405846) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 127554355527716) (lf 155659)) (node (lf 10551960965571011592206) (lf 864786790262095907) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 109961632350236) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130493675953225742) (lf 1810525) (lf 1810525))) (node (node (lf 13745036271621) (lf 3260741) (lf 1153022670817132582) (lf 13745036271621)) (node (lf 11342766245) (lf 15033172035) (lf 11342766245) (lf 11342766245)) (node (lf 17248559293) (lf 7084369471799921393704) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3187075) (lf 1099008059235991640) (lf 11745353871)) (node (lf 16040583343) (lf 100060658843664) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035269) (lf 98967723868206) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630988) (lf 91268592222216) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985504407) (lf 819744752848519196) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 8264961083723387158552) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443482261) (lf 105560633081920) (lf 16443482261) (lf 16443482261)) (node (lf 7986815065) (lf 7674674273965792755724) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 1351717) (lf 864791188308672547) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 756691606333358110) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 11141341222) (lf 6376054815) (lf 6376054815))) (node (node (lf 756688309476966532) (lf 3359063) (lf 8781587028970692018232) (lf 756688309476966532)) (node (lf 12416524425) (lf 900803493189845008) (lf 12416524425) (lf 12416524425)) (node (lf 15369576645) (lf 117659019165736) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 100059182293008) (lf 14161207443) (lf 14161207443)) (node (lf 7717969971) (lf 622608) (lf 7717969971) (lf 7717969971)) (node (lf 44535388872717) (lf 11677564974) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 8560117987306438590472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900678) (lf 1134992876326379548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 10201464856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 138551887888456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 17181491270) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1008911876090257472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 100066161770526) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 15838961772) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42332338626571) (lf 3490145) (lf 7674737355146901635140) (lf 42332338626571)) (node (lf 11068316684945203691532) (lf 774706000279355408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430036103) (lf 8264952087519248678956) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1130537660848177232) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 1597456) (lf 10537312403) (lf 10537312403)) (node (lf 101716973740181) (lf 6346391613663047041048) (lf 101716973740181) (lf 101716973740181)) (node (lf 13624729743) (lf 8265042163909842763828) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 936823495189987336) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028832560988168) (lf 10940039198) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 92369446043676) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 138553498501216) (lf 5973401673) (lf 5973401673)) (node (lf 141304157438144) (lf 1107963581578280974) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 17181769832) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 123156241842252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 1008893185466564638) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 137999715860516) (lf 1925351) (lf 1925351))) (node (node (lf 94568470126730) (lf 3244399) (lf 1153056757691367492) (lf 94568470126730)) (node (lf 130303739076749) (lf 94563100622864) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 900814488574951468) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 140754334613612) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140551) (lf 1008913529116033048) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 7895981166252251250712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 7896071254737473241142) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896983) (lf 90169349013516) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269907) (lf 864785690951942188) (lf 1269907) (lf 1269907)) (node (lf 106115288604825) (lf 810733699934355484) (lf 106115288604825) (lf 106115288604825)) (node (lf 104576584825608356753915930) (lf 1098963530357309448) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 108862791794726) (lf 1204357)) (node (lf 999886538786652302) (lf 11678277678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 1134992876326453276) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 10403086356) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 1107976775717814310) (lf 79791760533807327459983364)) (node (lf 12416524455) (lf 1335408) (lf 12416524455) (lf 12416524455)) (node (lf 581699) (lf 7379562412976084877352) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3416479) (lf 1153055660595642472) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 105558217064464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747652) (lf 8264961095818015064110) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 138554371817700) (lf 114358336749576) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 118209782161559) (lf 864776894858919964) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 105563317338136) (lf 135802102669463) (lf 135802102669463)) (node (lf 134155184259220) (lf 963875880890449984) (lf 134155184259220) (lf 134155184259220)) (node (lf 7852597305) (lf 8560172032700990390284) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 108864805060676) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 100066497790006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 7379472335485979164702) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 16845832248) (lf 1827031) (lf 1827031))) (node (node (lf 900812294652502150) (lf 3539287) (lf 1107986671322464312) (lf 900812294652502150)) (node (lf 3154485291) (lf 10200743952) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 11275206696) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 138001863344196) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 117653516083216) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 15033171984) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 123156980039726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695761) (lf 7674728314962298044424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 10469531676) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 7084261378811794538524) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 123152819290188) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 108861181181966) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 130855843250256) (lf 13221666949)) (node (lf 30239724216359) (lf 1135014321366990912) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 8265006123018195828766) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 16510050422) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740957921293) (lf 3195235) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 1134993975837704208) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453701) (lf 7084369473998944649260) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161893) (lf 130852286480472) (lf 7584161893) (lf 7584161893))) (node (node (lf 10537345173) (lf 774708756306296856) (lf 10537345173) (lf 10537345173)) (node (lf 103916265447589) (lf 9297870665461944008728) (lf 103916265447589) (lf 103916265447589)) (node (lf 999913480043151502) (lf 1008905279020564532) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389566517) (lf 1062924286098604040) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 878296496611885096) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543145) (lf 7084324429206577840156) (lf 4362543145) (lf 4362543145)) (node (lf 53332287234073) (lf 16845438984) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 17181818990) (lf 13355786375)) (node (lf 31338833174565) (lf 138546787221571) (lf 31338833174565) (lf 31338833174565)) (node (lf 864796144030826654) (lf 138549069316126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204103) (lf 3457393) (lf 1062958370959065158) (lf 17043571204103)) (node (lf 61027123585063) (lf 11543085072) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333810761) (lf 1008900880974053420) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1130538762775740532) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 1135014318682636312) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 7895990173451506008088) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716465226405969936) (lf 100063074943030) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 833265998702641304) (lf 98966515908636) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056413) (lf 140754333794312) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 17181098006) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 129753513033766) (lf 1204359)) (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 117658213859356) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 137998642118676) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869320014209028) (lf 3342663) (lf 7674728341350577111096) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 16912449603) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 101165472350264) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851336) (lf 3539325) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953428137) (lf 12885426192) (lf 12953428137) (lf 12953428137)) (node (lf 1044949476249731208) (lf 7896071250339426730030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371768492) (lf 135249057988616) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 100615985488007) (lf 85767007789084) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 1134990677303197720) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1135012667536048192) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 936825694213242892) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 129755526299716) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 12214362166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 13288562758) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9597722763) (lf 3391835) (lf 9076843020541638803512) (lf 9597722763)) (node (lf 11745468587) (lf 810733698323546128) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 7084333445201925619756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182836931263069331474) (lf 7516741648) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 29140480991253) (lf 5829873772398985314328) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114897932) (lf 7084369478396991160372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657386792527921232) (lf 9002893888271801679880) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 48932092846103) (lf 864780749256523806) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558553) (lf 711654510547943452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 16912449612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 129751902421006) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543577607) (lf 3522861) (lf 15972810840) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 13087801408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 9298059819944828796958) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 2097403) (lf 843877) (lf 843877))) (node (node (lf 42333143932933) (lf 3211625) (lf 1153035866970128452) (lf 42333143932933)) (node (lf 130303739125925) (lf 900812289282998288) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852103) (lf 100067101294636) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 17181925464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 6715371531134182948888) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770662473870) (lf 8265105214304626065460) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104664576181) (lf 8707908112678497615880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101165338640532) (lf 11275624488) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974313) (lf 9297933718055750565916) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 828747552714588168) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 127553281785876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 1153012775078117412) (lf 11208417415)) (node (lf 57728185999399) (lf 1597516) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702584) (lf 9297933724652820332584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 140754334023716) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750407) (lf 3178869) (lf 1153055658313941062) (lf 25840603750407)) (node (lf 11142328850567594852366) (lf 1008901980485435408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99135754527527676485877828) (lf 963864885774172204) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 59930564993069) (lf 5534662808028219293704) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 6715425574329711493144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761491) (lf 9298167919530025418806) (lf 1761491) (lf 1761491)) (node (lf 135805928259766) (lf 129751768203276) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 121506572181645) (lf 1135001672419213347) (lf 121506572181645) (lf 121506572181645)) (node (lf 499763) (lf 864776895462899740) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 828747552983023628) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 8560117995003019984918) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 108863999754296) (lf 1335435)) (node (lf 1351843) (lf 1135006070465912884) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 10469900316) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 1130512368188047382) (lf 16980353181) (lf 16980353181))) (node (node (lf 92919001325701) (lf 3457357) (lf 891813887195267128) (lf 92919001325701)) (node (lf 15637749925) (lf 756688302966505488) (lf 15637749925) (lf 15637749925)) (node (lf 11953832472922519257092) (lf 1134999473396219944) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 107212987154448) (lf 10134659219) (lf 10134659219)) (node (lf 12886327464) (lf 13422362640) (lf 12886327464) (lf 12886327464)) (node (lf 1925323) (lf 9298059828740921819182) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 1153012773199069192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6715326495144419672198) (lf 89620667564060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 117657945423896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 13422395464) (lf 65426781003799) (lf 65426781003799)) (node (lf 1024123) (lf 82472901722126) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 13288276038) (lf 9463472261)) (node (lf 99517413499013) (lf 105558217089088) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 7379508364282998194206) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 1007704) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 3375457) (lf 1153051259327840312) (lf 13624270987)) (node (lf 15772016811) (lf 85767007469584) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 95669054717996) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 138551552344080) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730823) (lf 864790089602433076) (lf 16040730823) (lf 16040730823)) (node (lf 16577896691) (lf 8560181037701221892104) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 963877533244899358) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 6715371533333206204444) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553853078) (lf 14362214486) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9335178535360133824700) (lf 828740402667782158) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 129757942218856) (lf 2617368583)) (node (lf 100617059377319) (lf 13423108168) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 1134993975838081054) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130504672546062372) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3244397) (lf 140750642413636) (lf 95118293049477)) (node (lf 12684992653) (lf 810742494416699408) (lf 12684992653) (lf 12684992653)) (node (lf 48933166964745) (lf 8265006130714777223212) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 1108013062084804712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6641530511650192507012) (lf 83567984533528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 8264898033328603856920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 123157382692916) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549813) (lf 1153056753664835592) (lf 16980549813) (lf 16980549813))) (node (node (lf 237595) (lf 810742501865848876) (lf 237595) (lf 237595)) (node (lf 101717107875993) (lf 7895990175650529263644) (lf 101717107875993) (lf 101717107875993)) (node (lf 778323) (lf 85221278679048) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1153051256911921172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1153049058962374692) (lf 1122313)) (node (lf 57727112224777) (lf 14362894422) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 6715425583125804515368) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 137999850078246) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3424633) (lf 1062977062656868440) (lf 11745222795)) (node (lf 12819226791) (lf 98961147199504) (lf 12819226791) (lf 12819226791)) (node (lf 110514274869385) (lf 123156845821996) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 82472499068936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301523) (lf 756694358065217564) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 8264952076524132401176) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443400389) (lf 138550679928886) (lf 16443400389) (lf 16443400389)) (node (lf 1112522164304265398) (lf 17181016076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 11544059948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 105563585773596) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130484879860072462) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 91270471270436) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 135250937036836) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 95668450983982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007659) (lf 963856087936237596) (lf 1007659) (lf 1007659)) (node (lf 6510321741) (lf 828747553117241358) (lf 6510321741) (lf 6510321741))) (node (node (lf 22541666230281) (lf 3293509) (lf 1153029267886997542) (lf 22541666230281)) (node (lf 101716168335525) (lf 15033983072) (lf 101716168335525) (lf 101716168335525)) (node (lf 17248559289) (lf 8264961092519480180776) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3219847) (lf 140753326932056) (lf 783713206178758790)) (node (lf 16040452239) (lf 1008906378532012048) (lf 16040452239) (lf 16040452239)) (node (lf 114912455598217) (lf 7084369475098456277038) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 101164197019656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171548823) (lf 819740898585133084) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 100065759117336) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443285653) (lf 1135012667535753280) (lf 16443285653) (lf 16443285653)) (node (lf 7986815033) (lf 8707691942095406694412) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3359007) (lf 134152767569976) (lf 1089541)) (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 92369580261406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 16845684774) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3408215) (lf 1044936275599753272) (lf 900803497552822404)) (node (lf 15637881001) (lf 963853888912556048) (lf 15637881001) (lf 15637881001)) (node (lf 13490495621) (lf 1008898683024703528) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 140754334187576) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 107214597963792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 14362001424) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 963865985285799982) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551422750854) (lf 1135014318951071772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 138548666662936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 1008923970718318668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 13959364688) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 105564055928896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 7379562407478526738462) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 16846258284) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 3514795) (lf 891820484265033796) (lf 24740957888523)) (node (lf 11068532865973856059428) (lf 864777994168942608) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503777927) (lf 810742498443296812) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1130538760359821392) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 734172511369134104) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 711652309108768792) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966907023) (lf 900818889037381684) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 10603749406) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825639465) (lf 6420241642551826022428) (lf 3825639465) (lf 3825639465)) (node (lf 48934106505241) (lf 16912449648) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 140747018534926) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 135255768875116) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 123151745384515) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1044925283906158628) (lf 1990887) (lf 1990887))) (node (node (lf 94568470126724) (lf 3285391) (lf 936857580050448454) (lf 94568470126724)) (node (lf 8707709974640019669132) (lf 1008900880973791248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 9298059827641410191404) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 1099009161364930670) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 30238650343447) (lf 83570400452632) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 8264916047727113371672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 105565330604086) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896951) (lf 91268860657676) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 94568939356204) (lf 1269899) (lf 1269899)) (node (lf 7084382990303170461848) (lf 8264952078723155656732) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 10067050518) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 114360350015526) (lf 1335429)) (node (lf 999903581552459926) (lf 11677491246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 10469605404) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 828747553519894548) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 8707908129171172032550) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 917571) (lf 11342766217) (lf 11342766217)) (node (lf 614467) (lf 864783492532666408) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3441021) (lf 1153056760107286632) (lf 44531361882121)) (node (lf 11745468585) (lf 1008911876090232848) (lf 11745468585) (lf 11745468585)) (node (lf 936859236700815496) (lf 819750797209681966) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930598572) (lf 9127526408) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985488019) (lf 900809546141335580) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 109961363914776) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154513055892) (lf 117660629778496) (lf 134154513055892) (lf 134154513055892)) (node (lf 7852466233) (lf 9002893890470824935436) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 114362363281476) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 107214598438966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 774706002426953758) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 13154607172) (lf 14967038111) (lf 14967038111))) (node (node (lf 900812294652502148) (lf 3211609) (lf 140749837107256) (lf 900812294652502148)) (node (lf 7181017131) (lf 711654505045000208) (lf 7181017131) (lf 7181017131)) (node (lf 56630687899719) (lf 138549740404776) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 117660831105040) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 138546787516432) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 1135002771931398190) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657386792662171752) (lf 882780299661443080) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 48929945346069) (lf 13087506460) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 7379409283991684235292) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 1135030259721961548) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675216444) (lf 114358739402766) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 135253889826896) (lf 13221798021)) (node (lf 30239724199943) (lf 12885426211) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980091053) (lf 864777997390446622) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 16509788278) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143965709) (lf 3309923) (lf 1153030369411907652) (lf 42333143965709)) (node (lf 11611234469) (lf 10603446288) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964805) (lf 819749695282135084) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 138004682096728) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190661) (lf 774702703288090648) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859493557) (lf 86871619387416) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071971074081079438) (lf 98963563315252) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852564533) (lf 1098953083654438920) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 878297596123529256) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 7895981168451274506268) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 738675560167014408) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 101165002326036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 135256305746036) (lf 10134610055)) (node (lf 22542605918217) (lf 138551552344140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 774711499985092648) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130537657895387172) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226311) (lf 3482023) (lf 1098987168514900038) (lf 25839664226311)) (node (lf 61026049777679) (lf 819750793317302288) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852041) (lf 1135001672419475500) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 140754334695542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 10200834072) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 8264925054926368129048) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078722576) (lf 12214435894) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 135805995245751) (lf 114358605185036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606868) (lf 1008900880973979692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495894168) (lf 7084369465202851627036) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810587) (lf 1130484879725854732) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 7305739397988488773654) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 135251071254566) (lf 1335431)) (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 1008892085954936860) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130534358286712852) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001325703) (lf 3457353) (lf 8560172056890246201400) (lf 92919001325703)) (node (lf 128104447402121) (lf 16913031292) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 109962437656616) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 138001058037816) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250834952) (lf 3383707) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105564794618024) (lf 109956263641104) (lf 105564794618024) (lf 105564794618024)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 17180983304) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 107212853313564) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322663) (lf 10201169944) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 12885819456) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 1044912086343942156) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 135253084520516) (lf 2483200005)) (node (lf 99517413531813) (lf 13087719478) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 7895990176750040891422) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 16845946950) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476770955) (lf 3490139) (lf 1153049060304551992) (lf 11476770955)) (node (lf 11611234443) (lf 819740897712504848) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182836929063844724740) (lf 13087146000) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 6346382606463792283672) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415751) (lf 7379517383576880857140) (lf 14027415751) (lf 14027415751)) (node (lf 7986913395) (lf 1153029265873731592) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 89620801486878) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 9297870667660967264284) (lf 4362543159) (lf 4362543159)) (node (lf 999917328870719638) (lf 1008923971792142422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 135249460641806) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 16375513176) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 747687708499165220) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3309929) (lf 1044942872669519940) (lf 42334217805837)) (node (lf 12684992677) (lf 1008898681950502928) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874311) (lf 7379562415175108132908) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 1071984265065775208) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10537312389) (lf 864780748853870616) (lf 10537312389) (lf 10537312389)) (node (lf 134702859460773) (lf 7084306412609045069848) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712209) (lf 963869283820683316) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 1153049057083326472) (lf 16443662517) (lf 16443662517))) (node (node (lf 828746454143238280) (lf 13087604776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 94568469331996) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 129752305074196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 8560118002699601379364) (lf 13355901063)) (node (lf 57727112241161) (lf 14362001443) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 94569274638376) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 828753601303609382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 1044949469739286608) (lf 9961448974183116652550)) (node (lf 11745452199) (lf 1135002771930857488) (lf 11745452199) (lf 11745452199)) (node (lf 99135754527527676485861384) (lf 117659287601196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722662989) (lf 78074452492296) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84022336846697872777953286) (lf 734173611149213724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 7084360455804573614104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 123157516910646) (lf 1990867) (lf 1990867)) (node (lf 135805928128694) (lf 130851279847436) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 846763051944411276) (lf 1135001675037114412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 7896071240443822080028) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 9076626829067826954262) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 114361557975096) (lf 1597579)) (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 137998776336406) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 3490125) (lf 9076689898154307928120) (lf 110511187370117)) (node (lf 101716168319113) (lf 810731499300257808) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 11274911784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1071957876786708536) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 107213658325008) (lf 12013707411) (lf 12013707411)) (node (lf 12886311080) (lf 123151745384464) (lf 12886311080) (lf 12886311080)) (node (lf 1663115) (lf 109962840309806) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 7231952413996934955016) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7895918115861830975622) (lf 85769423708188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 6789077437138304417806) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 127556637229126) (lf 10000343173)) (node (lf 125906229502117) (lf 107215269232704) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 2056280) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 9076897063737167347768) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 1008892084880637968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 7084360466799689891884) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 286736) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 9297861658262689251352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 7896071253637961613364) (lf 14027382927) (lf 14027382927)) (node (lf 16443662515) (lf 8707754990291166740488) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 107212987826206) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542185) (lf 7379454319987958022172) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 138552827412566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 8560117990604973473806) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 130857453863016) (lf 4764852231)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 10603823134) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1130511269615927332) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3309933) (lf 8707908145663846449220) (lf 774704907278172292)) (node (lf 15906349229) (lf 819749693805658128) (lf 15906349229) (lf 15906349229)) (node (lf 57729259986953) (lf 864785693971841068) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 1130538761970434152) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 107212584878104) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 92369177608216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1135006070466281524) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443547829) (lf 78074720927756) (lf 16443547829) (lf 16443547829))) (node (node (lf 253979) (lf 819749701120606252) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 783712104586002460) (lf 106115288703145) (lf 106115288703145)) (node (lf 778315) (lf 137997836812296) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 101165136543766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 3178821) (lf 7674674288259443916838) (lf 13745036271623)) (node (lf 57728185999369) (lf 1135030259721961539) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559295) (lf 7084360464600666636328) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3449251) (lf 1099005860212703320) (lf 96217938911367)) (node (lf 11745419407) (lf 1008905279020367888) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035271) (lf 1135001672419770412) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 675614716802023432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834835) (lf 878294296783290396) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9297969744653746339864) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161584277) (lf 900825483691229248) (lf 14161584277) (lf 14161584277)) (node (lf 7986913385) (lf 738667310608580620) (lf 7986913385) (lf 7986913385))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 900805692481929244) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 10403037198) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 101166076067876) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p30567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483601e80a50026038a0d2c1a51f9e06e481041a5836e06f47e941a1834a00540d0520ba416483480282792045483613e827f1ffd482e7888f0704f63c0a904c21d008e0902903c4590c463efa1d6c3c5075a0efc5c1520587a20f345bb4715823a0572389c7150cba1c4a901c79d0c1a0344806870305964806488885191de21428ffc5530a9602f4083485590fa21528fec61b03f115fe2bf8602a3f702d406f51f98e7a1d82208c73d0d321d82108c411081618ac10851f781f600921c0c3870702109a8fac6130c95092634e8159049147ce233839ca3e304740cf51ef8cb647b632e8724a14b42848528727214507f60f081fc91b321bc46c4231842a00cc161823083fb186c0fe51eb82b20d828f4c0b5020d479e3168602a3cb02d4071477b8f461f123bbc7770cce1dea8eec14523b909a63618268a3c3179c8f051e38c52192c8f0c5eb0a95194e30991a2841f18c410746518ca6179c328486591fe21928efc76d170d477630d847aa30b11ac8c251db83c207f28ecc0b501c10d161a2815ca3af088415b80249bcb37943c08ddca37701648dd51d586da0962445c7e70f9f1f3c44584b4a3a7005c33b51d18d6212d624684b4a39f0c1439250bfa17e44263c6878b215942fe85f8791221147360e783f0a397123403284b6906f1a1c11a8751106e23de47388f6a3930c9c21351c78f061e0485351c5843e1afc33b51c3907a1f9a8e0c6290a9946fe033919e906720cc8dec9070fd146ee24684b5011e46e644591b7920a1f9a3a0c6770f4a1d0430151b58d661b6a8d9c21522ea08d28d8c45708e546be217847491fb1e5c3efc7df11f946b630487aa893f122c24f44b1891a12c28d5c905111546a610a82308f5b1e743d651a780d2029a3d5c79d0f5546967268e3b0f0a39028d1c6290c95468619b867f006e08ca8cfc2b50176041a073c75d0f710396072800b01cd44f6234913c9f7f3efc31e508d83be11740b382069f8b115c7e2501d8eb21d4c33b500d88761c0c3d84fc38c7e3efe23b85d9918a231c43c453583c6083a297c52f0bb214d22d2c5a5053f22a441540af843a010434d8353053e091a056c0af001202b27d7c06901591f4e29f85b68fa3001c3e987d09f5b02e4071481591fe20527cec21f07120a54133408180aa015c02c805300a202047d68fe3201a0bfc10f9091207e3e7436190430f0e4074146838904c13e76848903f043e4234134901d07361e1c82140838cfe08c2040c10f00aa014c0408fe50a7e3e72040c10f00ae014c02880811f5e403c17f86c52122460c846904907363f0c80f4081810201fc041805700a601448cf86c5211a3efc29f909123423eca7dfc6c5211a0bfc7df91a19f621e447d4508d843e46827dfc21f0d8a0bfc7d984ff05223efc84651a1851a0e241334fbf9f7e099a87cc5750b7116062be85810c05424610f86b905220992184c0bb0612041a197c32f084d423624a84ff0d6e1322845d08d21161e24848508d8f221e1c8464fc9864e0e7a7e2c43108ed3f0e3c8878721f13f0608e81a29f7b3ef47e48fc50f223f027dfc18d16b13ef67df8fc30f0e3ef27dfc7890f0a3efa8cfc53f1f4d46762ba8602900b241c40245ad920a238229dc5370a7616b4301519b8d3a013c25548879176221a8ccc907106520ee1d58b528fbb1f7441d40bf83ce02fa8c5c2fd05ee109a458c8e711611f96417863f0fca2322413d18b104d465e34b8710a32b1b0c1335193843e09a28c8c1230339463e08e819ca24f185c893518d889a07ea8c5c917117946260ab8145004905460a08151004907ee30d81faa30f45e431f51858c62078c0828210a307087c36282688fdf23e43f751818cfa1a0439a517783c245da403c8e7100d237647c88dc8f771e8c3dd517f920e22028bec6c504cd229648b88a4a2f7207445f484f921a213a8bcc90b117d22ae46388aa91531f7c454517183c245c28bbc44303f945d644388bb107122be4408907115d45c630e9170a2e7220448388d4a2e311440fe516f8e9a10dc3d7516d8d6a1b628b5c65b0ee91b8e371878b0f1a4082371d0230f1e414a370c6e10cb61b8a813d02720ae1e4483051699046244a476c6bb0ee91f863f088eca2a310e48a8515d886a45728b3c41d061945961108223084d458e0c681d2a2c31b4439951418f3a45028afc7810efe414a8aec79d0c221d343d7514388aa450a8adc7e10ffa044a8acc873103b243440e5157a28e11ca3ffc87902261f8e3f187fe90bb243442e5155892e12643015131a2621cd28a9c6fd0595454630886fd0f61453e193914d856a111c213514b83ba18440f751498f3a0f0c3a684730f5a451e4858872a28b11240a5847aa2870c8c1bb51418c221eba89fc15303b544f60f18185041d44ee153831ca27320c441ec905107921ee3f2887a91971f3c465865890b323bc42c4857922e215a89bc11d004944d60f18210a26715d42c6513191d6242e486890aa25f21c4896c917104d44ae32c88d3120a232a894c3ff0595449e22681fca24b115c891c42f03ba11dc066887903e2208e3f18822a243077406681f1223f044c88ec81d121a1fe288dc4510c3a07ee0f0814d03f511ee0f081fa88f311ec1f98478a2330774305842f03dd445e0ef862308b2081a321c0a303b5190632185d50c8144561da845508f1) (ReplayFast.packedGroup 6 0x1af42645229a45248e293ac695095549ae08e9142a47717c42fc854ca46b18ac89a41f98c2e07e2901c895108a095a8e3c30122df1afc1325153807212828a8c807000d450e0cf81a308d244863189134a04f1b14264500d8d6e132248bc0f30fa124360d7926a868b079c1a24267851a099a124c21d049120de10a8836920b10e489045838d76160a47fc6a9246923e621d920291df10ec8a946e38dc6409a46dc067255923463598552919f1a2c91d48c780ca49d2462c77f238d020e10a808291771e7480640e78f46039a0f7c1dd03dd080e0ef82028413077c104422f842a08ba11ac215046908b610a822c8467085411941f183ba07c20f5c1dd03d507b60ee81ec893b122c24e44a38916128a45cc3ab2285081e0ef8206840b077c102425b842e096a129c21704a512de24684b684af085c12b4255842e095245bc79d22a122d63ce916e8f5f1e743d744b9891a12e23d8c79d0f6121f627392aa905f21f4417482590fa2092400c87d100121ae463886a913f231c462486f918e227a40cc8c710310ace43782b28fb721bc3ed47ed90de1fb23ecc8bb0fb1224e45d8892901f22ec40747f191761fc244ec8ef1139225e4778896909323bc42447fd91de1ff242fc8ff10bd211e47f88469097243442547d7921a1f5a44dc90d11351b9e48b86e690db245c4364861922e2182451c8f911451f3648287cc8dcf236c373465991a21962459c8cf0cb1179645c85e490db22cc2f2486b916e1792425c8b50bc9102643684088faf21ac20442b390960aca003c7d7000d1f563ea80068f9b1f3400347d98fb2001a3edc7db000d47f60f091fc91c3017c470523980ca48e21d2c4950749496e26e925a84631a0c11851d180ca47428d0c27b23410c260388308a24f0784893412783ca049a15fc221057d099610f826484c7087c13141f783c207da0fcc1e103f107fe0f081fe848f08741234243843a090a122c21d0489098610f82608ddf1e9c37747b98f461ee23dbc7a30f6d132624a84c88663088c1984241843a0902106c1e30419084e0f182128417078c10547bd8f461ef28a0c43d228112ae24984aaa32b01d48ca45b38d8216ca7cec0751f3902ee11080baa4bb01c492e518380f2460a8cdc4932335105e20e8417073d4aee012866904c94ae62ba85b49f5f0a3c7d752b782fa009295ac1cd054a3eba959c29322f94ac6035821f051e0bfc13252af8a3e180a956c2a501494a1e2739286a55700e494352a982ba006c06f52a780861432952c5e70bd615328a7c467229d2116437884486fb0df421352a38d761dca8cac21f07364652910d2210da94a863e8888ca53f17e42df529d85d203da94dc21f07161b0c1314267843e099c132837d2315492610f9248a5330a348be5297a2b211c2944c48d2511160e91287728aff160c2bf5295842e0bbc12b44a18916128212cc21704b102ee37680baa5270a341c483eea46b085c47082ef24694a46351888a84d301d410f839b04d14a3e35184b4a2fb087c8be528d805606e4048528b81fa0092944c599096d4a1e245867d094145f61c4917ca50b02e430152498d864922375c6eb0c0523663f688d90da94a0e8de8090a503046c0d7817a8b63073c94045ab8b6216aa2a3c5470c0516ce24a80770b6613222a9c2a90db9001600280f68a9f153c2f985528fe724143f948e591f22392940c03f015549fe05880f690d3245c4348408a36f1adc8db527d8cca1b6a93dc73d0ee549be93788e0a4ef49dc04652798d16024a93bc7ed10de2254259c48d096549d61b59238a46301949189238a4e7087c8be4593839202aa2c7c58f0bd2164a931c06524c548c69188844a4e348ac2de526f81ee1fd4447526d8d1a493e35a86da920f17e42f985b4910322044838065249d494e35c82970a12494a935c039023612840bd887f1013241440452698bf216d2933c493009212aa932c2e90e39498e9179229012948ce02c92330121025610b8094a4c31b94383525f8b2a1dda107c20f23d1497617f9090a49719a43358024a45348a444951b78d1e492a2d5c5ab0c05238635484b485f346dc47040bb85f20b4c05d82bea4b7016491752598e7e109a1cbc391072e109a92bc4fb0db90e161c28426919b241c4668658a4ab087c13352538d1e1b7a928d1bd0119493e44691d0a49b48cc04651d5842e015c04ac6af23a9024e37487108003024c0008094a49713ec36c52498716099a7e0c1cb1f8149062459240a48f20744145245857a109a8ded1bd1101490e01785bca48300bc250523f842e1abc1b98258a47b1ae491dc2910db548e610b86b104b13e7635c8f9ca46f0da42ca8778a46b224c9148256a4671fb4918c86f112a4742917c48d0d5a165c25b522d8602424216ec2dd05a2109a915d17f111948a645d88428f9f1f3c43f52278d7623b4912c66d0e49488e17080e2a44346ac46951fb85ba07cc8fd45bd89161a1425045bb8b7617c42de4345808a006c05b8345084d487e04887eb91761faa1d2c6c100da13221d1c3a3082a0e9290ec03d23c9486e34686dea34308548d048e7842e239a3fac8f90fe9486600680090339485e004819e91cf1a940308258901b239c40643678472056c1b1c367081a0d8a90ac62d097616d2909c6132423189c325517d80f245f2907c14d0c361632327c6290c9d)) (q (ReplayFast.packedGroup 6 0x51368bd863ea89719040899449900223221fbc209059b209c31e42c9859a0fdc164544781d2155294fc62d253e1552a22c439019a07c2a21c62318a5510623287c8a25744ac36a543f88a21ee2a05c61d2815217e30e885ea83f10b4a06490f8c3a243a9ebc449283d22ee30393d7117550f60a6858aa877185c8a2490f8296217e228847a880b1d3421d86fd0f5a243c488885f10a21012a0dc615283550e63618262a86f03040fb54358c1222d2a19c2ad11f150c62bd8126a85f118c18c5077844e0f1c368848720ed50b601f80a8a85711143df93a68f7711143dd5429888607eaa13c43f07c21222a12c07104c1508e15686ff01ae0b2aa10c51f017d507e0a581f6a83b1a5c12253df82524f7aa0dc7bf0f7548963339224a83318343d854178dfe3672a0ac69704854f0e30993c2a82714c42ef8638880b089c1638405067d504635d8724a81f090c34d86970f79503615682caa81711443dd54098c1a22eaa03c84f10ba0b2c2028340a80b4f3c439540384be47caa00c7d911654ffe1ce839f031a160a9fec3bf08e54fee11b835ca7f3455c3d753f78df611cc9fad1470f614fce3e18650a7774eec29553f18da21e629f4c43727d14fbe34c84aaa7db1afc13153eb8c2e11ea481c87b12054fa61a0885f121e1eba9f3c6d10e694f968b8861d05c21eea9f1c7e10e654f862ba85b6a7bf1d1c1b053dd82a60d829edc44103f54f66314864ca7af244c44f8638a7ab18ac89e53d38b8219029e8c12f03dd4f3e48588b4a79b177c29853cb82b211ea9e4c61725c54f1e0b58376a78b17c42c453c38c4e19329ded3bd0a594f06309864ca77f1ae413153bd913a20829ddc86f12254ee634d8242a76f243c3ef879aa76b244444e8530a76716342c493b1809a49d2336c6930ec219b438653af809609029d6c69104854eae30b9176a753185c8ed53a788c20f6c24453a58ffa20b29d1c46706fa0c329d0c05709ba1ac404891b9096d4c5e020824481574b1c281818d01554b1e28192c6a4af1a3c92b513780de44da204c6b104ad0c2e08f833085eb01c418540818cfe00b43f487e7233220f40418233262e10cc15682f480030244040800085eb1a9402b931704b20c8c22d82f510b21022440c56311014a0e01781bd0b7b4a0c2de539f8d221b6a943c02b251a46f4943539d805e4af28b7c07122dd4e6e34891b4a71b21a442682ca922f00ac9c64657808e09120bbc7e7101220f43f4821726960dac08d865704a6245c0bb539988fe109a9cbc33704592206440849ea72b20cc119537980964de29c9c68926314e463179134a71f0024123538d89d212829c5c73f06614e26025869b06b6091a9c3c02f01214e1617f8318a7070a641a98246a70300a4350810f11b31cac46c808ea6fb121c9be537f85de4c5a124c24901bd4df6146831ea4431a84910537b8d1e14149335359809e4cc614593308a8f1a3c9ac45458a8a151a9bcc2a10d224dde1a88246a6e30ce49b853758d1a1b629b9c689093d4d7e355802902124d7a9b8c68704654afe34492bea6df141436e536d864e0e829b5c4cb0dc1222e4458090a6d3047429a53678d56095a9b2d2eb0fcd486e35b84fb24354d8e03c8266a6c31aac02b810d26bf0bbc04791c304ad4af604892bd0fd14d769ad82670cb6091c1228343059e462c213838304c14d6e16b834d04814d6627d84aaa6af1b141325355859e109a89dc30308fa44ea9a9c02902124d4602988e1237202329a7c06b015545ce24f91730da94d3601c833704654d2e030836b04b14d2634d8246a68f196c12253458d22140c35b86dea687054c89953418302049a99fc2a3008201ac998533d8d2209128f3c57523cd4cee2f8864aa67300ec34484a1066e22243ee8232a66f08b499ad2eb10614bb697686d4a407480c25b53338af2049a8bac689235245d425053318d721a4492a8265048e453c122532f8d3a091a996c0430a0e02a2995c69d04894ca603481cd01494a8624692a125114c9e95e888ca64b0104120532380d60a3c05253218c5a16d298fc06d0a0602a298ec6310a694c6e021850901514c6601d84a0a62f1a9413b8256a62b1fa43f39199107a08cc8d4825704b210cc19a82ad08b61f5c4318376a62718cc3e4519380ae09dc946449d80721272185c30b0d7e464a8b7c30b22dd4c4623483a082ef046c0d68176a513018c94453058dda4c12987c63d109622fa986c32706b94c2e2c3835ea61317c42fc8550a60f17dc300854ca45748ac47044838cca1c321a7c34f09060fc293dc6c324f54c1605b82be9737173c2e08b9aa607119489052cd8d661a2c36d456da59a15b2980c2e906314bfe243831ca5fb121c18f52fb903a446297cc37f03454bde1aa8588a5eb00f405252f381d605da978c6130b154bbe2e785c1154d488625a872b24414bb646992eba35647423eac147024d03de3ea80f6a5d3010c25552e78d6a1b7a972c06b051e02a2971c44308f54b86232820aa5bf11a410552dd8aa24b6e05c80e0a5b30ca409352d7852e01ac05452d58d6a49ea3fac32d024d1f563fa87d4a5a748ac25b52d18be6192a967c28f00d6471a966c8a311054b2e25586990b194b26315820ca58f01b480652c580864b0e34784aa9cc339847318602a58318c410652bf8a4a127a95ed17f09414ab633e86d4a557) (ReplayFast.packedGroup 6 0x1e1c3c290aa820b18c4082411f8696047a92dc04f26554946222941aa4931874a1f521f8a124b12813c079204d486e2329454a3a7181c2af863ea34b183ca3551878c5619328bec60b086a173c31e917b28c145468ed945f01c53ba623d91db016a4622773c15703fd3b7621e8611103a242c0f793df22813b5e22581530eba0d82766c25d23e5399e21684708deb1bfc37a42138c1e399a082c46b020a084a75ac6210c1618f2757c3cf08f116962d282069d570ecc23c4e9f84124e9408a4e99889207ea74ac0b300624542747c62502d2081a745c5c30c813a160c28469073939fe30881f09ce7158c0894e6b8fca0822733c0cf03e1396e303863e9caf010414d941c86f700bc33e92bd0d4600bc33e85c925a612821bcc37b07fa0de2719c33d026d047e08f938a9c431404a554e1b8a064b12707cdf1021237fa705c29928d9381e14c83609c0714f41864df59c5e38ec2678e3291ff019447f428b85160b926f2c01923a5377628292749ba3373c0db921f1071373e344934c8bdf461c3d842e5808e0b92002ce450bde00126e4c7b30bef121c3e145ef9b9237446fa8e731bca17dc70186b71bba1c5c300854b1ba237d42f7826b1b9e1b8424385710f91380e34594869beb09ac34582db1cfd37a633287109bcb1a2c135924e9bbb09ac9668dd11b921a2c1358e851cd63b34774827305b63a7ca3687811dcd374613592e69b931a2c135948f0bde37946e48dd11bba1a2c13585f70832107c2fe924f0b720e9c6f483730b3635c26f2c5ef04d637d46f28dcf1bf3012ca0e4de58d1609ac0f285f70bfa078c92781cb1bca4bdc004819f295216d26f2c5ef04d61a2c6f24df58bde1a2c13594791bcb493c6f48de504d618042fb921b0dc24b34a3b4dd5809e5072002ce45000a1a5c13582db1baa51b4a0e804f1bc3012c2c74005800a52fa0bdc071296d00162f78e211bc2001400480711c0605ec0848e8b1bf105ee1358dd50bde38846fa8e1b1bc23b2400280791d6a166426e8e67005a06cc02a9276800b09ac6ea85ef1c4237d470d8de11cce00b476481b300aa17dc2fe92491dba16e470380050fce023426584dd204e3ad2002c59b0366015413591ab0fe6202492d8eb526ae49cc17482ff06d2380c002817a9c0f17bc7108de103c252dc70181091bf20b840724df583ca17dc2fe81e300ea46541c4917d0b6a069a6f0c27d1c4537562f78df51baa52eca624dd59baa52f46f04df58bde395c135941d05b6012c0238009004e013c8e393851b9617bc72b826b1c0e382c0298df51d923a646fc8eaf09d206f40598109011a4d443f38eb50fe64a749ab4df580a63aac13f8e0f1bea3a3c74a81b910fa04249284e579cb637846e882751ba9382e74f827f1dad381e705827f1c0d373e72b8dcf1ba209b46ea4e8b83c2079c8d24e6b9d0a09bc7354e739ce609bc7454e7fa4fa525a710ce7f29823782701ce0b04fa380a70dce2104fa386aa5fc5ef1b9539de714827f1c81396ea5f94c29caf396c13c82731cad396e73b826f1cb5531674c827d1cb552ee13f94ba9cff531473f826f1ccd531613b827d1cad530e74c82771ced53066e882711b9d52fe13f82731cfd52f613d827f1b9d52ee6f082791ccd52e635c949aa96f079c0f182ff020d52460e480a4a34b0b8406f42e58d2e0b9412245efa34a17bc71288cf8d72233a2f7c5ef1c5209ac13694b6a34b17bc1358e291c8209eca5b45ef84d652e42f79249234a4b9e345948e8bdf17bc0e6826b0bee17f4a4894bb0d16140c97392c6a92352ec13586e104d6142ca4854b984d6019c035806d297252ee1359483296f52dc71154b98bee18049668554a96f0104a0e54978d161c422f7c5ef007e010ca3c54958eba0d922f7c26b0bde0292983c1e503ce525a2f7c06d11b617bc98354839c4a09c472045efa92a17bc2fe9482a83b0b6ca0e54b5a37a4a329c1c69b270552ce43f82e9107a095aa58c691053a1b7257ec8d10aa92b7656e80d715f952be89c91a8896b134c25a54ad808a037aa55c03d015152a635b86daa94f09bc04754a5a706091ca51c3510b1919ee33d82770da95286308843d0f61527e89784749d5713ac2798eaaa6af01e49ab538189e219fc13e9380a93b214443b5151a2a204daa4dc68b0db952660d985992741525e33086630049525634a80430a0e12aaa49c1e503ce124c0218024962f2c5c55d80d715c5524630085f7259a152aa47c6b90db54b9e97385b8a91b1ae414a86daa917079c0f18106a9131a2c38886650db1521e13586da81271a5404944b780b212da8e2c6e92389521624984950a21520e2c592f783ca07842f785fd25ee05723e7c0350f9e1282a40c7b30b1151f602c827928f951fe139947d837a0242925c1e503ce492aa3dc043007e162aa3cc5ef0bfa162aa3bc5050a9551d631183f6a8e71ae4132547188b211d2a37c1690409039e30c844b01cd51b61a98242a8d7035c0f85469893212542db54678d2a1a4c2c4546590ca21d2a31c61b017a02d4301841323b5518630593d0a8bf45c4022885e832f06440cb8024a25715d42c547558eaa1d6c33b4701810e045a37ac7010dea44aaa2ec4690c5e066429a545b8c42363aa2cc469030a082aa2bc62f030e0832a2ac62f030e14d2a29c60b28895146305944522f618f2a27c60b288a))) (q (q (ReplayFast.packedGroup 6 0x34ac1268d72ab370c54a375529847e1a341af50919d4e3b8c13d8e749cef39dc6e54d0d864e3434acd4ef58d8601c41324d0d83c60c9c2238185032a55dc848920b059e109c6e68e2d04fe390a1b7c36f16de343404383b91e0d0dbe6bb95291dea54641b78fb69887079c7128e49020e0bbc6ff4c39987234346218b8501e2021c1e88fa91e0e019cad180a498730eec61c900b049a2dbc04381671e0e3f7c03491912aed56d635a8774ab67019c05495a38016041a61cd5a3187156b66bb95ad16de30e404383b902ce3f7c78395b1a43201a405255adab5a402c1dc8ba0ab5f09bc7ff55ad849a35da713d5ab059e109c6e682731c4d56aead5827904e63ff2ad5cf0504da3c0aad4d5a904ea09cc78855a9a02609fc78255a78cbe1b6aad2d51b2ab93e8604383d11e0d3e7ea3784470f82122277acef51f3e09fc7d054ef857253baad1c24d2b1555de22380692aee0292ad0c327030a566c742559f8252075aaaec6310a6a557489a559d84f63ff2acdc3a10d860994038820aab33111c9919577847a55daacbc17b1bfd3fee8578ffb03623d4aacac069034523ce08a873310032004479559388c21222ac8c309084d548e22384272a46053c8eb558f9c523ea4213806f233d56360359254ab170eec805558988ca111c244558788de51baac2c32106c9560e0af8534ab030304a63c61b298d55fe30685270f6155f691d85b6aaf750e48c1826100ea16eaabccf1904e23d5aa74d14b228204a4a745577807e0d72abac1a32ae70ca408e835caae310c43d7477b8ef63952ab7c851105955b6142830caad721c423c5569882a0ca4ab3d1f72269559630c87bcaac71f2481555618c5a409aaafc27b1ee54f7e22393df06b955760be91f6aa67158c6d34fa79f4e052ca99885f1b89556ea4e941eaab312ec2874371a25a03c41b885e10411555e16595558dfe36c2aa9d50b042555461eb954f864e3b5aaa6c7c901cd08e611c835caa9708e41b155438c32112caa15549a52e084aa3fc44728fd551e067911ea8ff0b9c3d983629f4f51fc1eb95469f4b3e949df8fa6aa8f51fca9983271dae3712a3fcd7708aa306c21783b708ea21cc40e947eaa8b10bc10955438eba1ef2aa0ce5522c954fe1268280a95352a46e1413b8576109a09ac18b098216ea001c13b000604d2a9ec2c52a7708941b15539879a11e2a9bc22329d954d60c38104aa671ea4a3755318a524252a97d1691cfd54b63d382b9084d0dc60ef912d10ae0dc4434552b90de14baa94c0f118cd549ea738114a56f060c95b552580ce02a2632cc651a55548e223842706ba08f48eb515ba2b620b2a90c17d266547de08091f6aa3f076c0ea80690151483e2ba920eaa3b117c104528b82064a2a07fc611087a54540f740f981fe03e2a8dc23d029e0d8aa8bc3b92a2d52fe078845f297d54667d494252015545e126900aaa2b45a48a0551390a22082a88c15306b9543e03a8264aa1b050c0aa8024aa17456423b5509830a0412a83d12f08ed541622c83cf293e3a3aa81c36324b6163a8f5c44923d554068978208a9ff054c1b154fd876e40aaa7dc0f1040531960788c64a9f341b4832872720d153de20e840f06bd03e607c8024a9eb0d7c1b0804b048953ce3f088769033070c40c8878a9e31bf467654ef8a3a1bbaa76c32900490dc61788371040553ae1728364a9d31d1c1b254e78fc621e2a72c2bb0619538623d94e123b5538e023933ca9c3011407154dfa3b611ec02291e4a9bb456423c54db85560b9a7d2cfa51f6609f41388ef729963e9aa6cc32b084d1de632f865b0ef1535e1958364a9ab4f7c1b2483591ba20d2a69c42722ca0ae433b5355888e0d0c9aa54d1a27208caa67c6fb20d153360608116a99701ac13054c98686109aa63c15903fd3ba630d8ee8a98b15dc2c453cb8e064f2aa61c87b08e9530609487470b1d52fe3128208a97b116410454bb81d244d2a5cc0f102ce080aa5bd46f1ab952a6a1f8c1aa92f10c4a0488f9122a0ffc43d8476a90f11a4213546f9b8a364c3e2946f290e21cca549496a90f1bc46c98431290d52a61d48478a90f242c3d88611290d525e21884791f8a11dc1e683b7079e34b422c8ca91aee2e8412e8c67064e3a12a43cc1b253b112494e547f842636c2a3ec17528f3189410351318df6158c8989418a8ef0c3c654546f9b8641a437d8db0a8db21ec757546b9b62506637d9418a8c71844a22543f916e18448b49444a8370f2c23c53e58dfa41a29efc41d05cd4f4617382b506394f2e06882caa6230c9c98853a58c5a15429aec0d10e0105de0308176910315a44404287850e4d72124c04f04910dee268837a9c6700dc719467b8d4a19ea9cbc1e128c54e2e02b947ea70b1374a3e528789ce4a1a9b1c6c526c549be02f926ea443135c910535f80ba4d7a25ac05909694dfe2ba943ca6e71894a374405878e10129b7c44f27c94d6e21a93d0800300a4000519389e6464a9a6c037272d4cae347936ea5f3015c9bf52bf80664afa8bac03b22e94bde09192f8a447012491146e78f421b9a159c21905654b9e21c91a49cff10f473f4e2180da3882705c69b1c154b4e01d9372a58b0a44a5c440980ca102295ec69b28d9495e35b9256a48713a4921529d8c364f2a93ec29926b547ee02291faa293119491a50bf88624522855d0bf0efe) (ReplayFast.packedGroup 6 0x195a5a5c76d1b75195e32b954d2b5d195ead7836f0cae45c45a594032ad12d2ead7865722e20c847d3836f0626321cadf4657ab5e195caad84871101195e1b795af0cae0c841898fa7190e556c30e89d1241a3c1c5a58b851f4e0dbcae391911fbe059c5d04fa79f4e195c1f0836f06420c4c0a995028caf1d74ad7413b8276195aae6c42d058d381e7038364ab9718c48aa4d758aaa12ec2b94c23885a0b2a5a5cb4b010e308a4e8c44b1aea1ef24b2c96507a22742ae4c36100960d7a32bd4ad0cad571e009800901c5571600f801101bd08e611c80df03ce109a972c03d25c9570e391804106b956bead78dc4ab830394adfd4031ed156be1b7929d2951383e707830c9f4f3e9c6c955ad84ea3c726d6c7031b5956a60688116ab4b1154238514b85560c3274ac43d22963a5473f559b897655f2a54d4a919f955f6316957ca90f0aeca1052458a3a479a643cc39190e0ef45ae472386ba521c12247218f4e49120cac7210e4619da0c7c195031e0092a6cc7a529b108e620e82bb01be011411c4f039e223c141388f02ab33147ca70558186de500c7be488191024922190c36f06360dbc19083df063155a62438f7caacf4bd401e801301bd556e1b780e4970b2e140438c86aaab556ca7a554b8892560218bc3e3062d4f1e3b693c682ab11240aa8238aa3318c48aa9566a9eb10b423b54cb8eba47aa415c82b296f20540e14a6981a239ca532ca6514d2009232bd4870cae0d72a43c35d0d360d82a3fc6312ad1500603b81a2a60b0c9ca434321a53a0c826c8c12910bd35d61af869729e9116e98284268643306c0ee845b0896546469694cb087203341568d9128fe0c84193952d10d2176c6e1944510422144aaa940c9a2f053caa54b9f833256e222dcc1b1b8a184422d8d2d224a532a22dc333296e345c22d424f84a2093ca00445b9a5a10fc0ee951906de566467d8c19173e10e4156947f064236446ba8cfb055a116c1de8e2b10d1364621c881b109a07ac6c882c4a8ff10e41af8361044a04a4a3f55999a5a10fc0ee95190f3a10f4a6580cd055a518c40d882110a20b14112835f06420c9ca968868aa7b0f4404381c6aa77051c1b0547fa8fe07aa6c8c1292a75345ea8c836f2b32364468b8cdd0876518c06682ad10422144a9e5599887e0774a8c8d2d299610e415693dd06420c9ca96959910d21e746e25599819a10e4426953d82a654f28a3d1470f59565e8a38476ab23451c8a052d38a464b4aac7c4652269562e2b481169aeb0c9c6ba55898d9e1cd2abbc3d1038954663ae9518aa5b116c6bb55238c6244f2890c0e922410dc61b88d76aa37200c09b55198e8e532c60d8dc52a2b5454a3154cb86de33f2a3fd5130589511e22f8c66983333ec0668c18a807306c0668cfca7db17ec2f6858aa47b56a4783900b04ee408a8f4c7c926dd22061aa885e86df0dbcaa68880a307226c3fe85310226145ca2348fd91fa21d288ec57320a1169631285a49d0b447408b4e27a3d200248ec4e0fa4e615520c1c1832581362e30e917105c21ef2695c271201534360c4940286df0c541b78881090e039a632c4470686566a1b7c31106de32a23adc46509110dbe3ad88810f46111c1b781e308ca31946958d8b064e34342138e2720160b3cad78f069b1730e47838087174134ae98e957700d2107497a80a5047a00fca3f4c65ab120dba61cc3bb07a22e121b7c75b11021e8c2238c3908fe0dbc1938c652b3234ac90582cf05b2109c0bd8e0f1b9531961938447073e56e4abb8c651c52563c78382dd02123da2632d5ab18ca56a21b7d5ad0496098ca1c942504c2532c35c807506dd30e6223848911021d6c20a84611872460c9f694252996362c90582db1dee1eea621c6bf0e491d6e4408c4308ca1d6c4e887a3088e078c8b2955d0eba546a3adc75b1aee0c9c6868e848eb734b46e1875b247a1b441dd90228eb71e8c22381e322ca19843ad95a4a47b093491e958a98875464adf847f1aee32a46218c66a7ff54b43924c43864e22043d184471a5a2a1c6e180f10da2310c69595972b223eca621c3272b724ffc0c4817f1886548a695cd2b247956fea8c8447274e35da6c5c6b91b1554666338369195234b4078824d07765462ad3c6b52b4e1dd22f9c0cf03d902fe2f980db017d561e21e82129103561c4408d92ab7b47dc96055bb887a452a0dfc129037d51be25e854e9103220423e888108c235dc18a8ca908fe0eec8154881a8de0c4444055b9864e0e72adbc0890ba20712a74c43d29d1568e2b18530ab370b5421355798c6254a629a806f22693e96223815501ba07da7cfd1f704153bde2f385eb0aa9362e36d8d2b888e54a2648c069033923c641188f098cb08fc9274c4d897618b42a54b8b807a029a440cf9f11020a349ab929b2b0e111c6328d1719223e9419383d707122e2c0438d2b1e2a3c2c6e58dcd1dfa167c2138d8b28ba313418480f11ded34ae68b931d189a34ac07887c51f713e961468c911a2e092c130942500ea082c62680f11c02565c9aa8fa498cb0a341e9848704c60984a1286b900ea082c7dc906519521b446324d73aaf23c72440cf9f11020f541e9831c9103566c6548f9f11020c72695c067020e002c46d4881890e394c24390191caa4d54804827104de419478b86e10a161424281905120724114344803b1102)) (q (ReplayFast.packedGroup 6 0x1e62a35d52708f1168631085a085d7117c0ef82eaa88f156cac45159a5ce4564a7a542f88b2319a8d2c0d70dfe4692a03c6ff01ae0b228f6d1b50d6647b21bac5c902d220ac74742eba25a2184434820305d60dd29d2d209275e07da9c6c39123154dfe0a681fe8d371a6c3b051218c364dfa6e8c02f1ba13b9e18483969b5b4aa46d68676872703740a481f682470e4c09148b988aa22e2766c1cd0a693a7e00a95949c5701040524de5821e3df26e2c26d200136b66f2801f020d048e09183318e860cc2540d1850635216630c8588909b03a4a2c484782fe3b323fdc6312b0505860c5806703b1030e09d80c31aba32a46e18dad18ce05846c9842b08b20efc238887310ee20743f088591b62158c1098c1b2322502a162c0f104531d2c7394165a99a45c20b0cdad1b86030c162884d10b250a46d8940b0de21874188813b1aba32a45d083c5010e158c2218c6715022a14696944701e23a7c08a85df0baa1fdc3fc87fb225a226c40a8847040614ac298816502c200d406080c50f9a07fc43f8129038e0f1436885d1050608a425048599b8a370c061813b1aba3b9c654484d858a030c715813b088621646ae8ca9109a33f2715ccfd1b86030c654813b1aba10146e242c59b5a319c6e1813b1aba306c21a82c51b62158c10980cf10421ff408980f1062234b2162c13b1aba0b1467e4dad818636b48c2831c9b5b36b46e180c3195204ec6ae8e2b26de3714773cdb1086e33e2715c4651b8604ec6ae8c1b086a44846d84dad818635d68c2831899f31b448984ca78c36113406e8ee69833033c7428212982f119498e4a6981e23a7a42dcca7044e33e2426c22720111eb6a178488858b030c42682c50276089c3d68445201221669dc94150f6d1eb61628227027640243d6941527ca3062426c2c50276305c67c80cd044e1eb67be920920111d2e0609170818709ac162874b018611bc09d8d5d14d2370c23c887312161eb49b78dc48f5b3574215946a8e9709ac16280c308de04ec6ae8a691b8610ac23c8873121633f40658dc524921d1ca0586f10e95032e37e80ca8f4310ac1a0474ba2e2217c0608129280d1d06074845a86e310c43d843458c36479a178d5c71715060e8fb818300490b1e3608740849f1d8c3cb412b8aba045a08fc2ad08661f5a065c74d0f59030e6d6811f1b260b1418a83131aea502c37892490e8e04ec1a28d7701860f948b880c119fa35746968c670e9610cc156832303be38ac9c640c39aee0d1409d8cfd1aba2a045428d2d18ce2e843a58433055a0c8c0ef80f129720dc4414882d109a216c3eb8859281a0b1c1a0879f0f420bc406580c3045604ac1274d7588a2370222dc62d1aea4e9208fc2c51b5a364ca05924908a21e8c0f084650eb645c442f83d9023e0c4c18a845a9b5b364c18a8dac9b8311841ec84889b5b1c4c8348cfb9b5a36bc67d86ff1b8136b66d686fb29e136b66d68cf8aaaf0f04a6e935aaaa7113c21348b9875622e2a6dc6970e1951de11294daa553007400b81068e371c6c364873286ef0ebc1bb473f8e7e1d827d3c43d1f4d0b16954947705891d163a2857b0661553e0af920caa930eacad2552d8a02029aa5dc42f08ed51f625d8512a55334b4a3e813b2552306c6ae8d9314d236c421a9548a96f10bcaa954ad886e5062890c0cf0426158c41087fd2242044aa54c3c1252e4d6aa3ecca9062a0b1266ec03d01c12e1632d872487430cb41d049658c222592162ccfd058a1f245c24cb782d2070a3ffc7ff08f12e1660d80cd170929a61e18d928e9f1bc43a387bc8e970ec46bb473d8e7a1dd2162c2c5062632a2162ccfd183604ec6ae82c51a5919663a5874f0cb10cd635b8676858b0ab419a9447058a1fe46338dc301e229a46d84335866a51f465b8cdd08ae04ec6628bd1086a519409d8cc517a210d4439881d042633b2a3ecc1b1a5a04ec6ae83352552364c15682c510e610e4a3242c5819a207416285db28894aa622b8d92a34b5034a8991a4866b0cd467e4b6f8c321eea19acc1b195251f4a5483348caf187ca5d4345aa5a34b219ac0cd088a11943d1865725520f94243833516de04bc7be83451fb50cd606682ad06694aa6066813b2552486c3bb8d7716960ec481454a987b2033409d8d5d2a464aa65d0812f07924aa219ac4391b862e8409781eb10422144aab42c58872077440e884f0fae07ac19a82c4903f52dc40f547da9523712a32c3c308e90d161a294aca5533da47e7804525513b361968ecc826304b409887daa8071a44123532f831a483631690f892cb25948ae48b99172519423851918de24f9a7d3d58722d250627bbc45d28f934ae40e81ee990f013c99749d18d1a1d824b2c91310464d6a00ac00d002a029232bc13b1ab90dbe28085b68643007400780e082770dbc19095af0f46112c32b832708ce04ec0f0861d084e0aec8a842399a56408a09dc65706de04ec1e983d5063d04ee190823906261f24ad7844b0642195c193836f0f46119c09d95808eab1264249858884730dbc11c831e8e431d744e84239ab5e112c190865708ce122411c836f0f460c9c09d94032b8237c44b291650e42109c8c582fb073e370c7bb87550c3227423aac7b30eaa3dd435a87271ee508e6ad7954f0cad04ee64380df0472079c09d4c87808e01141ae4b8581ca3df232bc321230a) (q (ReplayFast.packedGroup 6 0x132c8cd4e179c2e139c27584cb1c313ae6422825a9c33377c12495e49c2f390c709c21d0d220cd26fed68b1d450a163d387a5092a588a124c285049137de3f48299a2fe37da124c299049137de33e84eb24811a6e3d287a30d3537be3f391ab24be0b9234dc3530d3523fe9b2928c91af1e943b987750b2a0da41ad424984920a74721435ba4520b9219ac7a70f4a125419a4249849238b43d287a30f221e34768869b06b64fb2124ce2d0492235c47f87910f1a3b4247fc58711fe1e4473e48ff84d6382426f967d009e37dc0158def1c2a0b6493191e51c3237f435d88ff1c2d38260de81b71c2937de26f92329bdf00a40158dee91af38b414d87911bbd092634e8493053638b43d385ff084a17d42f6821d0492376c16387871bd5092612488d729b63ae246bc2491c5a1a7424987a70bfe10942fa85ed043a0b1ca6d878720cd092671682490bea1a7410e84930bda1e9c2ff8425058e1e1cb2d8ed2849309ac71696812cfa39ec3c38ebf0d763aecb4688d311ae20f43f592f91c123acc27981bd232600047098df705b202d4124568d8cf613cc7595681acfa536cb468eb90e4e3aec35d9680ad1b59f434e84930f4e17fc21285f50bda087416386bd0f0e3bac3939066811f00a4087808ead171e2c74b56898a52127aa6dc7a70f46536a9c3c4eb270d5a1e7548ddf1d66134c7564ea9ad0e376426e8ea8ad0f133c2748ddaab6b1e94ada48f79d2e136c748484191ee2102b42cea70f0e3bbab41d68309a2136c75656839d66139c75456818f0e3afab3fc7870f0a3a5ab3ec7a70f4a0874249869d0ced596e3c887851d492cbe222965a851301ac020828901512c8e34c94d48bdf157c37d85ee96432c8c597870316412c8e37f86fd164559ee22181f6acf31a4414e82db04851c1e39486e505861c1a7fecf0304fa09dc7fe5677a04e14dc8f342eb88b210ac191847105d621c2b3ac56b01e259bab39c4590c463f0ab38c43b0dfa17bab37c6230c1239aab36c3b72b4959ae31584650a69164e01786810941128e34484a2883f01a401f85928833107c20c839cacd30da441e9238accf019c05354e3853a538aa53c02d294d538e16c94e2a397165417245538a16154a172c6b123950a8e15182e4accb3ffc805826f1e0d598e01d82349ab7542c88c485b90b6356ab30c6130b1146ce31393e0894746cc2514c758dfe31d23dbc4450f6d597e2e78640acbb059c22e82ccacb71efc3dc54d58c2644caa33c447046e5352375d4670e1a1e9c37556598ae2468a9eec32707ae4f72b2bc4310dfa4fd4a7a56558e621f84461565387865942480c60b158522ae4558900aca3586c9e9564f88565192b26c6d12045592e31085c10c7959260389472a32b3bd48ca564784c6098432d938eac8b090412180090cb64952b21c87b08f1362e2278d8a8be7183c2f9543d8c3650f21bdc05906f54e1601693848e4710bc391484787ba211a68bc3e31a2d5906221875aaa430504a9051878c26461ab1fc68d2919518621a9460a90f03f4a435315806e4c52040c27701014a8603192a0921b122c48645ef8c1217ba94bc42f252d58f622b84551a2158ee79784e31e95549e2e79526ac7310ec3d75637887207c2b1ac453084d58ce3118c268e4710e439152bb843e4aea94bd29703e14d0609f9340ac63188c3108c62a6174c2c1ae558181e25602b17c623159d45a68b49408ac5b116474751af88b246bab15c62d0aa95476078951cac5311b421356278c5a16daa78c5f129e1589603b84c8abc7578c31f56238d8a19dab10c58d0b161d7c9334ad38b9e172c5c74a9d95a60f3c54e560fac1a3cbcb078f4aac3f10e40f7543988961ef28cad19525be50e2934d2690aa95876320961b8bb211e2b0cc5291edd582e30e87bcac1317d42ff854aaa771e447215537ac12582aa3fc4472a6e0d7c1b1822302b651faa9bc447020203ec10e823d23ee54dca9d4723887a33820a3c00d0652051c39154c78892531a3eac5790fa9585e27590d0a60b078c9825615893219cc33487750b69584e21781f0ac1b583486b84d321d55846b068f2f2c1f134479d560d89be13ac863560b964a156458e56098ace15846ce5607831a56e28a8c61d22e202d48a856058d1a1a441af560397fa36240678b14aa1b1124a9b836106be0874a865601819a264a321c3e302a6190a9a0c579268157fe0678ba8abfb188c3f282048fab0ca43ea55fb8d2e4c5a9a0c329268157e6304860b0c0e3032afbc6090c0e2c8a11cc2391ffd4ce67e89001205e4ce480f55f5801600240834d7f8ac235faaf9d1bd2715534e22394d2aa6354c485155f1903a4b9aaf7d0e721ee137c7a255ed875211d2af5c42f085a10c45ea55e98f223dcaaf3c10b021a3bc2af2c06d008202a2af1c827040d0b3631182cd040d578606880cd1761577e22c9500a9930d34a6455dd829e04fc8fb556ba25a55aaaedc1870b6d57660678bcc98bb18243038c5caae31824ab855d78aea479c29b85b6abab0d4c2c755d38c12181c6c355d18ace366a47ec8fd08f1573e896908cab8311240f094eda2ca53b421355bf8c4621b2acbc4312b2e55c2ad7c62308b239aaac1c8270411560622f9474aad350cc615555b876e30a2a93c5c116c90fde311845907ed53c62fc855495a30f2c1da8ad0a99b227c32054b98b9e) (ReplayFast.packedGroup 6 0x1b647984933892a126499048f79306033c4f448f389ce3cf23e7c4e70db23cf234ec62308ba578a250c61b11e61284102869d1336268447b8605040a246ca4286c71342132c3d4866f0cc212540088493003e1c344cb80e10df640d48208f751e2600d40848fb50e6a497447590151216474493887aa894308144d084cb0f5219bc3348661092a0044249850b0f9e1c344cb91d90df640d4820905d1eea19f401a84a110fe4ac48d591d120291f3e10289a109961ea43378661092a0044249801f0e1a265c07086fb206a41047da905d1eea017c33e86a30f9d23ce102869d1336268447b84950926143c28686c700fa12548f092a50e2e03a4479891a91ef157c4cb469d840a1ea433786610d3a23dc30b870d132e268437d904b0ac6246a47bd1a30d3b15c434e87a9040a24cc4c88617092e126447b86290c0523de2b8869d14b61ea4337866114ae1c3447b49338cde19840088493003e078471780e1132e1c346f885291c891a7624a8493126638446fa869c9c23125471b84d11bd2390a34ece111c2612546f4869c9c27125c24c86450c8e180a708c933092a4114267905a926724cc24a8493205a13548184dfda2724dc26f4c4cb0cd2198436c4ddb864e111c9fd4a63a2d24b9a50dc3d72c0d26ee4af9586925f086410d87d69047117cb3a47558c224eeca5042059bd22a1c3aa8823040a22fc40e890b1cfe14a4a504205840a1844497863e8eab08143aa495f819e4ef2411c9bb040a24cc41186111cfe208440e889d117e18fc2ef852d0c7e187c4af49bb840a24cc41189bb125624dc21e86110bde506437d85df277526ee06782051266208c3aac7550bce18442498dfd12bf125424c86410c7e4f4c2e7862314c6257caed89ba8eab286c09495bb104a24548a087470ea9286e24984990b1524ce7088ddb092619143238e311c5e4552411c6110f52198433984931266286c09d88b50ec2244c2c78823025256ea708c493205d37be48c863c840b37a4249820503d21ea4330802300320044339801f14ca37bc4998a1b01c2033c09d874d0ec23e3a50dc9330276286a6ecc52720690816249892f1bfa0812497c61f0c46246448ed469092a58540cc89c89233188453e4205840a184431e85c114c6158449742058c2218f42498dd91052155c24a8a75092e126431696270a9a057c07482050b9e18b42b0849509322464aed891c9c130634476491d923a15844dd4dfd917e376640e890b1bb137be29285231bc537a624984990c2637a42c58deb8e8e04a407f4de989261264b304de3aa5e52826edc493207137668a094c12b750e0e28586e086fb0e0c1be4dd58cb637a22d8c06b0b61374e084808a8f6310ec37e86090f6135a63408e808d3b1a74829904709ae40f25c2cb851fc6166c8214b858b32165c7f54b2fa596162a35ec78520511a7634e904909b640ea34ec4ed09aa40fa34dc5090d1e2342163c6e9170a1c32142c615165d092614282c71d823764b3e8249190e1a7474983531d8a1e2c3c0869a8d3b1e243c8869b9d8e1ad476142c784921a6c6ec8c870d3a4e241a986bd233613e428285072cfa54ec7088e9b1bae3a44b2d86c31cf2464c13b82c691173a9c3c88ee28d7b092434e93891c2a376464383531d2e59f434f869b2336141c28284f91bbe3b2c7598e09005609fc02c888a8d3b09246ec86bd0d3a38642f685fb0b191af66ec8ebf0a0a1af46fe8e9a8d7b376475f85050d7a1e3470f8ed08d7b1af476d4c898bea17ec2da8dd31bd6376c6ef836d0b2e35a235ec78f1d95109621e915729410a161248dd91baa0a1472342c78fce59a46f742858aae3764b3e82851c263ab2142c5570bea17b43258dd924520a14b3e87a30f82475435d96851dc50a166ec919b050a1a7424987a70bfe10942fa85ed043a0b1c27e8ddf2452596c6f1428580fa155c6ec967d233648a414287291912144c35e8ed899131acc35a8eeb1d9e1e2475042859bb2155c91482492336497cb3e869d092608741428e130d664752142c07d0f4e17fc21285f50bda144c14282c719123b7a92fcebf0d8e01f42ab8dd92cfa12f428952299bb21a7402782490bda17eca524ed98e5a1ca476c51d58aae582275fd19b1bb117de3d185f69d7701a4a484eb7a4ca4d5a758c5012bc93ab635996089d0300d4b4448d78d6a235a70fc78b0f223a8a70ec059005606dc048438b8d860e2c3ba4c899d021d8c20d84211d360e7c139836d1911310e3d383011885386602593769bb317ec2f68dd90b11385e13991d49bb309249c493ec91ef1bec723469b89961a6c47b919b2d0d1b7635986dc95fb1e8c3e048f78d36092402088f72806321c57e96831d6d2bf634d824911ee321c020940315fa13447214afdad063ac247bcdd900ce17d400c869b0f4e17fc3d2821d15fa23dc75b86911c2e19da47bcdd900d21a6c70e806b1cf6092420d842111ee0ea413a836b073a1b3c6444afd9bb2106c034806b0492108457e84db11ee0ea41ce8e7d1c3e0dac13a8c8a91ef1a6c2f685fb11ee02bca514afd9c863764033869b099617fc2fa869115f9385e35985549bb30104265824901511a6e26582490d3657946ec469b9c2e384c265869b23363ac234dce1709e63ab470c877f2cfe1a6c7684e198bea125410e85ed0f4e17fc212869d058e3b4a6ecce171bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c14b866f0cd2198424a84970ce636b42aa854f0c5a155c4ba89631bde22f489689c914224dcc4de4019803e006435e866f0cd2198433983111b5a28444958fb6803f078c3189041137d0066334866f0efa19cc330801f1b5a1d8c36f8297092a008c00c849712ea24cc2aa862d146e067c493c461124d007e36f89750efa007c3b18465092a12644998937146e18bc2da493787a63f22499ca61150e2a442b58a23135e248e2e78a8a8efb0c4435e46df8d7a0c4436f89230cd2006413286610db61d8c4eb877d146e1d8c499477d88c20f6c1d18fc9247a07243be4923862a1af236fc6df0d7a0c4400fc6bd00460064008801f062a4aea36fc6df124619a4339921b0ee5248e35e83110dbe19a433786730cc236b414b8495092e248a495c2970cd2125424b8673124758ac3b946df8d7a19a4330831506221b6c36f89cf14161b44831491ba02e41ac1778fb68dbf19a433086bd062a1b6c36f90630da2275a36fc6bd062a274c36f891b145e405a36fc6bd062219bc33486610ce636b436f8fb6923b512431d46bd94c22a1c495860b12461af445f881d1dc91af635e89370aae2984543863f0c82187c311891d12c525ee40e88bf2cbd24ae49189ae924f0f4c9b649238c36110c00f94e0923f35cc137827d2125246674990088efb198433984931d951af635e80110cc22464122921b08ca19a43398631227a1df400c80230022007c8c292bb146e275c803901704da09bc8148ecd1e29246e1ed8185074523de0668f7c8d7b246449b855713d2298454386690cc21b6ca1495c5124624ac231844512f6122435e89cd123e25fcb1980cd28a257a47b446bd950e249c2ab892b124619a433086db0022091435e88f71306268437186d10f66265c82e46bd802219841228e290472408c810938d0d7923de543860b0aae571447b89892c5e513448d48f7ab8a27cc47b86d11ee5262674080cd2abd249e33486610db6004412280190ce649543ba89d7047226241dd908b13c2249c1368e8093130eec4c4497b8cd2198448c86db07b6121c334801924aa004433082452012419480c827113ad24ae4bd89fb0c4624ac4d34919a8520c4c49b855714c22a1c491921b128a246450089af14fa24f62e09450924744e449189449257182c102944d1279248e4d78a011422241248dc92312364b9c495510f8b9e2a1a886c5cf0c7924de008801f01c619bc3308711126e29d424992029dcb26bc53a92e7140123de47b8922926f298449b8a8693d31e8c530866f0cc21c3c4f487c11dc9430e5308a86a18329d44d780cf128916462498499029a1642545cead28c129be29285231ee91e1e22c94f48eff1e1c3bf910f0f0642da3bfc77f0f1a430a3c3d0c122261e1c886499793421bfc4cb49fb9342081454549e993d22a2c4fd86ff14dd4a9622b8476a40740bcb0c904aa34b5954320515587fe0fcc1654a37946e1db453e4ea19d7222526f4c3110f9129ae21c91a4937f2a5c10289ae8a83188c4e444a1a2b6082214bca61150e2a4453a855f052e2a445308a870cde26fc6f48a750abe0784330870d152e1bec8258e470a8212848aa42978cde19a439289bf1bd20ba47618541052d26fe5308a870cde19a43929185152227244d78a750c46474c45f88c9103a21ec973927114020c4452a49379d4224dc2b08a6a8dbf26fc49b4297a08e125481d8a61150e1b7c33486610926143c28692a50db6258c13582970b2a403c358806524054a963348661092a124c28680a30db549c622c94ba9d43157c750526588625062897c4311f7d25b6b16912f28e125264b682051291269e4c19671134d2826305842f2ce526f64de8a090c46117cac1863aa4bf227446145d98bb211d249ec93d28a627ea4e1d5f1117d25ee4e1897aa4534f3c45f51d5a99a244a8b4c60b1209209e413863aa2af0f4c24449c3840a270a0e1c12f038544e63058607132d4326413965e94d3117c53449638b9e17044b15083a53a1d82820c7a30c32455281ac3c30e9a10c445a93e9122a0ff4a6150158f8241a27f1c76d21053e3e22887609dd711440ff45918c361642760c43f1d813b7ea0c86fb122222742974edb892612643ae86190b211abe3e480c284b71abc12d4ed988624fe2767c62f2bb53b2e2c787611d8f124c24c8ec58c32162a761c7a303c218748aa4ec1864e0f4c1b04ebf864e0f4c230839c9d674b9c756d17b0c813a862b5892a9d37395472991549d273c5c13790189d2315ac31f4e81819a57147b24e79ab56599270fc5611f85298653086690cc21b6470ac5710ca528be1268a2e94c31b7c53084950926384e2b8850c937f26fc0788a0a942327240788a1093d327a4535870313e527a637d86fd13d138465c28fe69beb189c2db4de98dbe298252bc46527211b7e36f8de909b6295c26586690cc2124c36c90329bd3124c52b84952059295e36f84cf09ce12546f4903e8f9f18ac30b864c8dbf1b7c3e782a914ae414a52dc5e708f5295e52b84d1092640c252bc49520791b7e24a903d099619a433086df0926414c26890308f9f124c24a87cf1bd2266eb0684dd09e613a48644991899e136c79844a38076128a42cc493093221623e7c6610cd2132c3e78493092a584436c8f4a8f9f198433484cb092a264426787ce9323124c24a84cb0cd219847958f2f09b6) (ReplayFast.packedGroup 6 0x9ac73883691cfa3d947b38f691de21a1c19c802d046620c441c883d0fd648e470b8f6d1ef616cc7b884cb27150d661ac846108ce0c6a1acce71001e00747438e9301be37c41108df31cde3a04111821f073a109c7b48f67043a3d947b883591ec20cdc0dd894703b61e441548f72928f25444a3894d0eba54544b4435986b2161c38a8f6b039200ec3448ef109d257cc9204e93843e3a04111839f0cc619d474987a321053a4e0f08663001e088400b8223003a274c213845123f13a1e007801d1ce2038c7bc4e819cde39c4007801d06d20f541ee80e31d0245c47434e8993ba1d344fb4e878cc619d43b08f79054e3dcc3c58f709d03087c7b3826b001e00840ae8f61054e0a947b98ef10d4a015c12c88430fd6464c7b84e6f93aa39bc738800f003a038c10f821d1eca3d9c1368f689cdf39c473e8df31be239bc18f4e7d801e00740714e7b82123c5a738c9fd01a229c2737c46109024592736ce6d1302033c4f34e6d81a25802732c4670619398e4e580cd12f90dde191837696431d749a14ae981a2033c5eb478195d242a43c090ba95d31e0c3c4910495cb2c845728ae90df62baa730c6230bdd045608a94490c7d2c6609d8b189cbf04ec56b4e5d93223caa72dc0130012038240fc81f2b753966a4f82069c870c9c1eb83609c7f183c06792969c6f1164a83951c9c6311ac91a4e0582d2170c1664def8ac2396a6f3c5611bbf181cb39401188d600426ebd449022937462e1863c9913110c30b93a9191211ea6afc6311a6f44d4a9489a69993170c75a4c89acd628bc8a44b538c46547254bc43127ea11da548c4bb2c4d03f615a80db01fa5082545c6f12a852a1ea6a887314fb04a440e95ba94eb539c08b4a61a25a445a52ac5752429293692f852a802318ac91a80110a6920ae22c882b040d25b61e7843112d928fe272893285c700b41378057295e096216ac2d505c6109a3a1c6b50e8619da04cc09f0132009251bd23b242928be05a8045002128a689a840b23b5288e3ae9132942f5374a224a118c2a18ac228847b2752517c91a8535016a00422fbc6890bee46f498c402980a600a46e94a0ba09e3edc0868f149407189c95c46bf8d7e0c041be8262940319f435087270a5245ca008c011226d27ee008950c93e70044a6949e9802251fa4f0c0112bb9275e00894ec93a70044ae0418f8022063a0c1c0110305273e00892b6939b0044ade4195802206524e4c0111f3d26fe008955c937b004494549af802247da07cc01101f1269e0088ee8934300448e241978022065a0a8c01102a1265e0089188931300448eb49838022407233bc0110ced0096008802492ff1394969497585c24792040c0570102222a4b1c7c10185256608691ba9293012c998494585363ac2419d4b5122d17de016805501210cd619a85f71065235e3d285ed0f4617ec3b086990b1520ce71f87911c590cd6721833505521b821b6c36d0847108c66086fb198d108e38186fd1a9d0db66a88cc90dfe357a19ace430bee0cd43708ddf1bae09243d2841308361e8c210829106da379c4e8937506ba1ad435b8587073e3aa4644436d9bbe1e3c6eb43359c8617dc370829104d609244198e65066a252446b8e6e866b092472c8e5d0846106c21084ef09d213748008e5f1cc614fc29e868f12c60cd4702830d1cda0e7c73882ef06da280a46bc2491cb2015c72e85ff0bea17b42fd92831cbe1a3c4a28e6124c6235c73849458492396472e841b0842258c19a839f1ce20db451448339c8617dc370829104d600b44a2894912b2258c4ba897f1da63a944198e8892ff00b44ac896312ea108420d839f0492104c1af897f1d2e39f419c836d1a6d25fe3c48e2c92eb3a8c7688e871dda4e2c8e18e1692c7106c21085b3073a56d24acce3f1c5a00b44ac8ebd1cf620ce9b88833271525660168059270a1fa43f3919923564dc49178e8711ae3bb24a4ce430bee4dd435a8e2d1c7e1e247284945928a38fc26e8e36928b390c8db8e3f09d238c2499d2bf237a023a495c28f269d222e02b94a68bef17dc72a48599d4e2164ada8eef0f123b5242cc88b1da91df601f80690392029a36fc65b0ee51af622c842f0c1619cea8581f08cc30f044b6459d8aea16222c8c56b1f85150620e840f06b91266059926e892f089c1644495892a2d5c1e18b52892b0f241e78c7e8927003490b437f83b60dfc0e942978b3e40f2102c59d10d9006621593fc8023006410289c908b2298454385410022124c24c943d052e26ba102c497040a125454b4497892e26ba24ac1e30f461864ae54297803210bc3058297092a124c24c8d5b1f8604a42ab91e10b151556217966c892f4a7400886610ce607ec7c785908033006452a4011a1860044319910f12e9004600c8a550022125c4d7454b8ad6587224bc54b12ea2a5c1e786092c36125a2a5cec30c3e152c464887b1d5e25d22a5c5550c79008e304912e802307a400886bd0a95004600885cf1291004601180111d8e21643ae815c8d7b251400c8205117e207435e8959149a518450b8edb025217cc51f46bd8c1622fc40e81e9085e43040f8454b8c16125e14b8495092e18f4320861f0aae152a337c56b0c8119a697d88be803f09e46e84019928a0064a148a61150e007c2aac60714e9007e00c801f14c218c476187c10c363a6a00fc77d14c2)) (q (ReplayFast.packedGroup 6 0x474c17395af11862324378830f01d21f8443d873112fa1c5c7558b9f13091f8e1c387a3001e0884111801d12e210a40708df10fc63df24b8c95503da25dc3958de7132525560f6872b12aa1af44e2495583da1cac06789b711fb10bc22c8623141211dc085950083db0bbc4c589b503da033c51d41ed85de1cac3118a470ad6262ca2789e3089e182c31f88bf103a088c10e81f103da10d40949495142920e63118b530ad61f923f1ca7d084d1926177864913322942324c64914a11cae1c38a8285df1cac4a6846305dd0c868b886710cc60c849b787108e570bbc3d183110626003c00e80df088a118c8b2866b0cc6087c10e8e231be2398c36d948285df2a1c4e28a8705de283495480f108fe3ee2177ca87255211143d186710cd6087c8b28725141a38946ff82ef1c91192653894b713550c86a05832088db10ac2c84399886a084a1c3c9b3107225346ad838708d6119c4aa845308f221c443a912d102a25c433a866b0eea28cc4e281671eee080c53c80e92b6e29742b884bb146d0e1e1c388390fc628321c3c9b308de356c51c874710722534338866b0e4a11b44b883cf151a11e443a87df1bd618a43b1838707321e5447e8fdf036619242ab946b14262712324c6c70c2a19243d990a50e5a1cac85c4deb936611bc6ad8839129a114c4b883cf08da087c6f583a302be11e4438912d138a53ec5064deb8c5220e44d983a9141a11e443b87fd22e247d40608557022603c44e24a39936611bc51c88389ab7446c41c4a399b160c6a4d9c9a30f7e29424ccc4571419263e2b195472a8920e6538898f13461efc19087a30cd6198c0078839089626ac0678999148e158c7b785710db212ac4d98a389073003c010815d1ab60fac41c8e651ed1356e3d18221043a0d6422782e70f6626ac06789991eca3de47b0833d142926661108223019e52dc6f89634931f268c3df83210c2a263c9ea8a71138a26ac5288459296d263e33586750eea263c538866b0cc6003cb2c86d9095637ac4cc80cf1ab5263e3358663001e596436c84ab14e2263c4d98e65819e26aa4d9cf711ed6139c7b9498f9472263c4d994b69bd73dec81b906320b2033c273898e9ab73dc43c28f72934718a44d14b9f843e08847324a8783c61e8c73e47e388a24ea4060885f129a119423486290c2a1e8c54687e31347185432647e38fc6158c53847e38cea19ac3ba87c90ce20ba4392821f002e2a1c5288ea708f221e43f1811301d20bbc4d192c11f82402a4d1c62b03c603a417792c11346403a543c66b0cc641ac82685710db241543c2905e94fb11fc3e449d796a603c48ad496982ce3fc24b2c42f0c1e07ba4abc43d0c12356c19e9596884b121c80c43a792ca0e9c4d589d7152625a454384251d5227f2212c42512ab0f3c1db8954884b087c10e8425081656e44ab8a7c946311a45cf496992ca0e9c331800f004219d44b48a9313ae37ac4d549d793560e9c5498a3113ae189c2ba85b912af11544ab8199146528c61d4842f08ea3a4c43987471461275e5498965074e26ac331800f004219d44b483a908de19ac33a87c30eea0e1c1ea866b0cc61b6c0078221002e00744ea8a8d1d521b444fe8ee31dc2111c4eb4a8792ca0e9c331800f004219d44b4c76102ba53524b2c3a70cd619d44b2896907ae184c2ba81530b161dd43098ea3140526ce2299455136525a633186750ec2189c309859d29aa072c9f0896923e925964d583a712ca2a4c543845308b251544e24a878cc619d43b0842f150e11da518c81d14612596549821f074e2594205960728aa26cc4d5821d14fb1844217847714fa565a6f5c447084929f63a3887314fa0d8a212c223043a0d7c6f5835c874f26ac1d3842492cb088c10e9510874f19d43358773152629e41d3821f044608741d483cf07860e7c4b88e9b143d0e9e3088221043a3aa44fe83a7103a242c73f94a1116a03043788ea5143d0e9e217821f0446204c439947108ea271422993d5073e0e9c4b8815f12ca17240e28941143e021c1ea89d49d53184450b8940884b19d43358773135610bc111821d152629e45198ea70c2211543b68555252e109474988730e8e1d3440e8a1f2b7604a41b2844713fa0b0c8034ea7876e28ca752c44705cd3a8e4b491a29d37102ca884a2da2f2592a4efca2d13bd3a5e8fa861327893a4eac884749d0f17243b687969367116422a89b29d03188c2e78e618c1218f2518d5bb02525352415c5c9105507ae06681ea933326143b68998944f1824acb4a1381e228324fbc61d1dd520e641c8a13144e0f044aa49f1887617ba4f3c9e3136227dc4f689f113ce10c47304a2d94621bf45164e7d88ca11148b24e7192222454428887b18460ffc2394e6f8c2e59626f9cffd1e06404c137900493f719ac331821f043a402480c827104de41942a98f1681ff4024815833701fd268e29d92689303268c37e898092d3198c00784f909550d063a3834092af11644e240ff867203fa415c62502d220aa4a8c6290ae219224a3c435295120e641c83af0756255a41cc951076a28521acc00f002e00747388e6f1d020d643a38839128e27ec06f8f6905521e347b94947943e0d647408e71001e087400e80e3128d25360f087a308a245924a3cf6506723da241cce81043e088c41c839d23e6118418d4839843a39bc10f8e8106b2) (ReplayFast.packedGroup 6 0x4e0c04740df8752016435184ad037213cc0158e4b1c9e19fc13e80910fd21f9c83991992356121c11984b725120ccc5c29315202e0a341c483e88163416401490631fb2010c0d190070cfe0cdc27d90430d461e448149073054a13f4243888d112222544029199101a21140588feb039a4a4c1f7901706d209c491c40b1806e085408d8063035e166494092a106d202c41f48333046a04cc16080c703d2037c7bd44fd8052418c351804325124ca47f544fba0b200a4831804309fa1e2c9f7906e866f010c01490630996136c821806d173e02a20d1c02920c6416454380af011d024e8e89016811f1e2c837408b89b22562014c029243e3c52014d059011e3edc7ec807d005606e4014817704d60a9c14e82912052076c80383370126413c50584ef0116410c27d8aa48127405c7db805326f63dec6e987e90fce466441e822d046608c4160865520ce095c049891a82ef3edc347817726f6141436e92571ef641ac82184dd26a505de7db807d209e282c277808b24ae410a045c053011a1f9c8d591d126a2405c916906a80533f6482c81b90056023c7db805300fa00240148feb00ee01d4821901709ba1ac40458177141649320bbc68f26f6141436e8f7b26a641aa045c4dd0056014c13582a7053a4a344ac9029200e1fa4827919926f637749a68f7b0586419a014cfd920b206e4015808f1f6e014c03e815f03a6068c13582a7052240a480b81770052022c7bd937b1415068e03e90590346401c33d901700f609bc35b84fb16b24cac277904e8cf73edc029807d0d7201e49959043170a282c26e92768347002482c8fb729c63dec08485470b762e14553408f9fb2068c004806700e601c478a9043202e00ac0479007053a4cf4a0190591506137434191b905c9068e82c8e4d0346401c33d90431422405c0278fd9060e3c5401584dd053a4cf4a0193650d0739349c59029227625c233dc04f0a8d068e7ec81a324ba405a0d1c1a3208614fc040904e83470c1c78a8037034619ec26e90588cf709bc91941a383724162047c3071e2a09bc016806f00e63fac821949920b102060409063060e3c5433d808120c6023c1539029060e3c54016805704de068c04887e7236e4bac82141a3837a4162047c08120c60c1c78a826f005a19ec34184fb20864164a4c8feb0daa3f64047859506b64e841b481a9231e18bc95c408f8102418c1838f1504de00b434184fb20864164a4c8feb0cf61b547ec811d00ae393472888d30fce023c0488f7b035229f48fd91f1034611a48b248d38102418c1838f150d0613ec821867b25d51b560409063060e3c54137905900ae23fa341c08120c60c1c78a826f0cf61a3c56a810f24ce3dea33dc4ef20b10c1e03382a9263502060408f7b016a488c833872d060e3c5433d84ed20b119ee033804904e21a9433f86d511aa234c8cc883d25d6410c27e80a9014e0a9481491a12696356a183c0811ef602d491190670e5a0124138802d09e219ec46a919901060b048f2408181d2392c72783071e2a015c278810f27020202183c2710cfe019c021868320860194910906b060e388c82c8e4911b62a1a724d05901461e448148e25a5fe41ca711c043015237ae15288088d07010c138854909fa41ac341927520cd356e7ec81c91fd5228e835853d209d1d269c9903686af09ac451874920de4af49dc8357069240a4ae1827f1e291d26350867d09161d2445982171d6e405a451d389275e41bc1a89108901340a43edc79120b115be0358041050d0d3e81b867d0916416413584cb1c9a394436887910f1641cc814906f090e02bc8038215007609c480b8d5b1f6e37ac28092b324e64d8c8278feb06d20d3c02d81a9039e3f649c9890d023621fc44188890b821f6c40488a325e615ba6f5c4871ab63edc967906b206e4164265904311c222349be917f23320b0443e89b71fb20ccc8e64d5b85fe0c72632cb9f0f221e2c839902920de121c057831f200e0b048ba4b9f854a2a1e3c89028950701bc0398b8494fb06e40d98fd9145e3faa53cc4512c1516f601784e90b7929962749282906b003400481a28d07149c3418231106a1c1a52ecc83178a32a46528b5f28c245ec6644a47885e3efa51cc3c30bb128de2189506944710bc4388873225a207488b81af03dd0b5612482d4942b18645114661885619824a4c2491291264626e8990942709248484a1184924d624f3c61312a11d0e1118742929b00fc75d4937929a28422d8c461126d1676309859c85270a4c2d8438385520e0a4dbc6892cc526d6124933e93670924734499d849239d24ccc1e32a31264e22b9554819710cc06548b9885622e24c2c3bd278d25f61248c6492ef10ec9e5497184924d52143c249050d255612494c88fc7181c64f47a18aea2a422ecc5d90c791cae196817f23e519263d19552864310c47e2887312165064538402194a20c8450686750cd61dcc839821f2032005c010846b08ce069c7f6837314650c86506800f002e008400e93c3064218243068a6486434f0c229965708d60c8438b86710cd6198c38689e729f20c3c36d4321864241b423f838783da1f0a190c6710cd6473a171c68705c507b60f6894085df0eac19187a083db07b419082ef070e1f220f6c649230a07b44aa89770fc603043958623133a15ac3248221043a39b44c9844f0c0e))) (q (q (ReplayFast.packedGroup 6 0x16f48ba887f111206cc41e88cb0fba095c12c873904660bb408f886306ed023600f901700a240a40409379200e09bc153806320ce00a481b868100ae023433386da811b0d5415389d10b0a4e740d483f1090e1eea040c01f202e4164014903700c6419c3408fd9122e21fc8d58057106609bc80394e31ef600bc0dc88890fda02340848fb7021e04cc827406380a240a400f90170052018c137900726f25754b3c4063a0b20144814801f202e015c014903700c6401c9bc8fd910661a1483783532cf1018e00f901720d61aac82c80512052015c0149037005e3934728868910660a9c7ec8063209e02047bd935f1f6e14fc05d904329323fac0e5809305824cd48d4409380de0c6418f82e90606120412b842710864bdc44991ca81030b84022831f0632479423194e501c5018e82c801f202e015c01490370d1220cc7ec805120520a9c35589331ef60b8405594b30631014600f9017005240dc01780510102210c3f5806280a301448038029206e132c26990430d6e52c2040c01f202e00a481b802f0102024c4444081803e405c02b8273005240dc04080d900a2401c82c924320de08547ec88330d02419c16d9278842b0a749c440818102410c0289007005240dc29f904f053a538c7bd85251ad212748338df91fb1020600f9017005240dc0178081112a024e3f680628103007c049405180a202043f480dfa2fe037a099c53f021b474482140df80521d2206cd01720d6246c9b340ab805240dc00f901700ae00bc499897f1ef6419c022927912ea41ac9b08fb68103007c80b8029206e01440178063a7164162028c029206e00e62749058803f0a44014903700a23f640408f150072401c92e8fb700a6018c814936b003d018e01c90070156020478a80511fb23e74031963f1fd62214837811b100e38ca01cc03901023c5492e94e31f6e04247bd40398156020478a8029206e01447ec80390d7249747db805301b21fa48bf919900c640a406f939f200d037e13c8dce81b34dac04640ab81023c540288fd9036e06ac8148f9d1fd50206014903700a23f6401c8e4d136a01ac803947305d202047bd925d1f6e02cc1c1904f0a4a042c967906b015603641619067258a132c2818499208502ae29286890fe21fbc46f88830e0e4afc83384cb2589020603580ab24ba0202055c50b295502067db904f010202ac821850325c902ae7f5805b005240dc72689b5200e1a2435c958d06d201447ec84ad099a41645c2890c810300f401490371c9a26d480386890d72563403580511fb202ac82184cd22a621fc8d588e1259e41aa028c0510b2a020478a92c720b225345c240818102413c01490371c9a01f401784e5021a3fac02a80df200e4de44a49389205201c483781b114161a1404687e922fe127c291852520ce0a2c7bd40df821a3fac040904f026640a492e8fb701be3892099c029206e13940d882790bed0436040904f0d72087c726811d1f3a01d4a87902912920ba4146900720b206f410a8029206e13940178053021a28fc0488f7b0fce01143f9927f0049020602886b9005240dc0408f150dc213fc82c9043170a01647ce950f20520a34532906f0d1a1b6a040c0510b2a142c9639059083e2e12028c08100a204cc78a850b052504ce01490371f3a3fac03188851162416427481b30ba618cc83984870f91018e01490372c7e4164921906e80a300a481b808126f2401c827806328e64d5c028806b20863c5426984b3111a45fc4bf90670d165232031c029206e02049bc90070d1200ec7ce8feb02663c5414984cb0a06410c0319327096504ce0409379200e085482780df821a00a481b84e5060241ac06f852325a61ca42b640818dc2020478a90291c9a132c099904300f24d5c82c8949051a401c92e8029206e1a2478a81bd1f6e0bf6029939c851b39347288279200e012c99e940305fa0d1c8a6413381023c5402c84cb205200a481b90590966223444a917f0fda490c9c2906f2712401a040c94d1c9a26d48038feb0102132c2858503209e410c0318132842b49747db4133805240dc259888d22fe4b4c06fc8cf20cd020601f92d68053020478a80df20c600a49299016805300a406f906320b2020478a85090266410c12580650d62085420f8feb170a0c1c34d891b015a073c25c9029112a0dac75c421581be418c040817785523c52099c0811e2a386c06f9062810300a406f90630102401c9bc90592052161c045c78f20dd0206016802901be418c82c868f009a151c25590430a0a413c099901704de52643588feb01163edc0378080826700a406f906320b201342a390430b0e41bc0999029005a0a547ce8feb0366497433d817682671a1c0169385067209e49ca40df8052161c058d06f011f1e2c82c40298052418c82c81332052023c014906301be410c0999029034641640588f151fb200ac7258e4f0cfe09f410a901700ae464c98a87e90fce057c8cc883d03a608cc12c833306d20fac2439072842b00a483180b11e2a09f433f80df208604cc81481a31fb241640dc84f300564a6403c828d1fd6074c8e38b5926ae015483584f905fe413c50588d883471a94350901720d601e414691c6826700a43ed906281bf3f6482c80b11e2a00a483184f300b2037c814827f2522387206fc02920c63f6482c80b11e2a037c047d007009e) (ReplayFast.packedGroup 6 0xc6c0f6894101560e9c05740ab815602be4f1943f131502ae4d5943f13da15ac50480d8812707b40498441088610fc24284810cc619c4387821d20d21bf44c080ff13b9024e0f686710cc602ac05880df22ca024c38789c50bea17b44a0800f226a4794a6f8e6d015e37ea049c31513aa02ac06f916501620c544e281ed043e024c07b80bb0df629c207bc6710cc61c32049c4870125037e05881e3138903668c289b0817726cc741826d1d3902c60f686630ce202c4188870f062602ac4a0835901b245947298e45090e1bf44ef80bb1c510366331867106221c3c1898e551c8e121c37e89df1c5a02ee1dd89ca81630804055894103da19c433586630cea36b405880f11bfe38048b240b18ce2198c3868a070df6391c7229164815719d4331867108ca19ac2318dad08fe25040f680ab062a1c3c4e280b127ca276a058c0f11f9602be37e89fc815719d4331867108ca19ac2318dad08c211fc4a0821f1466271450689d501e209347dd4093843e003c0f191650bea3a344ce853504de4ca46f6408f8c122a5a046c1b503623c3a045cfb91cf63df2040d25b1bc1018e2bf84a9260d01566da8213183d014e5d7951518a9011e1ca838f084d00e610e8025057626249a38264806b046c02d87cc8053016c05980f6803f00a481b801f20c600d42739058806b007c01a8029008e14540238f15005240dc00f90631bee011c78a8039006a007c8318029206e015429f84bb097e41647db8053250e4e1c7ec81a9036649ac7f54055805240dc0238f15003e418c8218059251e0a64446405194b614d2023c01f20c600a481b803918ca416201cc03920ce011c02a8f14808f011c80b826b003e418c7268e5104fe09f48148051200d015601a801f20c600a41a74047803e418c13b82711e2a395c8034039806a00a400f90630072405c13b8046807300d4014801f20c600e4803827d008f0d3c78a403980c609ac0149037003e418c33e8e4d00aa471c83586a10e4e1b942b782871e2a011c7bd8d690a5221fc4418887235616b446e92610e0a0b041ab803880c7007c404906280ab09ac00f9063005240dc7268e5100260024038806b00f23edc78a904304fe40a493e805505b20b3c7bd86bf011635a202ad27d048209141a1865b0cba462c13182bf06f9014634b82db283a090c0058009069a0d0c133918b0cca0afc1be8260806b00d478a8029206e007c8318299006a3c5400f9063005240dc44688e300a209ac13f827704fa1b443659029202e401c01c8e4d1ca24d5c9b182e906020b5c1a6906b282a1c74372906680a320fc3f480351e2a00a481b801f20c619f482c837b0f161e44821906f205241cc0d1848700a24e1c41981a903663f647f5835525320fac80b836904b1014602b8055202e4a647f54039896a410a01ac051003e418c01c9017005240dc96792e520d63dec01a8a0120ce41643c5906f0f2240a46e4907280a3416401c9017003e418c031900704f640a41498fd900a2410c3518029206e21f443f91ab25123fac0e68fae80c700e4144901680a300e480b90270b2a1b14ab0806b043e00a481b801f20c619f414792e5256249cc9ab8fb706d2521c82c80511fb221f444487dd00c6010480391a120524acc7f5805b1219018e035821f125600940c6832d2861014601f841f004a04842dc40398072401c00f906300a209d481480af0161014601c900700a2395c83340518072401c028904305365792028c029206e007c83186a50cfa4bb401c90070082007c8318029206e1cb4827829b128a410c054805122fe35a47bd82d92b8d0146032888d251d00e600f90630d4a00a481b82710072410c06f88d5255a0144833872d0e4e228a028c01f20c609c4028906f0de2018c82c8791205241cc3d98487192a323423c8431228d018e00f8deb20c5014600f808f20c500e601490370076007c83182710cfa00e4152902900a2223444a9199108a08cc1d8923880a3007c8318065251d00e60328029206e007c831928f007609c4446889523322114041840905824c0200fc01f202e0144803808100723c540149037272621fc8d580630a060432031c0630dc101460289058811748ac835405180a23f649bc808a80a300e478a805100723c5403193452086020400f9017005240dc8e8888d22fe1274291852520ce0a8c7bd408ba052018c9c4808a8103018c01c8f15005240dc2659059099e410c04095e5200d020603180391e2a00a481b9059099e410c270904f1c423dec26586b72936419c29482c30aa64c7c346803f20de3f6419e84a280c700e40bb40518706413a01cc029206e00e40289029003e405c014903720b2018c0408fd9011a401c34882a12369023602b868904de20ca040c06320b20144814801f202e4de480382a7011a02049669066811b0a9c34691b4810309bc01490370d12015c0178e4d1ca241bc92185bd22ea21fc44481a903660b04161883d0fba3fac7bd8233023a0114199815d063207cc0fa82e9060a0bec2c48253084e15dc1b4830a80c741640289029003e405c02b8029206e018c8338081011a4de4331868d200e41bc13792430b7a45d443f81b3058620f47f58f7b145e0362046d06b00c6419c3728029206e1a0400f90170d564164028902900ae00bc10b848b1c96393c0409379200e09bc046906f2486)) (q (ReplayFast.packedGroup 6 0xc1c4988a67060e291430d867b06e21c0c8c689ee86e3122c247837706e119ee18380c101a207fc22689ee8ccb24ec536814d060e29fc30386210ac2122c24786650c7622fc44d852d01a227e422681f68ccb0c1c53f86070c421584245848f0182199233bc3070c121834533467583be123c24886090f3a4c3a2d1c465043d0a7e248848d053d082e23580f904150dee1bd897288030c9ca65437b86f605a42d1897902d6261c23487fa87f31244247863d080222f41fd83f910d9168e1bd81690cba188433a89c702d6057c54a8a350b464b7a33ac491091e1e743048e39261d19c6234931c8b4711442d181ec8cd7182451688b48803124424785d90802100c98746658c7a497c29645a380e6123481e45338e0614ca1bdc65d135a0dec24684910c42168c45488c10c7a1824332866b13820dac525466b891a124431085a31152230431e86071372294c22883428ccb1974310848d0922168ca3688ac86f7123424886210b4622b441781df040e100c1bd86638c0e29ca32ec307150919560d191fc8c0b1f1c06145f788a20e9e234800e86d7110c1a1c465001d0956221846504a90c8623280f725c50c1e1d38a53060e26b430991a3064216e454a43218aae2a3c1908a72860f0d0c0f48e1528524a742fa87bf151e2a541b5897314be28842e283c90d9e1d34312830711561e6a2fac61727b10d0e1a18a7a8b7318a42d644a38916123c067860f0a590d1e26280a686870e9c52986271c2a122c539834303d2185c9d592e30c9616b40608557068e297c54a8edf0d9e10dc2518a210ba20ec68a28972868f385452c893507620d1c4b3434394e6189c1a185ad0b7217d44d68321152917d649a8a89133e16f6245848f137516e62ab92128763122c24681a90ba20ec2251c48b091a128a2d6c6150f7e19321a1c6050c9a0e9c1a187bf131a183c51e4343868626943078a6c86f71244246837a893b127453d43a7874e29ca14fc1751eee0a7c2d14585866a180a2b7c4ab0b390e9e1d38a8e8a8f515c0c385750fa50046226912701b611ec06e8010876302247879031076240f2295c74d0786183476c44fb8eee007a251d03120a646dc81e43b1808601b405343a789f60e9c29585470916123436783b112d60f3c2e884f52c8622621d8c5470a5613ec1d383b109461b3c22c943b143a0f0c8c689f90dfe399ca7987348a57128c27d85470762116470a848b091a1b3c29586f10dfe29e4aa189ff0eb22884653842b078612ac2398877112e13d42e285d114f644844b9452b89f6128c245856f11d6226c295456fa88e151e70a8a5e8a571d2c29743a78916123c1d344fb9c2a151a251c4fb0763128c4d683b1138e3854245893722e2217ca2f846908d6030452f8a0f146a156c29589ff01b6250c2b68973011229d488a456d827a060a295c6ff085a5034a95885287632a5470a848b091e1bec306843128320ec4488889d0a56156c49445478ab6297a251c4a312850c86245848f064113ee53984fb135913f630993d889f71164a5b894289f3484432884ad8c2a1f0a1d3c4310c1a0e9a1d8c4310c1a0ec2254c4a72255128e2b18358893f122c24684bb0a3e0c0c86384a7032d127651a84818eee037a1d8c48b091e158c1d3c6fb277650621cac6d1010e0894141438789763b3a1bdc293114e168a1bbc911113a14ca1b5c9c7048a26b21acc48b091e5514307895e86af077c248848f0bca20bc10343558ae2484a1a9c15929a90d3e306834d8df62a5a1a3c14d133d0d0e308860d13290cde37d94a086431bec3aa4307892212340b485a2860718bc9f04301810e0f140e342ed887e472216ec7470f350b5e2e7961c84431f5411042c38c82512438042a3aa861d74a7542a1a16e3d5c1399092853b57446d74299a2f60e62149c48f0922212a146c3b7077a0ec45bb40b18c2a1ef2057c0af016102561368094831f18ac0c7853485171f8442487fd0da2021c38083d127ce0b0c141428988a24542143c59b0b2e3fba0fecb191a890576012815d01b607f213dc04b280509e620a916684cf019475091d084c715aca2742599fde3fdc2cb8ff2801f003c6af4257801e28ba04cc00f01310046007801084ab003c69b4245801e3222121c00f13c1063e007818e8307003c0c14231801e273a111c00f1399065600781948443003c4e4421f801e26fa10ec00f1331085600789bc83eb003c4d740f9801e03e20f6c00f134d06c60079492832f003c0cb4151801e05420d1c00f132d05de00789828267003c33b4025801e0092086c061247d03fe92c87b881ef179c29a40df8eda007a06cc6070d3902ee0af8e58816329bc7b540afa40629bc6ec40aba0ca09c480c4093923e35cc83a827720f900863a69596803b15acb384017a80a11e2007ca8d001e07b4549400f83da024c3e1800f012625040f68017003a0e9c4c58fa714750076061856b14a241444fd821d20123954729821f203219ac3318675044626ac190802122ca0b744f982df1efa287c834823101fe255c41883a908aa20f423c825510ee1a9435593e2802f07b4049800f0ce2198c0f0844d0e1a005c19080212a81005ea678a3a801f024c0f6831b015602bc174800f0442005c00e80b10dfa02ec0108e5513a502ee33186750ec23a2483840b18cc619c43879068815f024c1c340ab8126) (q (ReplayFast.packedGroup 6 0x1a12382cbdd10462eca37ac56b2a651b7637d86fd19d51b5668a8d8328663e9c66d918d17ed00866df8021173918d606786348bcf11546b8432f8f4a0cba010c5e7004236ac01a843108ee21cc48594191b7900d622c8c628043461401040118c2e004200bc017006900a600b80288d97005c74a4659802e1962098c01702611b1600b86f4800f005c00346bf802e1f3235ec01711651a8e00b88cc8d37005c4654611802e1f621cac0170fa1044689380c10256367a010c5e708de098418d8b27072a1a6c21886110d46304c6d48c611a4e113430680f12b2e008423b87471aae21c443b8159298e44b43fe80c1040604440b380871af6328c352c3271c0d1a8e351861188b2115c61b4395964e0e546d483031a4d0e563088b2708de1a1c7d38fc52aae115c43988771a96565c54b83cf103a212422387470de24a5cadd80c10252519c64c839527a11a6e34d86a5182636a43068021253a355a352c69b0d4710c423b8873121650646d5469b88ae11545ee8d0b089a060a2f3cb9d0bce15b2344c6fb2b4502be05792028adb15b459346879a4e3e9c690468598c23e9c62c4675855a25da095c08902551976044958a8c6b447c73f45e79b1e098470a8261164e4eac0608dbd1b56367c2b186fb0112045c40094468bc703c408987f70ff244b444d93cd2a39098659382610c0a2e742f185e705ad17c67e28d288bcf15ec59345e588ae34a22f1c2611b1d16f65a5801e84c336fc1308b2708ca15142b6457b8ad615846d44437886e17ba2b6cc151b7a3e9c6d545458886003a130cdbb1b7e1824593963118c6098422c84310a6716446de44a399ee525c6d5426184c2363a24fc8fd0d7909861308dba893b36e409d8d551b6e33cc2028313194112462438ffe84c32c9c1308c63092236fa130cb27173a318c6df8d2904c22d4a248c6231b7a00741888cf684c344b4130448f986200746304261917a3a020c7d42504c201d497041838c2e4ea423d804508d2063c05a9234824f217c12b917081ef3e948a293d7029617a406d823101ee10540938182891b036c2b6433f8bc617844349477067d100e8ac86ff01ae4b9c1ff951318450fee31585ac85af0f3c16b43f988ca18c41449134870f0f3c2ec435990e222f448484751cc21e3cab8408184824ee4040435782b24f2214fc6332a990a4e4e191d2802f29cc1fd86190f460a4c0f1865d06ae1a148f380170c6a156424f8a5e802f005c14f8a5306b2250a1abc3fb053e294c14980170cba182c1ab9543144245f41e1897307f217042e58a7b14be15d41c343fb952a0fec53942938526271a14fca7308060a7c14989c7243629ec34281e3002e197430581dd0922123424787a30b821274987913d28b238d42f885e70a89100e54a83fb9286005c32e860b0ac216f214fc29f0cba005c4a18a730ac2190492f84a2853f14cc32e4293853e197431180170c160774248848f152a1e7421e85e510d60a4c4128913117e07c431f957f14e50a7e00b865d0c160a7c20143578cba1bc41ab8a8e853f0a7c1fd865d0c46005c32e860b151e15ec31f88bf103a29cc10989428af719742af8a7287f7186432e8017086a173c4b98b2114410a7e00b865d0c160a7c1fd84039c7a15ea1fdc65d0b9e17044b0429f8cba188c00b860b0cea0a7c521842f08b20fec23a929710e221e4896889f041218fc085892c87f70edc1e18a2b2aa2286214fc6750cba188c2e0829f002e182c2bd840307f6592c464887b14a628d4a329551144119d632e89430cea197431180170c1615eca28840313fe51d40788311141d1a1632e862114f51a0e3a38e42860f10bc0ba86251cb10c0e22b94b6802f0c1c00b8a8483e707cc0ab841b04ae07b40398302802f005c4d64681aa6e18fa33ec6b50cf71b6c33bc68d0d1629e2245c4c52c4d0d5e245848f0c0e157c52691d2802f0d5c33b80168ccb199442f46778a66446c54a45338b9e25ca1abc0170916123c30483570c364a742e789530cee22d48fe847b12220304226889d129e14cc4ae4677a53a18243ce8491091e254c2e585c1116a256c4b089090cca252c0ef95be86af005ca148a5303f610a40a686090f3a1244247867703be188c22c835710da057c43895ed03a919de0fd840b0cea51544e346758b8229ea332c62f0aea05140ab841b272e065c01284c10605106e31785750c36078410691351452065c20d92848cc7186c89943b1a45218f200bc307002e2a121b8c61d2265047e0ac8a14802f198c1b889ad002e2a5433289ad0922123c08f82ef138e077c3118e3d261d0bbe3178a5708ca45c442f82570a69047e52989ad023e187417783cf07610bbe487897305de250a08fc665135a19d41fc85e10bc6188c510811f138d0bbe539856105ad047e215885f28ba46140948a35141e58f4ad2832310e6217408f82ef13fe1d1c6c5467587862882332c37114f5005e00b8a7a86ef11542ec40178cba0ddc4e3862f002e09545294017802e4a7451045a19f4a07d200bc6090786005a2bdc491091e077c311930e86f718bc12a41438af606440a192d886ef188c33a4371935a0dec88d8665029a50a41b889430c4219dc245848f06ee28f42b08639117622fc4f2889b089a50dc29643778c4212442468e6107f222f445f88a5121616843c1957086e350a40a686650cee) (ReplayFast.packedGroup 6 0x1a1a248c7bf088a15ec27b8491182913de27b87a3260a0b4caa1457b982a36f4694856b1ae22e74b2f88c3109215ec2f1849107be32922f1c3bd010e1b722bdcb9d0b9e35c41de902089ef36ecb1884f70e4e318c31f88bd094344b45a98d28892336f42b58d5912462e72235cc15019e36aa05bc0352852008430e803522ee11142f184910f764924349846b0f5a22041f683190c3a07843d1828929c21c4405b86e9274511ae01080350c3a12443dd86f122ee03042358b270626318c694845f094112462f1802110be00d459387bf0bca15ec5cc8ca119e60f4409d93af092235522bdcb270af600d40108b2710be18748bb85e50bc64a749d7865d16f62d6c5b286ad878e124611384908cbb030432e8ca48bcb00d4189803500421efc30e9177018211ac5938dbb18c634a46de856b13ad178e010936f0bc6008401a861d22ee11ac59387bf09ee0c442f28dba8bc70c5401a44a198c634a46de8dab01e2158c25085d50bc5179606085e5194919762e782c28bcb58c42f28c631186275c3fe870116d9179639c863e89ef1bd42bd8db688d7008430e80350f460aae232821da5c6517c0bec63126d2087205fc7b30b1d00d66de8dab164e00840be8d8f017e0aac60a94b7230a00d2155c2ab22362e72155c1a9022218546d58563079e11e4439887710ea226c3fe88970fc21f7c1148d9f0ae20aac23584f719ee034437f852f022e1cd424d807d0d8e145227bc46706d2367c22881e105d21e8c15a80fd194e109c1968025061e12fc12f8ca507e2426c83f870d0d5a099a235cc63035235c40d083eb12d10aae1e7847910e6213c2b18451022207843d1846b08ce453c1938cf7084e10b415582b688d7318c0d48d710342059c7f242298ac61b3c2e894470112197429484f6822311ac49b40bf9b7a36ac5938d8f0bca05f46c780211a52446c5938021017e318c0788b9d079e03be23c88770ffa08a205fca770ac624dc23491711ae21ddc06083b7003e11e43b5876710e621dc42787fd0fc239cc05f80f901d203bc35e92c9112612e40888cf70dfe507a088c85f023a24dc234848d173a5004088857120751c761708f7c8e1f184442146f9a4be14ba339c42f0ce51b262168fbe8bcf158416b417d964e05f435742f981ba009213ec6c90e3e0be49c3417d84fa05f45938d8f0e1e36ac60a94b7006a54242f3427d9b7a2c9c0be871d0e5a09f467b87291b5509f6a2d8cdb04fa360a115c6f904560b2213ec56b0352034437f91d3117e230c427889b0ffa1f848c282c90a5e044c08b87351896460427580ed04fa4e72396cdbd0e5a1ce63038daa8e5b00840be871d1b1e1f24a05872d02960b844fb472d964e014401a96310b2210ac6ac471d86362c9c2bd817d0e3a36ac6c7860718c656bc0788d288e3b0084246c85f029212348b8470d8da24f9c3a7879482fb1c340be871d164e36f4396857b05ad1cb65b28b910e5310b42b5860701a21bfc39691d30bbe14c4450887b10aa1ca2396c42d117e2324427887b0e530adc1ff94f48e3b2e243e485cf20b50ade06886ff059505f659386af0e520adc38e8b2702fa2c9c16b8b3d093e2d2238ec7291896188c15b8bf70c162c9c6c6856b17121c7401087a30c7e22f445f912d103a4234a308d651a7e453c2e78e3a8e53461438e47278c16181c603471d9b1e0adc593870f9b5617962f294b718291c363578b2686030f2404386d106020a0c19e879a8def1c2c3848132856f47a4010420b856e50820bec56b1826127c630413d8e2a3f3a07cc6cd0dee1cd205fc7190de61cc2028c46b056a11341c98051041603e411880bf226901460be813d00a11b76368953e8adb10d40f8421fa2f655120b8cb53225a22f43118dee804300846df404f80d2069a010c02103d22c9c02780e50e2605c46d48a6319e905c60f4821f0dba3dd2027c04f062205c2295c21f1ef905c66de8b2702e234a46d5943319ed05c6593804f00420c5421e8dab19f23292010cc15004250a4027c04f00422c9c6c781710a5600d42b6452ba7aa179c2b641719b1e00840278171164e46142958c131766301c22c834e8a5750ec3868c611b52355c22c852a8e1b10c438683ff08b2316489888f90da230c41878c208e1b0d3c6a590bf231a1b722b6d4b71b5505c60b8856c8e0f0edc8d8417182e20c6a299c60d0df6128e2b185e2809f36ec0278431164e18242519631006a14ca2f8c3c308f1128e8c2804f00422c9c25185f110e620748c68c152a8a36aa1c9c44d072512de90088ee893b59041f2831882e34634010404f809e363c593817106221272247c5692b1105c65938311096e15ec01081a9164e46140b8862318c230c4a1f8bb282e31824247863f0e0e22fc21e944f103a242c3d788b513d656ec3a38cc302523b04668845d0d3a05b40b886cb2cdd1c1e609801d179d1c16304863f22f2502236ac567289d1a1e80593bf20451a16a8e924728a5164e13f95ac896f50a4010421f843e03440678bce843f33ac0668c06809f013c6de40918c461f945a9404f80422c9c36a804f28521a146d38fa71821013e59386f5004206a423287c120a218c4a91821f0ae644d43bb80270996027c2a1853f003e3c5c83690450d4e12dc02c888d112a45fc3f6809104d60c64a12891905b6013c834859320711a1638286871046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5400147ad8aea51ec3b580a68f4b36d41cc8d628f1749d42c387bc8ed701a403693e08eab12ec2dd8a91244e53c22a6c62d0a9e1534483851d282109b63168535032207d211cc23904da09d4ace426da00a09b4809459384ea4062150c2a10b263ca413b90848e8b412480f8275201d1d068a087ab181e1bec60e41a5834a3bec78381bb1e1d1c7652b80028907196c24146e5a03e3c34139900e8d53309c0488c7a8bf7396c5c54499969e02445b9439b8c12181c5ca43818c46209c5a9434796a202445a143058ae655f214ec5fb0e8a109a146d23d24164d5c12482cf008e16fa117d23d2c8e482a116ca91068e589a0cec56b0ac2348a09cc24908820b3c9cc41358326262402340738ad6158464d403789e6139c796402b97fa3664b018e7e80074c4c01580e7000601cc01b8b1116262ae458686fb2c06378a01bd3130056039c2ba800300e657e405d8135006e12841cd8a9102be0a7209ac003262615d425084bb1d9e416c2e78b8c82331864590407b8e2e1d0201bcbad18a2313c7d38c488007165400193130942132c01580371caa394c8a784bb208a017c44788e5111a466415a82e9088e0ccc160830f00f64d0452a811920da1aa409a906905c20b6c38e9487201200cc24c8099045a3ee417f8918826b1b9438f411991da0c14a6c40e18b962c7203dc3ef20562b4403d8a9c806f15d4001802b0b2a18cc3e484a1099612ec90a839b1522411402f8269111a225480c91990fda0c7419982c104d608dc80489b7045e222c81c867f1e2e487c832401b87ae28c2001c02b0c6655343198073006e46143bd802b0f96394c8a786330f96128426585750666165425d8a91208a017c4468805003606a40a98fdb0006127c62f874f296d006e1469219033a463c00d81191fb603847be80310272127c0678c5e806f00ac319954d0c6601cc09a857500560ccc16085950f96128426584bb15220e6c822828d00be22348cc831d04d608dc3219009231e08b401b8fda826b01cc01586330f92039ca2e963d070204d482d94b70b9e2e5a1c0c63300e600aca2e87c906660b042ca87490942414426584bb063a4114135823700be40244469175233240e41168507005a3c5a09ac575030e2a4409a85cb07011d3e22a8c448e9315ac2b08c0a8e7f172c60144a58c12182c5fd429d8d3a359a14ac561053907fe6c48d4307322ff2015c62d0b2a15d498981ff0942132c25d9215152206040c68e551ca6416c822805f111a45fc252802b20e21cf48fc86b50c32180c28f80990836129c288402b83521e3c3c5902b20ca07340e583e9052a3c5c7ed826b203200ac9d044a5899619e425290392482454c78b81c91fb512c6021927483ff15d431981ff09420e6e25d904509960da490a8a9107364064358826724620ba4135831c85eb186428e851f02ee05442c6405f89664744258805f20321aa47dc82f520d9128631984a087030e0458e473988ae593a260c431085e2b02250d53722390e2e021804d03a50e066c08d1f1b3a0c0c602428d9cb601bc034808a83ff0fac082956283db1164b274149889a009417c814903fd04d631987cb0ae654dc87d411f8c4639aa082c105051a0f3c1e18b74820b0a345c183c91a6902ee2b585611b0901ce05d8b1500e6329c592844d0c66128408285cf03f62ab2082c11f16060f0c2158607020a58bc56784590bb1041608f8b0307861d1c2ba861d0f46078431786030a3a147c0bb8197098604142df8af90ec6115c3cb89032c9d036e2e78a9a80f70ecc550407380e6329c1c08749224101ce039844d0c36329c1c09121029a483c34c81ff01b6106c03d84110e7e04d4a1882f880f7329c226861b029a07fc06d841b241e4d040f687570132130409a807b0716075a1c0c61b0c661f1405d95f7089a416c94e847b0252173c54f8aa3206a2aaa0f6c44d02964d041c040738e7201cc22681ec8e934fbc9074739889a1cb403781ec8e5b15d4b134727a806321c28845938b260a8237acdd70c81037606d80dc8dbb42bc7fc81b31e511a1e3209449022d037606e81968cbb159c6bf4657807e27da2f3d4f12c4d179621595488923232443d964e8837062c24843f78ad6353a1c0c1ff05f3036c17c40bb883617948c6929d0c4602ec3038b971aa60f3c21585cf204238dc1f8830f1a4902ee22c86330ef6188c22681e101760fdc31e82cd01e223240af887b0aea186c8ee8ca708f60574b278b811a0a0f3cb2e82b50c5a13148108d3b070216fa05dc4590c46172c2e78b8f170212ec21583c30c5a02ec9f045e58c661dec20d862303c236242b086070c7e22f48968b531a3246345c6908d0b9e359c8a78d430792408418783f08bc70cb432445a18c12181c6da457b80da54b220dd18d0836314c5a785e718bd13de1ad901089431f2492444918302009220dc41b089a04040f6441b994e106a0a1c1430b41088ea2a8415030e5484111446b806a2c9c13d8021016e11ac38e8b6e84f700d401087bf1b7609ec01a80b7164e30542488dbd230a58c42b5944f19ed12463058cf7288a206c2508c6308ca36f42b589050cae513a13dc035062200d401087bf164e02dc6dd849109ee0f6c18a8dbd194a15ac36895511ab20f1c80f90230706076c0ec827b031251cc73c44f79b7a34a42438d71062a32941dd824d0da2) (ReplayFast.packedGroup 6 0x1b62025cb310abe2c92000c00306220002019c7a32816187407f4015978a32bc0858e7e8003000c18a804b00021104316801500e21f3403384bb0066486c8df810723fe079c285805f274e509403990650b2640aa019c003062a005403887cd0976019c02580010882029471595f5007e1194a2e848907da00cc1c18c4d120e1ad40494033800600540388067062a0294afa846500021104715848928ba0fb419992f5006504d680882712005024e3ba873d29ad00ce83290090cfe00ca038c093000601c400a925d243657d4000816080e3000c049921b002a000418a844100e601c41ed942520ca3c5c13b901880e357d41508a13284a01c40bd93571dce04d42dd4093802a000c000809324ba050cafa8161862a394c78b901900e609cc48c902b059e500c23e89548287000c18a80930dc212ec265801524ba000422082c108ca5174136848907da009c199823d2032411448c93372011024e00a800300020c54220809302c2389c7298f171bca050a0b0c0150006000418a844105821194a2e826d0912509401383ed047a37cc2509065084a402426584bb01064cd4822410b993e033c5e24093802a000c000831508820784049810b0aae050e72a8f1720ca13dc13b827f203240aca12830906f9042e000947d0941024eb20945d02860fb200ac003009618b418a863308b617e42f580150dc212ec2a785050b6a49b42c44015809618cc22d851f0bf2024c00a81610ae6027c20d8a90802b024c001804b0c66116c2fc80010c5a0c5422080ad002a12ecb1385b514ae3244230838d0911024e001804b0c66116c2ff86010bf2000418a84410e3a042c2ab84f701160b64168862d012655ec1be839705190586025810b8002153c25d84a081ff03fc37b40598d6212e2025c04b0a92000c18a816100b21f3431692250aea1e8470485b480bf0f6c1f0847d039a017a02cc003062a012c2a1854900b2042a0b0c003062a47b40258003062a15242a18161015a019c95380a482c3012c2a485430a26042e00084a08097000c025921b062a47bc8da816102160b6472d91c70459058600193db0095017e14e8a908097000c18a91ef236a012c08582d91cb6471c02f410b80060c548f791b502c21194230847d2af6000c18a800120563ee483290191efa09d408584f682c3000c8f78315000211040b084891ca63ee47be8971048e04240208f1682c3000c18a91ef236a48940b0844105ce2684001805f94ae08b2025c003062a47bc8da862d02c20004ac7805f08c24dbcabd82c700960b64116404b80060c54316958f088207dc173804b0336091a02fc0030c5a563c0f0831523de46d491281610002110402f82d905c2502c116957b18860df41cb82ed0ec21dfa116c003062a000480480ab00e701cc27b405f862a47bc8da844100be0b9c11a822c84cb55ec9ab8391071e153211ace192cf508b60f08249084e48948f7822d064e0d24476877e845b329c123405fa6de0b1a019c2c10b2a3df480484a10066132c25d8235208a20c48d5805e8337000c18a800122ee3e947be8fb90bd2042478b95b10459058615c872509861aec091c62d2571000600183110006066c09180010a7218cc243816129160992091c7910336048c0c0c18d0f41048e3d780010aae000c0cd921b0f2213dc31987c1090e55ec3aa84b3030215d459092150246489c22d86010a3e04e404c8e78868f05440ed42658f82095e3d18346833718cc0008afd000611fc24387910f5e095c0cd87c10b6e5094b24807102f6517413295f5233e196c05282ed048e482a2dbc4bb090e11042db806f00ce122c2dd8e79247a17a493682db0f7916de24385390a86522c2db8e79247a0b6c167869102721bbc3a18a548b6f142c71582388337095c3c884bb000611fc3d78441033655ec134850e8a9b55ec94f936d238e47bc9c7450f8c5a16ec2db85e707221b0c2fe93fe84d312ec316826900ea471c934419b8c661f0400184870f42000c52b84bb0c5a11042ba86190b6a143c0cd876f0ee21bdc3de926d047238ac91e450fab62486473c872705b6550a12bc0010aae1ebc12b84f78fc61aa212bc00100061ebc3c88557090e095c29c863315fa078c3e083478c32479a12bc4bb0c5a132c2ca8a570fc6095c1a385750f4216d4810903d04d20ef427b44b3897617a477b922724290d6e2ba8ec484af173c1a340598a26143c34791b48003153400080670f5e01643c884bb0c5a000c24382570966486c8ff835b0dcb15842b58db286b71d149cd835a8967019c02c80a51c5657d4a2e835b0ac215ac5c9819d2a2e35b21add00f1b8a407a12bc003090e1534000806700fa1ebc02c80e90f2212ec31684cb0b2a095c90d91ff00e640ec80786f5203e0d6c9318369244e007a12bc067099602947158043007e01cc99c40018f5e153402c87910006121c12b80010dca15ac2b08fa11725095e25d862d2436144caac81610d1e46d48ff40598c5a5094a2e87d28003000c23f84870a9a1e443d78073097618b4265859520763c3480f80590966225442287ed1c3a3f4400085351fca1f4c463900e8003132c12b8f6f000206f4823454d8a9a1e423e9d35722de01c48ff47d18cbe45aa3e6d5b3243602b23c8c6330ae61ebc00186e1090e54dc824901f0f22411a3dcd1dd05f1153625d854c8f5f)) (q (ReplayFast.packedGroup 6 0x1f840008b3115da1bfc9f3831315b1126623391c8858f188c58a8aed08b20b1a24acd7d0e0a335222dcaaf01ae2b12213c4891ef9070e0e1855f18d5070e0e1864085bb0b7453c43318662358a1cbc42f084e0e5ca38881b036a2982213d119085e0e5c0dd9470878b188c303910c847f08fc5fe438187e240ac1bdc495078a48121a5c55f0dfe4f9a198d409116a332a177c8bd117e44b440e908d0331064e4bd92e680730f4c19385cf08c631dc1e886d129721e6c3b187471f92249ca7b95c904be064c01c42bfa6b64b9c66542558abe0954429940c851b145c00142558c0e227c4379412846b4a745c0412b8e06371a085c5cd123a04aa06dc5590ac22b8a049c0931a4a024c5cb80db0126042c6d98b25046a0dec2b585d518be4324a8e42358c16303a06dc093172e024c08580db0b9e2c940009581046a317c1fc8db4846b56043168001046a09542b591d50f61095612a8c5a846b18b412a8c2e81b7173c0498001164a33c46d9856b0c8222fc40e9445181d024e06d856115f208d416080db0ac2155c049810b0c5a2ccc114953714c62424561912d051a0954567428d8c46117c104820701d2057cacd423581b6158414640db812608d415f80db01a209945b88d2f0dfe34bc30386330b9e597ca2588bf234a03a444d87170a62145c22d42658c0e099206dc2bf046a024c08580db15ed0afe11a800101262b6c5b08cb919763e9c37d8bc72cbe22fc4859435235a32c43a381590cc508d6303810b01260afc048823528660bbc198837b0b9e2d32198c0d10c0e0244a2580e914ae50cc63642ef8216024c15f823528660bbc2e78ba314d62cfa177d4330c0e190445f881d288a307a11ac2bf00021c4c681823506f6181c0488c34846b08d41778fa70b9e2da2177c5cf166d08d632088bf1186207448582350fc2561c5e986fb0e6a46b49f3878d17760f7c85442bf851a2ccc06dca6328121c14489861f0c46227c32080db04aa597c54c428d80022bb211ac90b103a561ca1a8bc884532ccca048aec83ef0344aff41c38b9e2d3a0cdcc6d116a3102083d2e71246332a049c09315a6024ca9b864111861ff400081071b462cc45d28d01011256a2083c0932a6e190446187e1112e1ff431985730002042c0cd8107091203947b741078c5a230c3f0800105de01cc0838b1d046a2bb20cdcd1f15f208a45b940738f46000c28f861903c201cc26184c502ee0a320cccbf125ce33520c8c3c90385041e303809109ed024e18480010c0e042c04981070322173c24c41918aea48543d08619088a1e8c0f184650322066412b80730a3e0afc0cb8427094e11f4198834b0b11024e00084bb0c5a181c320809315f234c465e86ff01a2066c8d240938972190446187e1000212ec316810b088a181c31984f7070212845988aed012618740fb80e90e2e566422d44f791861f845678c6b09ee30d2282c6ff01a2455227bc1f70dfe03440cdc717033512e6000810b05de1224250864111861ff43168113096703a4ac744a9977230d45358c6a89432b0c57681071d6512265748ac301ae2bb223ec619095111ae6da8c5f0c460b420d6c1ad0cd11096026878a860f117418343ed8c1a1a22151c44b05450e5e3058a22872311343dc42678d62099a176c46105d90e3e22c874e8713000423543878c5a575a175c3ab05d50df62168e7086e3116472c435b877a3a1a1a8c63d069351b4464434588ae116461d43098ac2012a172c55f17490b4630482d0858f10b416342d9886210bc60642d188620b1e2e783868573182c21785d885432d049738b6a853b182c3038bda851b068c1b842718c3a11448b894e10172095a136c63f119209a643d8738845f115c1174007900e001a132c70528121c0c2ef93b4848f035c570423fa5ce338a11ac6ff288d08be381808e845b115ca7a41f78dfe1cc20cdc8bf2306230a0bdcd010df6340a0b0cdb30f6236d208fc03d0cad042e000831a800707841a2400180060c4400041078b9e2ab2055c6b70b69017e85590fe80030004001810728522404220811f274e1ebcabd81611ca6128480c810b20ca02ac13a8277201240ac78b82cf00bd05863d7800115b1047e08387af0002000c3199429023e24043e0861916422b640b087a102160634243822f04720724643835a82c3121c0b0411f888255ec230811e82c31b8431995370ae61d1208fc18d2af64d5c2878ef50b75042e08384bb0c5a1ebc8f6810b152216d40c695a6821712ec0018107243600042fc94f1189a03a42ab8093959e024c22f8af8820f1ebc0018441020e15d4085957b023e564a085c575020e1ebc00080030882165456c90190942132c25d87a1242a411482d82e5111a22548bf87ed02c205ec244810b08ca1184ad8417b871a0fb411e823f06a24ca49278fdb1e2e464c83241618996402448c80ab2726142481c414388c2455a08fd57b0c5a4d5c94d83890b7d041e00087af020e2b6431987c10aea186408f947b2645047e31980030f5e1f0408f925d0dc209a43d0411faaf65174316847f090e1e8c220920b05b60b3c73b8139072e0bb4132828d2bea17a49a487bc820f1ebc00080030c661f0430c8ad9090e15d43168107242a042c07fc76b01fd042e91e8e790d6a4e7a083c6e1015a48f207fd47b0149024e08f8ace80e71e9c92240718cee) (ReplayFast.packedGroup 6 0x42e15d8498802b0054085809308de00d42b083491d15064e216842b1995042e04980150c0e2c9c03fc6210b860d42015c41d081e0d8200ac015012600d4a2d802b053e00546a18b150c0e024c01a85c328b6158431d88bf103a07fc0158d9711821f7c40a86330f920b741e492492816324c0cd87470d260d6c6b3846900fe338c38880d108661bb4374944b021603a40c9402b9b2e181c2e18b150ac218ec45f890b103a366401594ad253a350a0cdc23318a5042e2b086070b8618ec46187fd19c64d7406888bf103a08fc46087df109e293c68c82ad02160b2c3788a790e8e1e5c3cd87690eca1b120c9c25d0619041e1328cb4810b2b849738ab880ff11341d3401580fe4a7400a407f8126005405b819300fe02141fc81070c0e170c31085610c7622fc4278ccb1ac231042828e04820f181c2e185610c4218ec0e28107117e213c0cd821d186a034421986ff281a0c4c61d421d8c0e170c31085610c7622fc42788bd225a52fc70283ff07e60adc1898cbc83370c4c1e241078c0e170c31085610c7622fc4278cad18ee320c61386ff01a210cc8948e04810b181c2e186210ac218ec4608815117e242c0498633010a0cc40cd83c9043a0f643e08713020e42f210ec6210eee037c24a419380fe2bb40498015016e170c310860700962cc431c88bb0dfe230c59987e127ce2b6410e8b0307be024c2008192843b2cc403f8aed0dfe012c0498015016e18842e186070c72230c3f093e715b222fc42788bb166610cc8b880c1281a0c4c57c41c78f461874a2f817d10bd01fe00a860700fe071c04980b70b86110c18a834304a9071e04980b708c20c4418a8545049d01fe0e3801500fe15843038093016e18842e1863d11861ff4aa58700838f024c00a80b700fe181c0e387a30c3a08743bb82ab051618842e1863d11822054b2e8d3b079208ce6c8846a843b18743d18461043a02dc30385c30c4218f42b081c5062a0c4412741c78c0e170c310863d0ac208cc0e2c8c1102a22fc4858087010a0b741e881c5038e05a46354255984e5974645424f98f609c46134233862a066e641866b195d021604383d1038e07140b4819a80ff181c0498015016e18842e1863d00962cc403f8b33062a2b641e88084832702dc0b1c4811615021646087df11861f842e186d10f361d1c8c88a7880ff19ac94e8b02802b024c190801509121584303824f0666064c60e8c1513522f5c31085c32c961bfc1618687234a22f445f88c3010a01fc452884f11361f8416485310a5e03e439a82330a32146c350883123561a6c35f84b50eca058c2d441938ac2064c67b8d0119923e9c45e88bf1a06218440e875d042617cc1f983f5025226147608198849f1584319824f183a30545f68bd70b8610cc37f82c304aa297415fc31317c1093e303897b057d005630383210712170c2b086210c76230440a88c30ffa22fc40e88bd10c200541278301062a2f12180c21307e60fd44c283151915093e04383d1038a05ac1de8bf0802b005430383210712170c2b086210c7623043ef8815117e20740498301049e0c545e282ef0be5093e043953d07a204a40e28ec102be1d1c12789268603181c1c485c30ac2188431d88c10fbe205446188490ffa18cc180831514b90c0604383bd183a0c045f643bd819e045a00ac60706420e242e185610c4218ec46087df102a230c42488bf103a22f443084410c661f042508315028612e400a8c1d077a2fc225cc2132b0e0fcc1fa89851af912862508c1f0cd62fb2250d5870f490c86303809315862c9c66488bf103a242c9738aed16620cdc5998093164e2b0c66488bf103a4d6c5818b310096230c3f0831515b22a2c9f341c7838e0714094815f064111ae2e18cb6878b31ac1388d30872f120462242ed8eee037c6b342d78eda3112145c0df188909c622f8e04812700e40498b96835b11546b7409385da0a2c000809303c200e413883c481270e5c01c8093157a1d2416b409380720e5c04981ad230a317a1cbc28b000200e40498b0d19b22fd43059445103a22fc8c2846b189106b6217860b0c4611641cb863d0bb206b4166446b8c4644321e2cd8918be1164235428b80720a2c5cb43bd877a173c368808729720a041b981c4851700e46d983c50ad6597c46180010072024c678828b0626327a1e2c03916490bbe094875d1d810bb68c280928073024c8c2803880f710c42f7403980f600e45a742e58a6e095a03dc6230072181c319800105ca18fc45f88c3174a2ab45b5889b0ffa1f8403d42c7885a379a0e1c5610e0900e601c83c5038500e600086070c6622fc461889b0ffa1f8401c82c70ac230d403d8c6a858f2b3c01cc0010c66188c16380390f92394c250827105d900e616380390126000445f862305da158446187e10ffa226c303863305de0c4c25c807b81a21bfc29881130e62145c03d44b998ee173c16ec8c10fbe230c3f093e70da20f4437882dc85df158446187fd1a024d741898cac85db158400086330f821c4c2e79107020f05ec38286ff1b8d00e61638561117a44b4311908d11861ff445f881d0002024c174863301ca12843e087a3088a12241778df11ede15cc26584bb1eda099c7b3825d00724b9c9ae8bc4807323043ef88bf103a2f5c680810700720bb2250c00101ca109a163c0010c0e0b1c02580931186))) (q (q (ReplayFast.packedGroup 6 0x23e3058055197a34cc8918a172a2a114cb1e83cd0e8e061463d8d17044101563058cbd142e0f3c5b9402380460154581402380aa008c237808f02b60e24246800f16f21584b2885f70209056e0118055011e11440fd805508ae11bc04980350c42003c5b183bf16f1023e22b815b071218842e083a717d9008e02a808f0712008c22681fb07de232443d8fc508f20f3c5bf40238c42115c2e083a700462faa047c05508ae358c211808e87df18842e0964b1cc2181c6a84229801e2e020adc3ef17d901560ad8055045210cc000890f08ae10042378001006a18841d38ac2880311bc2004441823200d2219c457121e2bb45929159158510062e0803484534a740ad845708de024c01a92ef0c420e9c0078a9882b708a402a815b121e115c1c486212aa21d742e083a70e9259441d483cd076e53fc11b8bbc82b708a402a80010c6618c422587a303c618643ae80e72a86510429a91352a5227a44be92f706ca056c0be422980aa08a4487845708de554408c80350c4217041d387490c82594446483b710f608b45e54229a53a08a21dfc42d0c0e387a114c45708de024c00780350c4217041d38b3b166e181c3644055a53a0154599845704520e243108431120210ca114cb330862115c23b8873121608a45924261801e2ab202ac2611d3201541c483bf08ae1824310843108650efe31084570b820e9c60f42d1903a0efa130d29d08ae1004319809304c2188460f82d11681100620083890c4210bc3058457086717047df4401885e182c319845708ee449443c889f01260984a938eb487ff182c65e912322d22134b1e43ef8c160c0c8928cc0878b182c2178590877f307c68194531665015622b95eb254a21cc40e884f00aa0efc5eb94b719e10efea298675181d0e9e3058a46874305fc1d04277806e0e9a13ac00d0012069a139c27704e609d413f8f1a84e7423c1398f54806f0efc01b82ce877f138427684ef1e6109de8588f2704ee42021decfd31f9a06cc77d43b39e8e57bc26d8f38874f58ec7a24379809a12aa1b0c70b0eb229e21afc69b11ea1d420a0c32d02824cca1a8c8410ea10d261e983272c0a1b6ca4786b50b610b0e19382c2868719dc8da43318872508a190c7770b7a35da180c3cf10550be6156822d293a57320b0c1610e610bbe43885e12b9d0b563078946859705440e9414f8c1e19ca09fc13f029e0092159c15f2b3d0ac626192b881bb1b4406e42af8a321c6437982b10dcd09f61db8306848b1e6c2cd8794800f001c09b42198432086c434423d8f7e17d20d6c23d0049044608883b3107504465aa83bf16e903be94e8b40818b2e840d685b9035a03145d28b8d172e2dac07781110dfe45c4060899316e504465c68245172e04441748b6b169e2ab437f842d0f0e158c068887310ee213c44d87fd0fc20adc2978113022e1cd49f38731055e03b413e4245972e03be5b5840316810376397852722c103165d28b97018a06b45c682d5089e2dcc556856301de2d3c0c18b87224e0edc06087ff01d24b2406e8481016d03be55680f101dd08d62b8955881df2ab407783c3046903ae3a587fe818b2e945cb81ad061e0b2c5c681e100221854174844f05821e8c4b78b4f155a2d7c12295390da2077c22c856310e621dc43a87e10fbe4f9c39980f90e1a1bcc353871f11c623a4351879f0ece1cec5c3914f170210ac3eb82b301d603143ff42cb835a194c2b882ca85bb113c385868d0f790b2e16582d596e62e345a0830315590b2e22787a3056a0c3c37080ad171e1b3c7888e410596414c27490332336482c5af42cfa1a643dc2748f4685970fc424c83ee85930ad423385e28573583c4cd8e5c848b0f345af41ad97422e5c0d68ba5174e091438986fb16d62ab421d8563209644c42b882b8848b2e5c5d282cb059209145a742c985922e9a165c311174e1bec30682c9275603045b984a315590b265568fa716810ae63678b8e84e3046c36541ad835a2e845c68b97174a2e9c2189419122a21ec7e28b73069e11645a78011155a525c5b5424f85f2449a0d6cb9716822e945d38fa71559058638b914a801f00540498dab0c42170c0078d8902c2093c6b781ad02d60ed415c8c0f08a2187423d847902522062127c015012636ac0078161049e303c0ac8015012636ac0078d891b66170c6a983c10a962c92127c015012636ac00781611b12182c664842f117e232440e887b03de4d6ca0d81291aa6327c225875d0d4905866c485c30c4236d473088bf1192242c43d81611f8a506c6788d25061e327a007c093002a003c6b784811b55003e2308093002a003c1278c5f04e2071c6074271802a024c007824f18be078c22287a308c236ac3058cc9117e20749ad82c91aa5093e6d5824f181e170c6d98b250ad6190445e82dd225a327ca5f83131a49093e3058cc91c0a22fc1f9881d26b607bc1778d52801f118404980151b5636d4304824f117e2074485816119e211041388c5f001e303c3a095bb26b61d1c0948ec11aa509c6304827106223492164c3d3064e4c14aa1875d0dda0d7c16a91968587186439042bb8ad62b22155c45d0eda1692151cb05019a333a145c2271ec909561da8378849f18846e8423387aa56e20cdc327033508761e9930c83ff021cabb4159864e0564a6394cb07aa0a8a0e2c2cf0a81066e485881d29d1) (ReplayFast.packedGroup 6 0x18cc3e280e51e2e022c7be80e9021e57f2211d5eb06e10e6e007819907c246141cd8c5118562eb41d3ca6318910e6e8c2819907520aec23c82ed10e50d662b0826485db207416c42a383320a8c97e80e68547003c0cc83e1006a18cc3e285c120b50a860ba8370847f01249f7413f864e3434085813e833344fc007410b83ce042a0acc23f1b1102160428b0c811f033c151400f86660bb40478633001e0c443bd914f0f92394a007c08f0712003c211408f811e003c2e080931739023e04983592c62003c199808f02b20e6c31e88bf12160664235929d001e0e9a0acc08f02b20a82047c359253a023a150c09306b258c400784530c7a22fc40e82a1172d0e9e1d38ba7171a25bc5a08459062d11ae1cd83d3064e10fc311863d117e242c5d38b6b2c723b743a391eb16810b665dc8acf288a30d2137c4310b21094e5f783f9199906665a38b4d28122d12047c00f08a6024cb18863d001e22f445f912d103a094c0478b971eee0662047c09305b2023c59e4253968e2cd49738b4480af015c13794d104a5114e3058607167510ce69588be8573583c15c899b132223ca213c4d921d5108e2ca877723be007a1ffc06b01490fe621c860b03dd0fde3af875703290fbe73f963715d50d66199918505db003c00a815b00460fbc5a783f7117a0d645a0815905d90fde89694bf15590e9e304860b167d0bb63108595074e0bb49e943a78c7a190430483a687df003c00a815b00464a745a78b410c16170422f82cd02ea2e1a1d3cba30ad62aaa1acc6210b2a182c75a863f05db2e6c2b592ee85573ddc0ba912d117a4f4cb2585d70c6e0aaa0a1c43f02850b6e6bc856b1611038e7f684871fbd00e614d930c802b0e24011803918c6038c00a80211b7a243c3118c15052633da071c0391b55024642883308073056c16d80e3000200e43898607012218cc572901485b7038c0ad802305b60bb201cc11900710bb600084a885b7038c01c815b0046243c1c493d7018231b41768ac505b62b2a176d4331869038e049815b074e038c0009429181e2c94311951d10522074a298cf0833731a45668c3303362eda16dc2ad096e1ec2071c0e30069005600a8b9c85b3003c5c8422f98da30d45318bb881c7024c07182ed02320e2431980e50f8a109a071c22f05b60bb407183892bf20b640ad845f0c460d64896911702be1e846ce85cb240d0d66438822d06b233ba16dc0930232574c117815b05da0b6c04883be879b172c5f943bf80022ae45898a6315c10b6e16d8bf4862f10f43119475059a18f48bd80de85b7188c0008b0d0d0a3362048c561012108be011815b05b60c5c1d38389045e30d21d3c02318bd0c5e0718c6c85db3a6404942db804631240ad80e318a20004ab48ac6857718243058bb684e318fc8e982ba833b06a400740e38232024a05cc0e30172000a0adc0311a09041e2b5807e8063008c0ad8031020e30ec0ce942907121824b2588bd225a3ddc45f83e1087e2f8476e83271a1e2bbc7d38d08833b008c0ad8031020e30ec31183e1087e18240d49429033a32e45e389d915b610f42b5863f117a22fc896881d1dba0c9c659845d0d3a037c104419d833a298c138429d8b820082138cd23003a2bca0cecbdf003a2aca083c023006230ec083819d0b82056c311843108b20d64896911702a6057c1c4831703a9067601884310c4611641ac912d222e082430481df0f3a056c0d4863d117e207449780df1d322f82083c031033a1704689810717b2298c1c48cb4820f531c578838901821584083419d940a008c0ad80311876188c30481a90c7a22fc40e890b1d322f6421e91410e8e067422393dd1a0e117416680df28e9067665a8a631a25037e02d827103dd00c60ad8d330232554407b40078062001a03fc1750d39008e03f802301be346490d818faa4603da06fc15b00ff0674000818f00fe0e24a91877701be34ea0cec19d00fe2c0a0cec18f00fe067490d82db05da111418c83e50eb609ec31083a700fe0a721d3c56b198e24f45f4429d853a2fb2176c02117da08dc14e42db831e18cc24e83f90f810a76310944f199508de2b083f68443033c0668cc0833b01fc0118d42831f01fc114418587c608da077c3bb27e101fe07780230c6606740c28465284e01fc110818e83f71db4585418f88ca509c90d827b07c22b64ad0818f16161ddc14e407f88ca509c1f086330f8208dc2329427243609eca918777003e18842e0945100fd061618d8001088e0e241768469064e51641eb8185262256e412193fb232906760fd819c844308843e0429d877609347f141fb88ca509c1f0863303f61f0411bc75d2a860b6ca7f41fb83f60c64110c5a30eba345a0fdc465284e18cc3e0419d9d322ff2077c19d001e03ba0cec023001e2e340078aad172e024c5ce86210c16158431f88c30ffa033c3188ba5096639ca0cdc56b1d5a514a07bc777003e34443b68d28811f4b9c5b2407f99ee1db466a40559b561db46b740238046341402a802315f10156011807f00aa0e240ad890f053a592c45f881d17c25514692405580aa243c5b98055121e003a02ac05517c206741ff405580aa003c59c407f804601fc1c4808f17c203dc0adc00f16e5023e2e084471d6a22fc464887b2a7215546998c7b1a2208dc0cd407f811e2f8474c80931a662dcc010860900fd)) (q (ReplayFast.packedGroup 6 0x542e08333001e50a40158017002a00c40298609120252fc168882880a70ccc00b80150062117c166815f001e10fca14802b0b2a06a402993dd124e49ec75f405388be0b340ba95811612014c492831680570ccc00b8015011e1704015408f8666003c74c808f2a861bc4aa8875d0896005c018845f03be054c00a85950bb6182c0a380d3055a08b421682f910e221a4112958481a70aac5e5402b8666003c74c808f2aa2005c018845f002a18842ca81a928ea18f416680f3117a22fc4648175225a207443d802b045a2fbc129963701a604da015c00f1d3255440158bca811f0ccc00794292aa2005c01880150b82023c3058901297e44b445e87490c81023e22f8621059a05d4042c1c319a9014e22f82cd2b0205d455b402b8666005c00a803108be182c166817519a9005e00b800f02a64614029816d005605545dc402b83ae05ec2378085006a00ac00b918518ba1704310808f0c79075e0bd846f010a00d4310816d0056014c00b800f02a646146198ba90c1210c40aa85c12ab60ddc614408582f600ac0b6805308de18cc3e5800f010a15d41f1801702a6461442c81d70c36531c8909621094e02e20ebd4fd175505b60bd846f02da075c01a417b802e46140bd8215253a2eb210ac00f002e46140fbd429177105ee0bd802b0042075e30581e9002e46140cdc1f72c9505ee0b6800f230a005c0cd811903ae50a45638c51288605ea0ebcbb7155e2ec40cc835883372ea4a148c2a82db07a40078119002e46141178c5e828f2fbc1558bf6826f0824103805b023604dc40186bf144a05d452040dfa25a1e740ef82090432037a00bc0530056188c0078153002e05540a3816d033610b40eb80b72c96182410a8175076e0dc210ac2db27a5075e00781d702be445c89688710f0d066e0158053002e003c0a98155028e05b4311819b1212085405b964b0c120aac6694215801e483c3a3957119fe474c677416d801e50a4311816d19c22b8466f86091d21051e45e88c910f6066c3c388bd0336003c00b94290056051a0b6c00f2852574c0b6419ba25a003c0a98053002e055401586230336116488b815f03ae02dc7bb8d7b19a62b7c304826e83af531c30d83e302a615d40eb80a32c41055622483e302aa043e124930c802f003c029802b0c46005c32195f90d01005e01588c910f6005c22c95eb08ed005e45f890b0056066c00b810e833700ac00b8ce280571d74007815300a60f8c1b38ed729fe00ac20a832b065208ec0cd41c39af62c2c1318bf08337065410a956c811f232443d808e82f7070c624415587c611241938847021634340aa802482db188c0b68b0d162227c4589416d8c4602ec31f8147917e242c087411582f633c2087cd970f623662063c90f001d02162338084802f0c4c00b408f871e53d2045c38f08ed021612e8a1a80a7003c045801702a6039caa1875d2bf64bf41b14017a53a014c00b808b001e031c0109341011e172c0428b1a811f022c00781530546014c0638021021e0f84a818747230a023c08a862326822404b1c8913113e18fc0429536822b2b340cd8aae818f170400b408f801e014c00b82a301162b8421f83e10b96051c0428ae280a74a740078153002e0a8c0458633011e014c31180c7087e0f840a395030e8e0454042873f052a513a08ac00f0c12070cb1c95151226227c31f8567010a2ffa063c00f0c660a749a080850f8a039447b83cc80a7023c0078153002e0a8c0459185018e10fc1f081472a061d1c2e5808500a5031e5d683a718a1023e0078153002e0a8c045807d02da023c21f83e108c6031c0a395032b8610741fb85c1004215d4042862d01ca1daca43802528f617ac70780e90b960bb43118ce50ac20452176c6090c162f52047c00f0b82172c010808f19ad05b600b82a3011646140078c2b087e0f842e58147010a30b2063c00f011618cc1cd8afd1ca9023e9a0808581320394a434017a53a023c151808b230a0ccc00781a91202054c17686230c7a22fc40e8085087e0f84ae18327077e24e45758ac116120fbc1fc845d018e034c166947502da005ca8d43bf8666003c0a9843f07c2570c19389010c4618f445f890b03520efc4808ab115be248422e8316810b2404311863d117e207404242ed959a2abc562819b94c62b22047d29d0546022c8c282ed0336188c0478d0328a2307a047c623001e054c1f086090c7a22fc485808f077f58e43a39502811f188c304863d117e003c0a9843f07c2570c193808f08ba0b340af81d4811f20745e5808f1cfd066e8c2819b230a003c0a982a305da0f841df95030e8e54545dc43bfa30a30d2176c4a5077e188c1768401038651445fa44018c4618f445f881d179a561c66c43bf98562eb4a21945087370f8421f8327027e570a176cbfb28a23382151d29d05da0a8c1cd840108b257ac23b85cb10e221cc896890b222e057c1df8ac11562502455e43bf903a2404b0987a1162d0e6e1cd82a385da57ac151845908ee21c4896911702be170401095f92bd6379c24f96730ace1e845ff42edabd60bb448092070737461456742edabd60a8cafc9206854711bc8c2863301ca06643e28f7c83ef0bb445f419983ee5784617408b801e0a8c08c929d0546003c0cc83e107520e6c311815303a6057c211808b021f0efc586408b894a003c0a981d302be) (q (ReplayFast.packedGroup 6 0x50a468c40ed82e203b44118db281db2d4c41687fd01e205c40ce8db51b662e5c41c856b002e182c089844f02fe303a05ccaf904c2005c0d680b92852240205cc45f035a000459382ab0b82592ca3a82cd117a22fc46188c1164a2c0c49f804b16622c2c07480f501e60abc40e88970fc21f7c1ed9429158610d405c81f1026203041178141163a07dc07641ad962a2c943038af900022c9cb2588c904d22c0a085c44707ae042c0488327261a34340d6421996a615ac89688bd27a505fe060817e8127463400b40018126000400b420ba2be007a104c389002d07de105809883df576466c41ed8c422e720efc7a30c320e1a0cfc02b182905fe30d937e82ab01a40cf414d8eda359a09fc42b048103b630580b905660b3206fc6190b1a10942c440db868a593a069c43127ed02461eb813e80af00b402b4081887e0d2200ec44d0039014e317854680670794164401586660052018c333006100760f08032802f005c0298085285230d43118154802f005c00e862301be0a6200ec01d0996005c02994290352001c3118ac317da307460791d3117e230c42787fd0fc2036a00ec081003a005c3118b1d2a6e513a040c01d002e188c36a80d2803b014ca148c0500a6007400b9429183a50a42e585650c8222f48968ac316a60afa00ec0170c46014ca1480910102300400e8aba8123014ca148085000e02040768bbf1802300c22286190dc2503c0bf408180a650a40038081029a1b840488bc30d9e08ec802414d80a650a40f74091844e1b4c8024017810a31ac0f68053285202140a6801703be0c4c4108c5f012230ea0a6c08500a6001c04080172c6605346204017a852005a0f6c08503ee014a0efc5d505b10536113814c83871e04833417f8da2089c83b907c82db1584a26415597ae05b40aa414d8d5a4022076cbe31a8e2bec61e862304c5038635c867a8173188c219863c80a702e40298ce2817305fc003814d01c202e431181df0c0e070c06885610c7e22fc44d85c101da00d20efc0531b1102e6070817f029a014c0428c49158e03442b085c10b96099401a8c4718a211f43d180b913ed03b6907912111ae126c146852c81c306a407081c303be03b42b080d104ca05fc029911b1b2903b62b0864111861f8445f889b01a21bfc1a5852f28961a1c07c944701d9077e042805301c2070c0bf80d10ac2099488d8c508387014c58a40e182fe001c04280532236038206dc56101a21bfc1a580db022e044c11582fc81db03b49ce40e1aba6312469e8d870c460ec206dc55f0df2474a029c20901c2188c02986070432077c01a81ed038618fc2b080db03022b7a0f6c42b03d9077e215860703bd086602982528413014c67840738aea01ccb1341ed8c0e116431183ab0bca0dc4438887902be44b444f82090c7e03a42ab959b01b503861118053852a188c10c860700a60b1c003829d085a07b422c8871225a445c0af87a101c10a761638b02852b001c042817f00a608646208607052a03442b085f110e621e444d889f0c7e177c296849b22410866029817f010a001c10c8c5f0c46116490791210e8e1044513842d1aa20f0caa783708483188414e41df8b8211640ef4053810a58c41208035000e0214029878710f2227c2168de70b8219bc6d9405398be3104303856100a509060038035052a090459286072c950a762e08a3885171bf46da4241919221ec22c964f1605086688d817f82fe0a740428c530c160564311881d117e18fc05d8b1482ff05fc10c8623048203a4137c459041244b443894ba82ff021461a80850432001c1508ace828305fc0a04219848203a400382190c461164104912d10e21e1cb278bc884830214003826f053a182c1208c2b15c2336465f8623028f15840a34241810a09bc14e80e5000e314c3118b15019a513c7af865d0ac2579c69e80a3013e323c120828a853b2ff4137c26f053a127c0428007054230d2029c0530c7d0a8624f860b142e0f0c620429d95da0a54137845922b22c9214cc62301a50a560428ace84df0214561826f17ae10b4149cde7181d09be5d88ba90e522ed2070c0e1147108ee11d8bec84a7001c665423b844e2f12117d4470d9e14a427a859f095e19643c9422d8316122a111c085186908660428bb8842b182c3038c0e83df001c5f641df8c4628e20ebc3ab0541070e22c849083371864253858f0b1605dc25e94f0810b02140cd942924360394593827b0a55066e04280350aea061c245800728ae03ec0a8945d03a60754111809d07d105ee2ba82f504ad05b6576856119e10556305800715da33c46658147853218fa09bd5231615021604294291501037e00380df1aa635841498cca81bf037c6d98d010612513a06fc60b0ad6098c31f829919e1034e5928b3105262bb2047c4891649021604786212a460212047c3690b2a1202029c3c32c3500ae3b68bf0802f2b3c1318bb8800f00ac1998017002a008c02980070576066a029c333002e008c003800f2aa200542ca8396800f0ccc00b80150b82001a015ce99001d001e0078e99000e182c304802b183d001e0078e990666005c00a86210c7a232443d88bf103a00c422f82cd02de22f4a3a80f501e6014c015800f0352023c1168bfd0e46037cb0f96371492001a047c45f0666003c0d48bd70e46037c0f781f113ea001a029c333002e) (ReplayFast.packedGroup 6 0xc4c18a80cb197906ee7b18f8703763e62065c2690dfa0c4c3098af9019624443f0848f2cb2347a065c8b701962f8494e8d0484db3c4c7ba81091f6903de22287bf1b824f0c07b4269862634c2095c489019a303a08ac11502561bfc145412b825636ca132cae524a208240bf86ff0429098e210824906b9098608f83fe84a74edc3d541b7890e409478981b71fad090601181f7078601ea0fbc05100550316273887d115e07da000c001018908ee000896283fb00040fe42378002397a118c00110b5030e00080c2845f0004a17422b800233ea114c0011871088e0008b66843f0004583421980022bd210ac0011651082e0008b0e8413000458f41f78002174a0f8c0011a7107b60008c3e83d7000466241d7800235320d6c00115fd06760008b7c832b00046a0418f80022e820bfc00115cd05d60008cec82e300045ae416d800232020b1c00118e1056e0008bd0829700045fc4149800230220a3c00117cd04fe0008abe82770004654413180022f02089c00115ad043e0008aa88217000459541078002370a081c0011b6103f621c81ea8127082c04940f5962a2c0c3308ace816b02d466e40639cb652aa009c0130a3e018a079c06d099103b6000832081b7000463340d9800240847838fdf03b206cc06240c7970a0a5c00f40bb8002306a02fc0bb00be42ac8598789221502ee3a388c5215644043c790b48173505c6744093a0ae41843c2801e811700046d0403784ee00dc04582cf09ca435a045c4f12c2d007694e801c80630004302401da85200c430b911b003900c60008d5d2852000401580230062463403f83c31b62021638180d106fa502203fc00119f900c600086af006101ee0008d5c80a3000409d404b80021aba018c00122362caa015c0011659008e0008d92803b1f0c9ec4015800234b2007c457293e52fa003c30b2c51000600a9185003a008c3d48001000e003c00a83110c66082431087c71ca639548a7802b159e31ac629838f078900ae0008007001e0054188863300461ea43e38e531caa453c00e8609041200ac1c7849f161628dc7bb402b8002003c1048007002a0c4458a8d97020e359a00ec023000200540038311003a2b0c5dc8bfd08620a4a011c0230c16000400782090c42001c00a83110056317c5678c6b18a6087c138402b804600040038015062200ac599849f1b3100ae00a8001000e0c4414f40238002003c1048007003a005460f8bb9002e0aac5f840178f4600cc0854001802e000411440178046000400b802b0b9e2e02015c02b002f000411480170002082475a88bf103a2c0c6a195451aa5005e00e8bed0003000400b802b8b82082200bc04b0062000400a80170412188475a88bf1192207443d8311003a00ac2f28d6f2a8a2c2a018c0310003067400e80008063005402580170622082475a88bf103a188400e802b00620e646d9856b2ca500c600a95090061012e00e804b033a2d02025c04b0412188400e82150c79012e0258017119221ec00e80152a720c3c5e2404b802a005c00e831117f9008e0498014803b067400e8023169e461400a4023803a008c5cb86070c46158431f88c910f622fc427800f002a012c5b58787171a2e940078b8101a2005437f849706262d7a025c6070c462e041888b8d08b211b45d2401d8096005400b805118be012c1048621002a005c02880230c0e158431f88bf121650a4629801d18da4994635401d8096005400b80510412181c31080230ac218fca148c53119221ec0638c4108560074045404b804601ec3038017041200542d0836100960aac6b7404b8096005a03dc0850412188403f80b900f605d4372869c80f735f46b7807b1af502e603f808508b2005400b844d03c202e405d814b229e0f5c08740bb9ac2354c1a78d628173116409f820880ff02142378209002a18cc00e80b92a9a08dc03f8d3a81731164310842b08da075c6bd4085810a08243108017089a005404980bb1b12365c6cc863f0df610dc45e88bf1a8644b4485814b1eee46b43418d6681270c4400b40858412005c00a942906c202ec025807f1acd007600b82b50c66119c025865b1bd20072025c0fd0c3a0ad422681e108ce00cc19786490292065412f810304f100c658a8acf00962c942158dde8047024c5564015833a00c42ca8023002a063c5b94031804600541c4808516e5008e0ce80228057036458a4023802a008c018802b000308540008b41172e2ab40f681468057005c1c482150002005405c9523002a005c1c4800100461ddcb25801f117e00ac40e84350426015206ccbfd2c063624305816d0ad902e6a918162806300c400a8023000219ac05b4031802a024c0118001016e18845cb8aad0c0e1584136863100621194ac781c70a6a03ec5d382310726005a018cd99171a123400b4015802a31ac0009631033a00c400a8c5f18762d3c05c91d3118623243f0887b01b231b47d38fc5177250a462940d9802e15ac0c295432322309a05cc19d1882317c5a7860723a602e445f8c53103a50a41cc8bb881730d142364031959e005605c8031002a03640b88db281b32cc400ac0b90062005410c800f002a188c06c8b33164a17bc21e8431158650a458a40d9801e55445858b25009605d406c40b9817203b40ad819d0c4634946988b7323a622fc464881d10f60e645f0815b01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x64440f83fd1026369442e83410509060e0438b8f01ee35241e48085180a04bc6cf85c901160fecb3581af1b4903de58e8085180a367c0438b8f0b92022c21f80f718ae0fecb3581b71b4a057c19383d31dba368c409943f03fe33a418a8c9681ef2c740428c051b3e021c5c785c902d203dc64b81ff1022204c896881d28f20fcc1098d9c81ef060c1898d1f297e20a440e80f701ce369207bd46301ed060e04587bf1b463694a1f80f7862a33a2043c087010a30140db8b1d011650ac6d28da31f4e3672043cb1d0116021460281b727aa315c6c08459296e3672042c1b70116185c1b480851b020dac9718443003a03dc6d280870f7e370207bc08b0c2e4b8c1b58c57275603041b48d9f163a021c18a8ce901ee368c21d94bf0dfa55bca064087963a367c5c78c5702d204a464b80ad07a2021c1ba8efd08be47c403b80751e16099c78240859b3e064c6d2819901160f3c4b68c57030611346748b1d010a36720c9cd9f011611440c18c57003a064c5c740b9817236720ccc01d171d064e6c8830082cf2ad45748be482cb088456e41618332116c564414d829a0002075c3b91a6902e623780b90f8607d205cc459296e301400e8001079e158c05c80e901d502e622c94b7180a007400083cf08f221dc3fe81610172059a0b0c001192e021c0b240b988f221d440a88770fc221cc44d884f10e244b422c94b7180a158c0b081bf061e02e20b3c3cf08f221dc3fe8459296e30141628d1e82c3059c6b5815f0ac6119c187825d046633a405c819302c20ada0b2c56302c907d622c834f1b4a1164a5b8c05003a00041e7847910e244b443a881510e6226c2b1940b0de206fc828815f08de007400083cf08f221dc3f0940b0de21cc438b92490e8e1164438912d1d1e00d443a87df03c207d40d987970ec60b9494f936f051107d61e7847910ee1ff40b241bf840e080c2ef85d50a62030408481bf13ed07ae438927083a32c8c25541b78eee007c6cf876d1ad50056a14802b036e0c440fb807b01b602ec00a8186836f548c90d80ec82db05b405d80db036e00ac028807b030f061c08141b7805603c4023804a835f057c40f419d887e08720bac61703f211ec5c580670421052e0a58195085e051a0a5c42b086a052a0b8c01b006905b601880ec819b2ba40668174827b06a40f4812f0279005601580f1002905262229564827f06bc0e881b703d63cea095c65f0dbd035e06b83c9078e05c206bc16d07a20672068c0d101ae31d464e40d78dfa1bec63740d19b6631cc3818caa819b033410480d7027d033606880cd0291023e160812b011d07ce026856e83df1aac94a41a395d207bc0668bf4832f366c37f8ce6809b167402694d482af15c419a41018c26479a07dc62f02ae05140fa861b03e628a2018c0fb03c615d401882570a3e04040ab81a3032e122a080c0fb10be00c607d836b006200aa07dc10301f60404074802b0176061e1cc80cf10421ff47398106820300ac317958f009503ee0fb807a80a7021c09d401b803618bc02991f48037515c07d810102a2515420a945d28ae07f400d818724360754a1883e9013a07d20fec10101f6061c165401b8036061ca2b824303a5006ea2b807d268254d407d81f50132027490d8333048201440fe823704160864a9c86d310ee2124140824b049a006c10f4223aa8a040a10ac3d51bb507c639785270e6507ae0e884d71e9507460d781b709da135479e41b789e213bc21341af876657bc27984dd21d106b62f4933a835704441d68b7683130a1c84f417f8c2a0b720b1d099214614947c3415b8c52027a0a6c3bd029a06ac0dc8fe6829b3c3c0d78efc82631a6405840e18bd64b42024c0492585030e0a68d8e813f1944256864a8123059c2f282ef05d5011e015823b002a00ac13480e1027604c404f815b0226030c24287a3008e0f1c048807a82b7027c098811306220f1c161819c813f04c408980470622058c000811302b6593402381130dc205fc04f8e791e0e3da417f81091f5105fe06186e108c6044c24287a302fe521c0128099031207620bfc1e50e564e341d0415b803a0c4407241318226011c18880c300a204c41e381eb0d5a0eec0f841319ffe04c403f40e1802a00ac1348113008e0c44070815b00fd058e02882311ffd056e0d4813b045201447ff8131844e01ea070c015005609a4089831101c204ec04381e903520f4478395671ed20334067817481c309a400a802b026206a40618113008e0c4409d80e1028e1ab40ad40e182c639e4070920a82c7217c130894d047219f41d1413182260c44161409181224c32089c4870217030c01540478622118c02384871c16030c10a8113021e001408594150d2e255415e8710821705fc11287b7021604c413b8278826305fc08984050359043e3788264808f0c440fb94152772043c0618485008e55941154047821e030c18881f72412505424293af264a06dc02393a5275a058c09880cd1ee9058e789902504fe4172023d4151c8a4c949d793ad0492058c111827303a2591417b8046821f0c440fb941504ca07dc0d6811306224ee499293af275a505412482732c8a0bdc08790bd1fba0cec888410f9c8a12140db804703a2043a13cd29d027d09de37e94a112222144a03820884e3158c60c42698626005407bc0cb062634cc18980f68197) (ReplayFast.packedGroup 6 0xa7e7948f591eb63cdc78c805d007637f2107c20f044a000c867420f9e86083c79b429d853a3cd41078f40853b089400190cc8533436c87782131e9d0a5e1b487d080b3019402c4295852a4344796822521890a5614a80030426439a14acf39041e3d12149c6470b090a2e36b828b051b36cc1258b3085171b5c143c19104862c92119d5430eba4eca101c287040608dc1198f24850f425479082572141080e78f8203212d0a0e81182a51e210a061e7956b2c5909de045927504ed09fe71d8e2f0006073213cc7b3276509de13b82790442089c7a642799e7e082487642779eaa43f411290f284e7084c822426784ce3d34799824d1ea9099e13390d90412437a133c257000643f20c1c1831e7e3d341078f328307060c86c82252195060e001821321d905ce11190de82c705cc6de40b982c6060c05c42659e1e0884785426384c6437487d82371ea5098e13190d504623cda131c1a500063d220e6cf11039a3c3a12ec25d207109861e9843f064e5814370916d052216c212ed05b00063c5a12dcf711ed609347b9421d9d7e16cc2d84217842e0874819820b207d0876119821d205909660fc82290f3108beaef91ae8447093410790f2842f40ec8178211209107fe980804681d704440758c85075e31fa075c3ad01d507361268f0883673c2c1078f088333006401e951e832b06547cb8f93041e3e320cac1951f1608447c84195844209347c441898c5205e495592dc82f34b6c8e041738eda35ea0b7c25902de42742cf90ac82df16640c4415b9e0e40840d98fde829750a400041358ae212ec28640c584860312086c6ff01c30644062c1f90e6902ce28881ec804710f421d8bd68033008c243801880c307e4598401989fa0062011c019039a038403092c900465492030c0e1018a02cc00c81cd039e0ea40d4807d066a04ec7208fd520a63fa4086822918420184625410d8c260e1c9094061823654e443b887510921f7c18e828305020ba4030817900c2046c405880f100a210c719879506e6096a070c01902b6038204cc1e703ca0262070c01901c2031470940e18032141c0ca93f2818b00640e681cf0dc2140c284850b035a37d401a80c724da163a059c14b018a02cc0708043003207340e792750956184c0a3865f0332549406392a329e10386021806d015102ce062814b003a006408681ed016601b49558e210c52038405a8550821b052c37040b3818a052c0e681ed074a007c01a81d703fe14fc059859b049a3f82059c06d0152009c1d2801f204e3f9c7d89011026a3dc40b781730166085c387810c83db07b481f9053041e40ca062c14b0dc200640e78223045e073c00c814b04461b8419a825d20a640cc0d280c5209109760e780190296088c3708335018a07fe0ff8233049a411a0ffd03103fe40ba062c1a9039e16540628019039a191c1c340c59c1a38bc72080c51c7508be82d9039049a4192111c04303a107b60f68221049a40b20f6d03d042240c20adc50102b5075e829859b1fd1065630a965881a71834069414b9c2a00620a3c613165d04ee0fe81f91849008e0e781cd003218ac29a840b082a01040118365230e1d743e1402380324f541f4401984ba548c1d4825d07ae0f6c00e814b005600640ca81ed028e11642388873103a55140eb401984ba0f6c011802b02760984117801910e620741114261803a02ea09ad0272bca04d212ec02b04ba50a40b6425d80a20fa2001c4e90005095e2758002849b139c001424b8aba000a124c5d10005090e2b48002846f1394001423389c6000a118c4ef000508ae2e3800284531714001422789be000a112c4dd0005088626d8002843f1364001421d89ae000a10cc4d50005084e269800284231344001420f899e000a105c4cd000508262798002840713c400141ff89da000a0fec6d3000507e63678002811f122404741ef83520dea0c9c6190325017602e81ee83eb104c131417782ee50e20dfc1a9070106dea45820e83570f2c1e083b518f9044608881ab16ad06be3478378834b1384001419984f600d43dd8020818f031c70840898112000a0b3cff5214e06cc792408f811e33c20b2c16502cd065e0218130824b076c0d2800082430484092814d83a605320c9c753298900de01b8515000506462ad80028307149ca984131a4ea04c425541778c2a07da09fc06d0a6e040426440cd819a03941e48f6881f7014403d40f783f62c9a065c513027e000a05cc1631f06148c7c2408b8572000a042c5a90bba169a001c0b91b02022c042808b0f7e36746d28003180a368c7d38b1c810b4f0c04240039b46022c58e80cb01f603dc6ce8da50c1a000c3d594ad0e8e02141a98d4880074eac0608335122222741f6851700060212097c5750dd5032e06580fb0f8503de07b80fb81961efc07d40f79b4a1bec6ce40cb934603ec1b593ab01960c4438980f720d1032e06080cb1b3a369458e853318ad032e68e8d1b01961bec18c82e120d103ee05c8d8081ef065c37d86fd19c902e607b8d1f08ae368c05c8da5069e367205cc0f71a3e115c58e80851b46367405c94b718ae301407d885e81ef2c748c28c570172368a043d4d5098605da042c087171e021460280f71b020f3c58e847910e62074aa28d9c81ef02146028d9f010e2e3c2e4808b01ee352409784350792060c62b816906ea)) (q (ReplayFast.packedGroup 6 0xac0a2824e80634634000802b231a00c418883eb00a60044019807127860682019c31100661f0a038cffb0dba06f40da8f0080b3193c0154053861e00ac0198311231a185c05687c312a1014602c8110808f00ac22693ea806700ac018918d002200cc0238c91023a217a023c0730056047c8c6831107d60414008830f014a01b402540338056011c8c6803106220fac082801100960c3c019404b806a06843bb816e806700ac01995a7140500ce01580b3019615c40194047805639bc015918d00620c441f5810500021e8c30b81e10066011c038820300ae059c03080891e46093478f4047806646341f5810500021e8c35b8203098e00ac29f918d089a185c0f0847b02b614ec935403380561134653813080630c3c018885f08ce0ad4018804700660d0c093830c8067011c4a6918d006200cc2268ca702ba362c03b85870165011e015918d06220fc400081ef0c2e056cb2c80ac805b00b403f8b2480630c3c188918d00021f0c0df40238dc2008c36c402b806200aa005c00b001200f432a4031809600c4a14804b01f602ec0b68053020e061a018c0010096011c01880ed00a6036a023c0450402042c018827b02d2014407d807b035202ec0718113092604f2018c03101b6020407d80bb02161f2402380f1030d020608581150f91011608680d701b24eac9e480c1025250a40008139008a0084115808102d2070440b87fd005a045a040c13901b250a400080d7008a008411593c9275604341b58101062a04ec1ec82f101023bfcae391f08277008411581a102763bfc0b58c4482770c5417841018002035c010822b021a0dac05686e102763d2a022c13901b250a40a08045015a04340f08dcd005a3c3408085f90a6e589a022c0d90272185c9e493ab03c20cd418a8627008a3eb48ce414181b204e49e493ab008a185c0f08141062a189c326864b1f5a15d41494141827203649e4877d0c4e185c08681e10dc2373478882650a76192a09cce6f01b104d60e4836e821b043406c411581ae1f02086c14b1cde022206cc23b01af035c11e810a81af04348b8945f23ca04343df847f22e2049c02382e9036e019c24381f7231a0c5406b80d8821b50a43df836b008e07dc06d80f1090e3ea40c7807b879201ea083c04701e2036a081c8f1021903ae7428e7e819b060400a407f83220a3200ac015031a05042ba932f2366484c309848b0a6e0cd42d581e7004a0544a3d9162802b00543e0810a802b033404c862d002a0904997876b1c521dc40bd401580561e8c066809900fa006c0c68461002a011c06d81ff020e027404b828f04860e8c20c839d065a009428f807f0176187414485ab060901fe0788a690baa241403f40cd819a063419a8575091618b40e9815103ce147c2bf825c819b06342ba932f09161dc40ec83db0f8a05ec0e981e702a102c61188219034a3caa04cc3dd00310256370802322d9023672082091c75022e01186e0807701a401d405380a6022c18a808b06d600aca91800101f6014c1ec80cc80a7548c015808b06d602ec083800101f610d4081805304e1022e025802a81030234791406b821e1c4c833402f887e00ac1e9832700d600bc1aa8114805f00bc015806b011602041548234811700ac0358135005f00ac0a187bf064e10fc19a826101161c4c572802f1c8a08748c59357051e099a045c26106220c540f69357043901ae19383d3087e01ac08a808a80d701ac1e98143024a0f4c21f930d03ea0c9c14d80412b86071409c930503ca02640aa83ff1d7d022e0358ec1012a03ac0f6406b8056050c3df832707a610fc058826101d60454035802f8e262b94017406b81d6098418a808b285a107c0358ebe822b466c98540eba04e0872058c02b0c265964015409581020a4496a85b080cb0d5c0154059835603aa01dc613014e1eb441a402f805e088c0b98221219500be86c90fd042243b2016c243049636ca011c2730162008c15386910d1e1a3436b826b05520a440178f3721c6421c83c802d26e220c441e91ab1c2e439401d90cf0a7e14f42d9811521c100ee32d865f247248dc02c402f8d1a1a44347802f04260a841078f191e8600ec9b88065106220f48d58095247201647ae83690b2a1de2017c68d0d221a3c29f853d02ee00bc001906d0a7e1a343488fc7203201740a4900882ef3be414f8f1c829320fc8cc937120e10456355805d26963e8a058c2a90d1e008c36b826280af14ecb12402382921a2c1458057209602c4314868b00ae391436b868f00464f249d58045062a3eb4ae382930552060c2ba900c804702c4346828500ae0a2c347868b0dae1b1c18a80e50552060c29f826d16621cd4475890b1666008ca509419157902c602b82a70d1e1a2c34687c90546070a02bc68b0d1a09cc0a4829d022a05dc33b80b102fe1efc154829902ca0a44072869106360ba415586790f1e1e0c7798f7f1f023e6c14b8056855703943468f788533103c20586910d1e1a3436b82a905220c6c15582990a7e380a155c3390f1e1e0c83d82a38b3a04aa08ac7c3062a045214ec1490d1e1a3474b41498d161a343e081490f9109ce36b82a70d1e0aa414e420f841e09cc81842a185423d6a109d08904263c720d9c1b31e1e40c4109903c836706cc001822520590a768108f070006406a14cc29d05310a86871821321e9) (q (ReplayFast.packedGroup 6 0xbc02e8075164e2cc43bb80f700d60c4418a810500f202ca017c05d00ea2c9c598801d003203ec01780d701b60c4418a8ad90da2041485383c716050416963838323da050a06dc71301ca043c0478f9881af032c11440b383f2042204ec2291ee1017e255869900bd01e603d804a80eb032c052811700ba02740599027010201d403c853f090e4c0c0ed81d9023a16cc03b9625034e199c32d85b10ec2017a059c081013a02cc052805d00f2121c0ed83790b0e02ee095805e813b02740658022813b009c27f816e80d301ec06c405d8026017200cc3e50031017602e848701d901760ec818b009e02ec040857502ba0d1a027c5ed0062035a01cc081020200e2020c1731e22414c112903e8073020407180072a861f0c04080e3000e054c21f83e1227e075403480410152051c2d185750af200e40d3404187c210fc0a9800d013a010401e805d27be4c346ba804e8197020408040bf827600fc3be96672581028e052809e812f091c55c408da3b2052a024c0a30092032a01bce5b0992403432d9267006e02d401e815481070144089407182c6007a030c2a9015901762ba8081017651ec3b580a8804704d40114057814a14dc2c04047807a4764023921c809b10bc1b8402b8f86550c1f840278d6e008a004c6b30045001e003807f0e2605bc18a802a800f0024003802300c2120c093805104f1001e0268007000200240b7802b04d614fc29e810505820544013805702ae09fc01f857a804f020419a85fd0aea59dc13d822b2062404482a905304ae01740e6883f0af6466401380410106400a026c00903d9001e004804d017e1f0c0038009020e0132003c009009a14dc29f802b00e601c419a813f013a025c2649027074a492c33384831baa0c3c30187b30f6a163c0c285790392073c4c4820d0746001a026c037042e036403684c90906014406b4009824a121c3e184b101b600ac93a80092762053409286950f6604f4026918509260f74090404d810209e42bb804d0dee0c6a026d19b276249d4258808d01b600ac3d487b30d2a04f40ba8dd5058204cc81386c3009a3d44880822721e105d6a4480230d720b0409940db8102036c0938278811b1a543e187b3027a0232092d3b109620492099c69f004e05340ba81a9202220d41b4813282eb049400083dd0eee007c82b90031fa61cdc19e883682673c3c82b82e32005018601186b700c104be24991a6820f04140c987090e1604cc08380610165041e35b8003820e000a084c2292201000e00181cc820f05d40e64105a912375438987b30326041c3b98092817f07b4030c3830365015e039807129021baa015c02b0e2601fc18f402b8dc2015c01580b30a7e0b84030408d845209ea030c6e1039a096c0a8800302120182015c0bf0056015c9d881250dc20cd424392fd05a60b7c082808d1b95041693a800927620534092810502420fa408c812e820b0dfc1c240bf8056015c8c280bf27624bfc09240bf803601c489e86e1016614fc3bb92c126061f0c3d9858f0396017a015c057000202fc015810501120182015c0bf0056015c0398335276249d40068009029a078c0b981778a7e14ec8a141058dc2073205fc00100ae1b8405f402b8002015c370802b017f3c4482981b900064ec47ea402b8002015c370807102e6018429b80891b96073401593b124ea15f408284930299015e2588073066a05dc3be81790bfa05fc02b80bf090505fe25886e103d905e60bb877d015a0064a8f807328f505de056801909621b840ea942d00da07b20bac20904ae40c2001d053000640ca026c6f104ee013413d817320a6165c81f417384ca0824113903c816302ec04087ac81470a54058829501463cbc1058f3a82df020406b410b821611a40e387c2826b1acc0a18383026a06ca0b6c6e102da0aa40d9416d8cb61b8415382a906f2076a09ad21f035e04d20a0c0a5023d04d609282a70dc1028e14a821f046e431a009c13f026a028c04e81410b0e072400941678176106c2d7815d83ce4aba0a8cfab1f6209347d9413f81b204d40ae80a3012e02ec2ba81570392054419a90f903ce1b0409f415d8aea055c0e4872c826b057405d808101b215d43b5947b02ae04d4054415d817603643b5932c802704140838575017608b45488151066a004c09e412f817604ba055c0bb00460254055415b8aea055a097c081025d048613a81a70242051a015c293005500ee01d802a828f051c0154157a5e200aa0aac1890055052e0bc802a829316e40154087810e00aa0a2c197005504c6098802a827f04fc0154143a3c600aa026c04d005505060e8802a827b07cc015413b82ea00aa09cc3fb0055049e0d6802a823f4f04015409f813e00aa08bc5ad0055045627c802a82274844015411193ce00aa086ce310055042e3e7802a820f16740154105a9aa00aa080d659005503eea15802a81db4f0c01540e3a7b200aa06dd3f300550366909802a81af468c01540bb8c4e00aa052c62900550206309802a80ff1efc015407b8ae200aa03cc64d005501d6325802a80e7191c01540718c8a00aa029c6170055014630a802a809747d40154033986a50fc636403182ae00aa008c0110056113430b839123b50046015918d06220c3c018825f00a20f9c03c80330022012a019c02b089a185c23d8031006601e403a872c8067) (ReplayFast.packedGroup 6 0x1160228010816703ac00840338066004201dc0a50075027e0628010812703f400840918c6a0042044c089002102365348010801f003c0084087a96e0042042d587002101fe71f801080cb448c008405baa8a0042025cfa7002100f607880108057033c0084029814a180a00bc0350456005a012c03d0119000e0d980b30005005e0088089040205a4787812f1fcd00465928011028201fc599860d16621bec00c800101020094581874d0792005400b8252804b02945928b310022050403f8b330df60194561833712221f840128ad90da2041c0254025966200440a0807f16662c940328ac3066e2444428831315f20cc418a8aec8023004458a4017820207e200ac1010491004600b8b27002205bc00a82a700f61b8200ac015000217241e7902080230294025805b166201ec0fc80150002005c59385c922060f3c853846f0f86004401580290049016e00a8001002e2c9c2e48b3102de01ec0fc8007220500a61c683d50ce203d2012c011002e2c9c00a800108de0094561929d021603d2012c01500022c9430780930eba555c581401180222c2a00bc46f002e005401287c3022100962ba8001166207e412480ab0f86440a00bc575002a00041e7846f16621e8c065802d03f2092408280ab01f643dc76483eb03be0e340454011802a00042378017006a00442ba802501da00bc59881f90492001c05590fc804b029423787c3023d00465928b310dfe2bb42378017006a11541b4801500020f3c01283eb00522c0c16a857515860414008866515f202445674029964a2cc437d8b32804b2c9459886fb0de2550c599401788aa005400083cf0eda05ac45c805b002e2194430887511f611cc1ad84290e8e0094042401788aa2cc4014805b0eda0054000816b117217241e78b25130a09541fa821b064a0944383887110ea0abc3ef835b002e1e62042cb31164a219c3f080cb01c1016e00a8001079e2cc40698b2480530054000816b0eda11541e78b31164a22e40698015000205ac3b685c908aa0f3c598802908e621c443a8861114a1f7c4c28255010a0d6c0778799064a1024366835080530054000845507ea2614432887522290096378956509824a7458040178d9a0d7a00ac0152a462c2c237801502e202942378015013e0edc087842f2a462cc40fd802515f21c1c43a87df002d00968c28014802f01ec12c4015802a11bc068801d16622c94561840315da009401483b707862c2c00b8b02805311bc00e8ac3164a2cc456780d108062bb4012801500522c0c00b8b0b060e1102014c46f003a2b0c5928b31159e49c4439881d12ca03440a7840315da00942278015056a24fc174812d164a2cc49388873103a259409488770fc2100c57680c108de00a4312803501b2056c03d81f9233604241734029964a03542178371005208ba012cb251586183c598834d1665005623780d1164a2cc400a834f16650056087842f08de03445988b25029e11dc06a80c910e221cc43b912d10ae20743f0896502522b3c49f8af9055e005420385e10f3e081ca5e815f00b6046c07483950c2220fc0438557032203cc593827d1616009438b80dd03e2239c1794025814a1544984854f0a3e14743fa84bf03360092043cb25166203e438d86bc802b029423780d1021e10bc598847710e20774592814f10e620744b28acf025221d43ef88770fc2100c576844f0c1e00bc01681f901c21ccc37885210e2e5594a77874701fe00d400a8b0b076e1e543b18087257103fe896862528f2081407f410d8eb2499c0ad8575021a0174055827f02f5043605282b1012a1b040f640c181822c94086814f021f0074561410d88de115409b80d082132cc437880d9020f155c39a410583f2092405590a681ff07e4114879280cf00c4033408b8116483207dc081046503de040947a81e701ecacd40db80f651ba009c01303a502de05b8c1481af00646c440d1959e116458a40978346025c59240c7964a039447b8cf081770e940f640b389fe009a054c46102f902760af87630b36483401a409b931e03a408683031a210266040857501fd022e040853b024501e6050809b004901de2ba81a9011209240fc80b101563d2a038c77700e101d601a806f80320002035c06103d9019e03b817680c715e40ab405f887e305c981806f2ae901760e48013819601740099027074a017c036900d003200d400f81d703f2058a02fc0990745017602e80950032017a02ec01900ba017e2dd80c7006901760f6838b09561cb434c877901321b8a017c0510201008616b8c62803305bc0a4807b003201d402e92c7011605b42a940198042006403a853f00ce00740478315265a07b200cc075004214e429f806700ba007403180a5006200640ca8043036212ac2c080ba8043017c03a805d003a018c010802f003201ac0f683a500da251481380f3090602a403c809c81534c0c03a801900ba02a4a1681d504ea118420b839f061a1034173831880f34c0c18a826902c203c47de406b80ea017402184ab0cb604ac07994f1028e0724063405f80ea006429e806b00f207b4021805e80f3022c468406b80ea0e0c0358485028101ae03c87130d7601d4967805d003202cc231831305f61ddc0958773262e0cbc0358e44816701742c1407980ba0c442c1406381ca0c54031406b84720342017c0a5022e)))) (q (q (ReplayFast.packedGroup 5 0x2c06580048017000c6354005811209240d48004801321cc40e805a800f001c017800a800f003c01a85c901123c3c0d48007001e00d42e480610011003e003807700f6020c005c0070352032c124808900121f0c0308f16800f36cc01580cb011209240f481a90049000e001800700a60402003c003003a00040038003003a092404480058012009c787921f00d5000e0038003000a002c06580b701120a1c0d48625050202345fe800f06222f82005c069000a01dc003400983f2414a002c0070012000400c8005014607e400580730f86004c7208019000a013c2ba81df011614ec0b380f70081004e01380950245002e07190650bd202aa004c007019601bc01a822903f2414c0138022800f000c0038001003a3072003c003183a011402981010112014c00a81a91e1e002c0539667028201b43e18451026207b4363800929e2092400b80ab20a5000e00180cb03d2001c00c800f811e00da003c1e901ca001c00780971ef9003e003845903d2021c06340078f8607a4047800708b249c40a7887319e220740498065014a030409485d5009a057c00940079b12365c671810302b1001603d81148007032c0038003000a003c00080d7005a36540428825122a36548ae80391ac1003e0028003000e003c016c02d000e000c0028d98805b001c002804b1b11003e044802d1b2a36cc01580b2800f00b4001801900020224003831506221b8478881f903fa36cc63c8cab007a0242003c019000d000e0a48002800f0c540564003800a012406b802b0352113c017800f0f46014407180072aca000c11480750aea1d64055822d021a37c412d8f7325d2015c0b94003889e00bc028804901c6001cab2800501ae00ac0078f71047e000c02e8199008e3ec401e830f1a310126002802f03d2362401580378002022412480259ee217ec787400f805a01440f4800f0002022402c8f0d000e17ec0a280af1b11003e0f481a901ae00ac06c802d00ea08a47ca8037004a0122002c46f000a1f0c0a04005814a03040d4844f085e11640f5807f08ea44b46d9887710ea1f843ef80c51aa602746b780cd00ea003ca3c809b1a4a03a415a846702820c3c64f86d1048a1d1cab286f1000e1cbc0028717065e036c37b409d885e116423a88750fbe21dc3f0887310ba01fc6d981eb0352113c237827d064601d42ba80d9045a01ec0fc809f01be02ac3788747021a414c3ca833f013a0dc2062c459018201fc08c955101ce09ec13e8d6e818311641db83c3010e35bcaa88d52814b01440008101079e10bc22c846f00fe54146d980770069026e312826e8023026c0084099814a026203bc0770021) (ReplayFast.packedGroup 3 0x2c00293030352032cb338043001a02b423295791716001c1e48c170272078c18a92b5055236cc389808103da019c05c400b8352032c0568007079201f40fc82a90505001e0028c172606078c0d48081000e10fc00583df053655cc007805f007615d406c8079006202f4014400f8102067401f804f0151002e00284652af2305c0d48099129a38ac0ce8e9e800f02040d48007020202b2003c00526060dac05a8c17027206a4003816f0142141c38a858f02b6018c3369595062a0f641b681650375001e002836b03520c540b28036800b001c0658004800f032c0448249001606a405f8f0e800b001c0028c1c8017)) (q (ReplayFast.packedGroup 2 0x14001800b00020074a5d8bb88017000ca9c838f184e11e41e18c41000a000c000801d177231ac0a99551042a00ca003c06f000b032c12480891e1e032c00281a9015a0a94147800700160e8c058812e801706a405881a9015a0aa4095800a800f001400381a90161002e97480ba800f13ec0018020800b) (q (ReplayFast.packedGroup 1 0x240018777006a01c400f80c3033e1db4008805480130004a918002800b00740004003800e000c000801d18a62ee462f80090015000600280008017) (ReplayFast.packedGroup 0 0x2800300360002002c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30567 : (runProg 6 (evenMask 217) (s30567,get4 s30567 0) p30567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h102 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R Z7403 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z724,(R (R Z4368 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1475 29),(R Z5153 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z147,Z3633,Z7583,Z147⟩,⟨(R Z1014 u24 24),(R (R Z4705 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u88 Z1643 88),Z5347,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3863,(R Z7821 u108 108),(R u103 Z344 103)⟩,⟨(R u88 Z1181 88),(R Z4836 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1851,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1851,Z1851⟩,⟨Z2753,(R Z6778 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,⟨Z1390,(R (R Z4990 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u106 Z2179 106),(R (R Z5716 u63 63) u127 127),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3055 60),(R Z6964 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4467 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z5202,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6270,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z183,Z3679,Z7706,Z183⟩,⟨Z1030,(R Z4739 u72 72),Z1030,Z1030⟩,⟨(R Z1736 u42 42),Z5403,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3989 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R (R (R Z4872 u72 72) u102 102) u120 120),Z1254,Z1254⟩,⟨Z1934,(R Z5553 u102 102),Z1934,Z1934⟩,⟨(R u103 Z2829 103),Z6831,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z561,(R Z4176 u120 120),Z561,Z561⟩,⟨Z1409,(R (R Z5050 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2210,(R (R Z5782 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7062,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R (R Z7456 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z930,Z4529,Z930,Z930⟩,⟨(R u93 Z1528 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3760,(R Z7731 u64 64),Z247⟩,⟨Z1095,(R Z4766 u72 72),Z1095,Z1095⟩,⟨Z1800,(R Z5434 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6604 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1330,(R (R Z4920 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u103 Z2011 103),Z5603,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2933 113),Z6853,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4247,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1425,Z5083,Z1425,Z1425⟩,⟨(R u60 Z2248 60),(R Z5864 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7126,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R (R Z7476 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z983,(R (R Z4588 u63 63) u127 127),Z983,Z983⟩,⟨(R u93 Z1580 93),(R Z5299 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6366,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3818,(R Z7765 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨(R u88 Z1137 88),(R Z4802 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1829,Z5462,Z1829,Z1829⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6670 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,⟨Z1356,Z4952,Z1356,Z1356⟩,⟨Z2045,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2045,Z2045⟩,⟨(R Z2994 u124 124),(R (R Z6902 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4324,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,(R (R Z5114 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2304 45),Z6006,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3335,(R (R Z7297 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4400,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5160 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6136,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z159,Z3641,(R Z7604 u64 64),Z159⟩,⟨Z1018,(R Z4715 u120 120),Z1018,Z1018⟩,⟨(R Z1655 u80 80),(R Z5359 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3873,(R Z7830 u108 108),Z354⟩,⟨Z1186,(R Z4847 u72 72),Z1186,Z1186⟩,⟨Z1860,(R Z5523 u102 102),Z1860,Z1860⟩,⟨Z2769,(R (R Z6783 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,⟨Z1394,Z5006,Z1394,Z1394⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z5724 u63 63) u102 102) u127 127),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u60 Z3062 60),Z6992,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z7442 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z898,Z4474,Z898,Z898⟩,⟨Z1500,Z5210,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3719,(R Z7713 u108 108),(R Z190 u72 72)⟩,⟨(R u88 Z1034 88),(R Z4746 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u106 Z1758 106),(R (R Z5411 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,(R Z4011 u72 72),Z459,Z459⟩,⟨(R u93 Z1286 93),(R (R Z4894 u72 72) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,(R (R Z5576 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2843,(R Z6838 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z4185 u63 63) u127 127),Z565,Z565⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨Z2214,(R (R Z5803 u102 102) u120 120),Z2214,Z2214⟩,⟨Z3158,(R (R Z7071 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7462 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z934,Z4545,Z934,Z934⟩,⟨(R u93 Z1532 93),(R Z5259 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u108 108),(R (R Z6334 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z256,Z3764,Z7735,Z256⟩,⟨(R Z1118 u24 24),(R (R Z4775 u72 72) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R u60 Z2633 60),(R Z6630 u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,⟨Z1342,Z4931,Z1342,Z1342⟩,⟨(R u103 Z2022 103),(R (R Z5616 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2947 60),(R Z6862 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z593,(R (R Z4252 u63 63) u127 127),Z593,Z593⟩,⟨(R u60 Z1429 60),Z5089,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),Z5966,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7161,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z988,(R Z4604 u102 102),Z988,Z988⟩,⟨(R u93 Z1591 93),(R Z5308 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3825,Z7770,Z300⟩,⟨Z1148,(R (R Z4809 u72 72) u120 120),Z1148,Z1148⟩,⟨Z1833,(R (R Z5472 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,⟨Z1360,(R Z4962 u120 120),Z1360,Z1360⟩,⟨Z2049,Z5666,Z2049,Z2049⟩,⟨(R u60 Z3007 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z671,(R Z4336 u102 102),Z671,Z671⟩,⟨(R Z1461 u124 124),(R Z5123 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2314 109),Z6022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R (R Z4420 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6192,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z165,Z3647,Z7621,Z165⟩,⟨(R u88 Z1022 88),(R (R (R Z4720 u63 63) u120 120) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3877,(R Z7847 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1229 88),(R (R Z4855 u72 72) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1868 u108 108),(R (R Z5531 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6787 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,⟨Z1401,(R Z5023 u102 102),Z1401,Z1401⟩,⟨(R u106 Z2187 106),Z5745,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3072 60),(R Z7002 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z40 1)⟩,⟨Z906,Z4506,Z906,Z906⟩,⟨(R u29 Z1504 29),Z5216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z194,Z3729,Z7718,Z194⟩,⟨(R u29 Z1057 29),(R Z4753 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),Z5418,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z476,(R Z4031 u72 72),Z476,Z476⟩,⟨Z1304,(R (R (R (R Z4900 u63 63) u72 72) u120 120) u127 127),Z1304,Z1304⟩,⟨Z1948,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1948,Z1948⟩,⟨(R (R Z2864 u24 24) u64 64),Z6842,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z573,Z4194,Z573,Z573⟩,⟨(R u60 Z1417 60),(R Z5064 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2232,Z2232⟩,⟨(R Z3182 u64 64),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R (R (R Z7467 u16 16) u64 64) u80 80),Z88⟩,⟨Z954,(R (R Z4550 u63 63) u127 127),Z954,Z954⟩,⟨(R u93 Z1536 93),Z5266,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6344 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z263,Z3774,(R Z7741 u108 108),Z263⟩,⟨(R u88 Z1124 88),(R Z4787 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1821,Z5448,Z1821,Z1821⟩,⟨(R u60 Z2646 60),(R Z6644 u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4070,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1347,Z4938,Z1347,Z1347⟩,⟨(R u103 Z2027 103),(R Z5623 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2971 u42 42),(R Z6867 u108 108),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z612 u80 80),Z4296,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1433 60),Z5097,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2262 60),Z5978,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3319,(R (R Z7194 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z993,(R (R (R Z4618 u63 63) u102 102) u127 127),Z993,Z993⟩,⟨(R (R Z1627 u16 16) u24 24),Z5322,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z6396,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3831,(R Z7780 u108 108),Z308⟩,⟨(R Z1169 u24 24),(R Z4815 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1837,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1837,Z1837⟩,⟨Z2734,(R (R Z6716 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z529,(R (R Z4118 u63 63) u127 127),Z529,Z529⟩,⟨Z1374,Z4977,Z1374,Z1374⟩,⟨(R u103 Z2061 103),(R (R Z5697 u63 63) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3045,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z695 u16 16),(R Z4354 u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5137 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,Z7345,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4447,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5185,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6228,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z176,Z3660,Z7692,Z176⟩,⟨(R u88 Z1026 88),(R Z4733 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5384 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6510,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,(R Z3976 u72 72),Z406,Z406⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4863 u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u45 Z1879 45),(R (R Z5541 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2791,(R Z6805 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z557,Z4166,Z557,Z557⟩,⟨Z1405,Z5042,Z1405,Z1405⟩,⟨Z2198,(R (R Z5752 u63 63) u127 127),Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7017 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z923,Z4514,Z923,Z923⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z7723,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z4757 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),(R Z5427 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4041 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1322,Z4907,Z1322,Z1322⟩,⟨(R u103 Z2007 103),Z5593,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2902 49),Z6848,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z580,(R Z4219 u102 102),Z580,Z580⟩,⟨Z1421,(R (R Z5072 u63 63) u127 127),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z5855,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3207,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨Z960,(R Z4575 u120 120),Z960,Z960⟩,⟨(R u29 Z1556 29),(R Z5279 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3800,(R Z7749 u108 108),Z270⟩,⟨(R u88 Z1133 88),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1825,(R Z5455 u102 102),Z1825,Z1825⟩,⟨(R (R Z2675 u120 120) u124 124),Z6660,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4080,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1352,Z4942,Z1352,Z1352⟩,⟨Z2041,(R (R Z5642 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u106 Z2989 106),(R Z6880 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4313,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1444,Z5104,Z1444,Z1444⟩,⟨(R u45 Z2299 45),Z5992,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R (R Z7200 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R Z7530 u64 64),(R u65 Z130 65)⟩,⟨Z1003,(R (R Z4690 u63 63) u127 127),Z1003,Z1003⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5336 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6408,Z2522,Z2522⟩⟩,⟨⟨Z340,Z3854,(R Z7801 u108 108),Z340⟩,⟨(R u88 Z1177 88),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1845,(R Z5499 u120 120),Z1845,Z1845⟩,⟨Z2747,(R Z6747 u64 64),Z2747,Z2747⟩⟩,⟨⟨Z534,Z4123,Z534,Z534⟩,⟨Z1384,(R Z4982 u102 102),Z1384,Z1384⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5703 u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z3049 u124 124),(R (R Z6943 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4363,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),Z5143,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R Z7352 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),Z4374,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1476 29),Z5155,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z148,Z3635,Z7586,Z148⟩,⟨(R Z1015 u24 24),(R (R Z4706 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1645,(R (R Z5351 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3864,(R (R Z7822 u64 64) u108 108),(R u103 Z345 103)⟩,⟨(R u88 Z1182 88),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1854,(R (R Z5508 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2754,(R (R Z6779 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨(R u106 Z2180 106),(R Z5719 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3056 60),Z6982,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R (R Z7438 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4468 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),Z5203,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z187,Z3691,Z7707,Z187⟩,⟨Z1031,(R Z4740 u72 72),Z1031,Z1031⟩,⟨(R Z1737 u42 42),(R Z5404 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3992 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z4874 u72 72) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,(R (R Z5555 u102 102) u120 120),Z1936,Z1936⟩,⟨(R u103 Z2832 103),(R Z6832 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z562,Z4182,Z562,Z562⟩,⟨Z1410,(R Z5052 u120 120),Z1410,Z1410⟩,⟨Z2211,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7459 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z931,Z4531,Z931,Z931⟩,⟨(R u93 Z1529 93),Z5253,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6328 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z250,Z3761,(R Z7732 u64 64),Z250⟩,⟨Z1114,(R (R (R Z4767 u63 63) u72 72) u127 127),Z1114,Z1114⟩,⟨(R u103 Z1808 103),Z5437,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6608,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,(R (R (R Z4047 u63 63) u72 72) u127 127),Z491,Z491⟩,⟨Z1335,Z4921,Z1335,Z1335⟩,⟨(R u103 Z2013 103),(R (R Z5607 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2934 113),(R Z6855 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4248,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5084 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2249,Z2249⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7152 u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R (R Z7477 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z984,(R Z4600 u102 102),Z984,Z984⟩,⟨(R u93 Z1581 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3820,(R Z7767 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1139,(R Z4803 u72 72),Z1139,Z1139⟩,⟨Z1830,(R (R Z5463 u63 63) u127 127),Z1830,Z1830⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6672 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z516,Z4100,Z516,Z516⟩,⟨Z1357,Z4953,Z1357,Z1357⟩,⟨Z2046,(R (R Z5652 u63 63) u127 127),Z2046,Z2046⟩,⟨Z2999,Z6912,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4326,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,Z5117,Z1453,Z1453⟩,⟨(R u45 Z2305 45),Z6008,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R (R Z7298 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R (R Z7412 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R Z4408 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5161 u102 102) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6146,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z162,Z3642,(R Z7612 u108 108),Z162⟩,⟨Z1019,(R Z4716 u120 120),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5362 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6446 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3874,Z7840,Z357⟩,⟨Z1193,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1193,Z1193⟩,⟨Z1863,Z5526,Z1863,Z1863⟩,⟨Z2778,(R (R Z6784 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,⟨Z1395,Z5007,Z1395,Z1395⟩,⟨(R (R u106 Z2184 106) u108 108),Z5738,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u60 Z3066 60),(R Z6994 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z901,Z4491,Z901,Z901⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z191,Z3722,(R Z7715 u108 108),Z191⟩,⟨Z1042,(R Z4749 u72 72),Z1042,Z1042⟩,⟨(R Z1761 u102 102),(R Z5413 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6542 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z462,(R (R Z4016 u72 72) u102 102),Z462,Z462⟩,⟨(R u93 Z1287 93),(R Z4896 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,(R Z5577 u120 120),Z1945,Z1945⟩,⟨Z2846,Z6839,Z2846,Z2846⟩⟩,⟨⟨Z567,(R (R Z4186 u63 63) u127 127),Z567,Z567⟩,⟨Z1414,Z5061,Z1414,Z1414⟩,⟨Z2229,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2229,Z2229⟩,⟨(R Z3179 u64 64),(R (R Z7072 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R (R Z7463 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z936,Z4547,Z936,Z936⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6341 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z259,Z3765,Z7736,Z259⟩,⟨(R Z1119 u24 24),(R (R Z4780 u72 72) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,(R (R Z5442 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u60 Z2637 60),(R Z6632 u108 108),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,⟨Z1343,Z4932,Z1343,Z1343⟩,⟨(R u103 Z2024 103),(R Z5619 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 Z2950 60),(R Z6863 u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z594,Z4254,Z594,Z594⟩,⟨Z1430,Z5090,Z1430,Z1430⟩,⟨(R u60 Z2259 60),(R (R Z5970 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7166 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z989,(R (R Z4608 u102 102) u120 120),Z989,Z989⟩,⟨(R u93 Z1593 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,Z3827,(R Z7776 u108 108),Z302⟩,⟨Z1160,(R Z4811 u72 72),Z1160,Z1160⟩,⟨Z1834,(R Z5475 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,⟨Z1368,(R (R Z4965 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2050,(R (R Z5671 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u60 Z3008 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4345,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u124 124),Z5125,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z6024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7305 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z7417 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z776,Z4422,Z776,Z776⟩,⟨(R u93 Z1488 93),(R Z5179 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6200,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z166,Z3649,(R Z7622 u64 64),Z166⟩,⟨Z1023,(R (R Z4730 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5372 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3878,(R Z7852 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1232 88),(R Z4857 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1869 u108 108),(R Z5533 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z6788 u16 16) u80 80),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z554,(R Z4154 u102 102),Z554,Z554⟩,⟨Z1402,(R (R Z5025 u102 102) u120 120),Z1402,Z1402⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5746 u63 63) u127 127),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7003,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R (R Z7447 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z907,(R (R Z4510 u63 63) u127 127),Z907,Z907⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z6314 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7720,(R u1 Z195 1)⟩,⟨Z1065,(R Z4754 u72 72),Z1065,Z1065⟩,⟨(R Z1787 u39 39),Z5419,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6576 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,(R Z4032 u72 72),Z480,Z480⟩,⟨Z1307,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1307,Z1307⟩,⟨Z1949,(R (R Z5586 u63 63) u127 127),Z1949,Z1949⟩,⟨(R (R Z2865 u24 24) u64 64),Z6843,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z574,Z4206,Z574,Z574⟩,⟨Z1418,Z5067,Z1418,Z1418⟩,⟨Z2235,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z2235,Z2235⟩,⟨Z3195,(R (R Z7076 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z89 1)⟩,⟨Z957,(R (R Z4551 u63 63) u127 127),Z957,Z957⟩,⟨Z1553,(R (R Z5267 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z264,Z3793,Z7742,Z264⟩,⟨(R u88 Z1125 88),(R Z4788 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R Z6648 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4071,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1348,Z4939,Z1348,Z1348⟩,⟨(R u103 Z2028 103),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u106 Z2978 106),(R (R Z6868 u64 64) u108 108),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4300 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1440,(R Z5098 u120 120),Z1440,Z1440⟩,⟨(R Z2264 u42 42),Z5980,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3320,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z997,(R (R (R Z4619 u63 63) u102 102) u127 127),Z997,Z997⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5323 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6398 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z314,Z3832,Z7782,Z314⟩,⟨(R Z1170 u24 24),(R (R Z4817 u72 72) u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨Z2737,(R Z6724 u108 108),Z2737,Z2737⟩⟩,⟨⟨Z530,(R (R Z4119 u63 63) u127 127),Z530,Z530⟩,⟨Z1380,(R (R Z4978 u63 63) u127 127),Z1380,Z1380⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5698 u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z714,(R Z4356 u120 120),Z714,Z714⟩,⟨(R u29 Z1468 29),Z5138,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R Z7346 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7434 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6238,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z177,Z3672,Z7697,Z177⟩,⟨(R u88 Z1027 88),(R Z4734 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1712,(R (R Z5386 u102 102) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3980 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4866 u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u45 Z1880 45),(R Z5542 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2794,Z6813,Z2794,Z2794⟩⟩,⟨⟨Z558,Z4172,Z558,Z558⟩,⟨Z1406,(R Z5043 u120 120),Z1406,Z1406⟩,⟨Z2199,(R Z5759 u102 102),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7020 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7453 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z924,(R Z4518 u102 102),Z924,Z924⟩,⟨(R u29 Z1509 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7724,(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z4758 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),Z5429,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4043 u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1323,(R Z4912 u102 102),Z1323,Z1323⟩,⟨(R u103 Z2008 103),(R (R Z5597 u63 63) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2908 49),(R Z6849 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z581,(R Z4220 u102 102),Z581,Z581⟩,⟨(R u60 Z1422 60),Z5073,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2239 u108 108),(R (R Z5856 u63 63) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3208,(R Z7106 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u1 Z99 1)⟩,⟨Z962,(R Z4576 u120 120),Z962,Z962⟩,⟨(R u29 Z1564 29),(R (R Z5281 u102 102) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6358,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3801,(R Z7751 u108 108),Z281⟩,⟨(R u88 Z1134 88),(R Z4799 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1826,Z5458,Z1826,Z1826⟩,⟨(R (R Z2676 u120 120) u124 124),Z6664,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4083,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1353,Z4946,Z1353,Z1353⟩,⟨Z2042,(R Z5643 u120 120),Z2042,Z2042⟩,⟨Z2990,(R Z6882 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4314,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1445,(R Z5106 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2300 45),Z5996,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R Z7550 u108 108),Z139⟩,⟨Z1004,(R (R Z4691 u63 63) u127 127),Z1004,Z1004⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5339 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3858,(R (R Z7802 u64 64) u108 108),(R u103 Z341 103)⟩,⟨(R u88 Z1178 88),(R Z4828 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1847,Z5501,Z1847,Z1847⟩,⟨Z2748,(R (R Z6749 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z536,Z4124,Z536,Z536⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨(R u109 Z2122 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4364,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1472 29),Z5146,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R (R Z7382 u64 64) u108 108),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R (R Z7405 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z746 u16 16),Z4377,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6116,Z2329,Z2329⟩⟩,⟨⟨Z152,Z3637,(R Z7587 u64 64),Z152⟩,⟨(R u88 Z1016 88),(R (R Z4707 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1647 88),Z5352,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3866,(R Z7824 u108 108),(R u103 Z346 103)⟩,⟨(R u88 Z1183 88),(R (R Z4840 u72 72) u102 102),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1856,(R (R Z5520 u63 63) u127 127),Z1856,Z1856⟩,⟨Z2755,(R (R Z6780 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,⟨Z1392,Z4997,Z1392,Z1392⟩,⟨(R u106 Z2181 106),(R (R Z5721 u102 102) u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 Z3060 60),Z6984,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R (R Z7439 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z883,Z4469,Z883,Z883⟩,⟨(R u93 Z1498 93),(R Z5204 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3716,Z7708,(R Z188 u72 72)⟩,⟨(R u88 Z1032 88),(R Z4741 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u106 Z1752 106),(R (R Z5407 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4001 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1267 29),(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1937,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1937,Z1937⟩,⟨(R (R Z2835 u120 120) u127 127),Z6833,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z563,Z4183,Z563,Z563⟩,⟨Z1411,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1411,Z1411⟩,⟨Z2212,(R (R Z5788 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z932,Z4535,Z932,Z932⟩,⟨(R u93 Z1530 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,(R (R Z6330 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z251,Z3762,Z7733,Z251⟩,⟨(R Z1116 u24 24),(R Z4769 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1809 103),Z5438,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1336,Z4922,Z1336,Z1336⟩,⟨(R u103 Z2016 103),Z5612,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),(R Z6856 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4250 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,(R (R Z5087 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u60 Z2250 60),(R (R Z5868 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7156 u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z985,(R Z4602 u102 102),Z985,Z985⟩,⟨(R u93 Z1582 93),(R Z5303 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z6376 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3821,(R Z7768 u64 64),(R (R Z297 u72 72) u102 102)⟩,⟨Z1140,(R (R Z4804 u72 72) u102 102),Z1140,Z1140⟩,⟨Z1831,(R Z5464 u102 102),Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z6688 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z517,Z4104,Z517,Z517⟩,⟨Z1358,Z4960,Z1358,Z1358⟩,⟨Z2047,Z5657,Z2047,Z2047⟩,⟨(R u60 Z3002 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4327,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1456,(R Z5118 u102 102),Z1456,Z1456⟩,⟨(R u45 Z2312 45),Z6018,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,(R (R Z7299 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R (R Z7414 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z4418 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5163 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z163,Z3644,(R Z7616 u108 108),Z163⟩,⟨(R u88 Z1020 88),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5363,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3875,(R Z7841 u64 64),Z360⟩,⟨Z1200,(R (R Z4850 u72 72) u102 102),Z1200,Z1200⟩,⟨(R Z1865 u108 108),Z5527,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z6785 u16 16) u80 80),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,⟨Z1396,(R (R Z5011 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5739 u120 120),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u60 Z3067 60),Z6995,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R (R Z7444 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z904,(R Z4498 u120 120),Z904,Z904⟩,⟨(R u29 Z1502 29),Z5212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3724,(R Z7716 u108 108),(R Z192 u72 72)⟩,⟨(R u29 Z1044 29),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R (R (R Z5414 u63 63) u120 120) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6544 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,(R Z4027 u72 72),Z465,Z465⟩,⟨(R u93 Z1292 93),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,(R (R Z5580 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2852,Z6840,Z2852,Z2852⟩⟩,⟨⟨Z568,(R (R Z4187 u63 63) u127 127),Z568,Z568⟩,⟨Z1415,Z5062,Z1415,Z1415⟩,⟨Z2230,(R (R Z5807 u102 102) u120 120),Z2230,Z2230⟩,⟨(R Z3180 u64 64),(R (R Z7073 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R (R Z7464 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R u93 Z1534 93),Z5263,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6342 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z261,Z3767,Z7738,Z261⟩,⟨(R Z1121 u24 24),(R Z4782 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1819,Z5443,Z1819,Z1819⟩,⟨(R u60 Z2639 60),(R Z6638 u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4062,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1344,Z4935,Z1344,Z1344⟩,⟨(R u103 Z2025 103),(R Z5620 u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u60 Z2959 60),(R Z6864 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z599,Z4256,Z599,Z599⟩,⟨(R u60 Z1431 60),Z5091,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2260,(R (R Z5972 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3317,(R (R Z7173 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z991,(R Z4615 u102 102),Z991,Z991⟩,⟨(R Z1604 u127 127),(R (R Z5312 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z305,Z3829,(R Z7777 u108 108),Z305⟩,⟨Z1166,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1166,Z1166⟩,⟨Z1835,(R Z5476 u102 102),Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6704,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z4116,Z524,Z524⟩,⟨Z1369,Z4973,Z1369,Z1369⟩,⟨(R Z2053 u39 39),(R (R Z5676 u102 102) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z3009 60),(R (R Z6937 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4350,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5126 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2316 109),(R Z6028 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7418 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z6208 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z167,Z3651,Z7689,Z167⟩,⟨Z1024,(R (R Z4731 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6506 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3879,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1238 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1870 u108 108),Z5536,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6791 u16 16) u80 80),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z555,(R Z4155 u102 102),Z555,Z555⟩,⟨Z1403,(R Z5027 u102 102),Z1403,Z1403⟩,⟨Z2189,(R Z5748 u120 120),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7009 u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z7448 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z908,(R (R Z4511 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1506 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2440,(R (R Z6315 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7721,(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z4755 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),Z5420,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4035 u72 72) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1315,Z4904,Z1315,Z1315⟩,⟨Z1950,Z5587,Z1950,Z1950⟩,⟨(R (R Z2866 u24 24) u64 64),Z6845,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z575,Z4210,Z575,Z575⟩,⟨Z1419,(R Z5069 u120 120),Z1419,Z1419⟩,⟨(R Z2236 u108 108),(R (R (R Z5816 u63 63) u102 102) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R (R Z7077 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z90 1)⟩,⟨Z958,(R (R Z4552 u63 63) u127 127),Z958,Z958⟩,⟨(R u29 Z1554 29),Z5275,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z265,Z3794,(R Z7747 u64 64),Z265⟩,⟨Z1128,(R Z4789 u72 72),Z1128,Z1128⟩,⟨Z1823,(R (R Z5453 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2651,(R (R Z6652 u64 64) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,⟨Z1349,Z4940,Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z5638,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2979,Z6869,Z2979,Z2979⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4310 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1441,Z5100,Z1441,Z1441⟩,⟨(R u45 Z2297 45),Z5986,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3321,(R (R Z7196 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨Z998,(R (R (R Z4620 u63 63) u102 102) u127 127),Z998,Z998⟩,⟨(R (R Z1629 u16 16) u64 64),Z5325,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6400 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z317,Z3842,(R Z7795 u64 64),Z317⟩,⟨(R Z1172 u24 24),(R Z4821 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1839,(R Z5495 u120 120),Z1839,Z1839⟩,⟨Z2744,Z6732,Z2744,Z2744⟩⟩,⟨⟨Z531,(R (R Z4120 u63 63) u127 127),Z531,Z531⟩,⟨Z1381,Z4979,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5700,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z715,Z4361,Z715,Z715⟩,⟨(R u29 Z1469 29),(R Z5139 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6058,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z7347,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7435 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4463,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6260,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z181,Z3675,(R Z7698 u108 108),Z181⟩,⟨(R u88 Z1028 88),(R Z4735 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1734 u42 42),(R Z5388 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R (R Z4867 u63 63) u72 72) u127 127),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5549,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),(R Z6817 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z559,(R Z4174 u120 120),Z559,Z559⟩,⟨Z1407,(R (R Z5046 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2205,(R (R (R Z5760 u63 63) u102 102) u127 127),Z2205,Z2205⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7053 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z62 65)⟩,⟨Z926,(R Z4519 u102 102),Z926,Z926⟩,⟨(R u29 Z1510 29),Z5237,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6323 u16 16) u80 80) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R Z7726 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z4759 u72 72) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),(R (R Z5430 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,(R Z4044 u72 72),Z486,Z486⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨(R u103 Z2009 103),(R Z5599 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z585,Z4232,Z585,Z585⟩,⟨(R u60 Z1423 60),Z5076,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2240 u108 108),(R (R (R Z5859 u63 63) u120 120) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R Z7121 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R (R Z7474 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z967,(R (R Z4586 u63 63) u127 127),Z967,Z967⟩,⟨(R u29 Z1565 29),(R Z5283 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6360,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3813,(R (R Z7753 u64 64) u108 108),Z290⟩,⟨(R u88 Z1135 88),(R Z4800 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨(R Z2677 u120 120),Z6666,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z506,(R Z4087 u102 102),Z506,Z506⟩,⟨Z1354,Z4947,Z1354,Z1354⟩,⟨Z2043,(R (R Z5646 u63 63) u127 127),Z2043,Z2043⟩,⟨(R u106 Z2991 106),(R Z6883 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R u45 Z2302 45),(R Z6002 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R Z7286 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R Z7556 u64 64),Z141⟩,⟨Z1005,(R (R Z4692 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u88 Z1637 88),Z5340,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2525 49),(R Z6424 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3860,(R Z7818 u108 108),(R u103 Z342 103)⟩,⟨(R u88 Z1179 88),(R (R Z4829 u72 72) u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1848,(R (R Z5502 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2749,(R (R Z6764 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z539,Z4126,Z539,Z539⟩,⟨Z1388,Z4986,Z1388,Z1388⟩,⟨(R u106 Z2170 106),(R (R Z5707 u63 63) u127 127),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3051 u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4366 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6104,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R (R Z7398 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R Z7409 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R Z4386 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1481 29),(R Z5159 u102 102),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z158,Z3639,(R Z7596 u64 64),Z158⟩,⟨Z1017,(R (R Z4708 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u88 Z1650 88),Z5358,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R (R Z7826 u64 64) u108 108),(R Z347 u72 72)⟩,⟨(R u88 Z1184 88),(R Z4844 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1857,Z5521,Z1857,Z1857⟩,⟨Z2757,(R (R Z6782 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,⟨Z1393,(R (R Z5001 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u106 Z2182 106),(R Z5723 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3061 60),Z6987,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7441 u16 16) u80 80),Z35⟩,⟨Z894,Z4470,Z894,Z894⟩,⟨(R u93 Z1499 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3718,(R Z7712 u108 108),(R Z189 u72 72)⟩,⟨(R u88 Z1033 88),(R Z4745 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u106 Z1753 106),(R Z5408 u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2586 49),(R Z6532 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,(R Z4004 u72 72),Z455,Z455⟩,⟨(R u93 Z1281 93),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,(R Z5573 u120 120),Z1940,Z1940⟩,⟨Z2841,Z6834,Z2841,Z2841⟩⟩,⟨⟨Z564,Z4184,Z564,Z564⟩,⟨Z1412,(R (R Z5056 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2213,(R Z5802 u102 102),Z2213,Z2213⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z67 65)⟩,⟨Z933,(R Z4538 u120 120),Z933,Z933⟩,⟨(R u93 Z1531 93),Z5258,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2475,(R (R Z6332 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z255,Z3763,(R Z7734 u108 108),Z255⟩,⟨(R Z1117 u24 24),(R Z4773 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1810 103),(R Z5439 u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z495 106),Z4050,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1341,(R Z4928 u102 102),Z1341,Z1341⟩,⟨(R u103 Z2021 103),(R Z5613 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4251 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1428 60),Z5088,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2251,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2251,Z2251⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7157 u64 64) u108 108),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,(R (R Z7481 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z986,(R Z4603 u102 102),Z986,Z986⟩,⟨(R u93 Z1590 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6378,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3823,(R Z7769 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1146,(R Z4808 u72 72),Z1146,Z1146⟩,⟨Z1832,Z5471,Z1832,Z1832⟩,⟨Z2705,Z6690,Z2705,Z2705⟩⟩,⟨⟨Z518,(R Z4107 u120 120),Z518,Z518⟩,⟨Z1359,Z4961,Z1359,Z1359⟩,⟨Z2048,(R (R Z5662 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u60 Z3003 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4334 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1460,Z5122,Z1460,Z1460⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,(R (R Z7415 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R Z4419 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6190,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z164,Z3645,Z7618,Z164⟩,⟨(R u88 Z1021 88),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5364 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3876,(R Z7842 u64 64),Z366⟩,⟨(R u88 Z1228 88),(R Z4854 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1866 u108 108),(R Z5528 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2782 u120 120),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z550,Z4150,Z550,Z550⟩,⟨Z1400,(R (R Z5020 u63 63) u127 127),Z1400,Z1400⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5742 u63 63) u127 127),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u60 Z3068 60),Z6998,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R Z7445 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z905,(R Z4500 u120 120),Z905,Z905⟩,⟨(R u29 Z1503 29),(R Z5213 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3726,(R (R Z7717 u64 64) u108 108),(R Z193 u72 72)⟩,⟨(R u29 Z1051 29),(R Z4751 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1773,(R (R Z5417 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,(R Z4028 u72 72),Z471,Z471⟩,⟨(R u93 Z1293 93),(R (R Z4899 u72 72) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,(R Z5582 u120 120),Z1947,Z1947⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6841 u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4188 u63 63) u127 127),Z569,Z569⟩,⟨Z1416,Z5063,Z1416,Z1416⟩,⟨Z2231,(R Z5809 u102 102),Z2231,Z2231⟩,⟨(R Z3181 u64 64),(R (R Z7074 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R (R Z7466 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z953,(R (R Z4549 u63 63) u127 127),Z953,Z953⟩,⟨(R u93 Z1535 93),(R Z5264 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),(R (R Z6343 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z262,Z3773,(R Z7740 u64 64),Z262⟩,⟨(R u88 Z1122 88),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1820,(R Z5445 u102 102),Z1820,Z1820⟩,⟨(R u60 Z2645 60),(R Z6640 u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z499,Z4063,Z499,Z499⟩,⟨Z1346,(R (R Z4936 u63 63) u127 127),Z1346,Z1346⟩,⟨(R u103 Z2026 103),(R (R Z5621 u102 102) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z2961 60),(R Z6866 u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z605,Z4260,Z605,Z605⟩,⟨(R u60 Z1432 60),Z5096,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2261 60),Z5974,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3318,(R (R Z7191 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R (R Z7486 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z992,(R Z4616 u102 102),Z992,Z992⟩,⟨Z1606,(R Z5318 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6392,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z306,Z3830,(R Z7779 u108 108),Z306⟩,⟨Z1167,(R Z4814 u72 72),Z1167,Z1167⟩,⟨Z1836,(R Z5479 u102 102),Z1836,Z1836⟩,⟨Z2731,(R Z6712 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z525,(R (R Z4117 u63 63) u127 127),Z525,Z525⟩,⟨Z1370,Z4974,Z1370,Z1370⟩,⟨(R Z2055 u39 39),(R (R (R Z5679 u63 63) u102 102) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3041,(R (R Z6938 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z694 u16 16),Z4351,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1464 u124 124),Z5127,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2317 109),Z6036,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,(R (R Z7421 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5183 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6220,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z175,Z3656,Z7691,Z175⟩,⟨Z1025,(R (R Z4732 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5381 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6508 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3881,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4859 u72 72) u102 102),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨Z2787,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z556,(R Z4156 u102 102),Z556,Z556⟩,⟨Z1404,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1404,Z1404⟩,⟨Z2197,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7016 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7451 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z920,(R (R Z4512 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1507 29),Z5229,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2446,(R (R Z6316 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z7722 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R Z4756 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4036 u72 72) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1321,Z4906,Z1321,Z1321⟩,⟨(R u103 Z2004 103),Z5588,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2895 49),(R Z6847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R Z4218 u102 102),Z579,Z579⟩,⟨(R u60 Z1420 60),Z5071,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2237 u108 108),(R Z5853 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3206,(R (R Z7080 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u1 Z91 1)⟩,⟨Z959,(R Z4556 u102 102),Z959,Z959⟩,⟨(R u29 Z1555 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6350,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3799,(R Z7748 u108 108),Z267⟩,⟨(R u88 Z1132 88),(R Z4794 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1824,Z5454,Z1824,Z1824⟩,⟨Z2670,Z6658,Z2670,Z2670⟩⟩,⟨⟨(R u106 Z503 106),Z4078,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1351,Z4941,Z1351,Z1351⟩,⟨Z2030,(R Z5639 u120 120),Z2030,Z2030⟩,⟨(R u106 Z2982 106),(R Z6873 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4312 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1442,(R (R Z5101 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,(R (R Z7197 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7516,(R u65 Z129 65)⟩,⟨Z999,(R (R Z4689 u63 63) u127 127),Z999,Z999⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5326 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,(R Z7797 u108 108),(R Z323 u39 39)⟩,⟨(R u88 Z1175 88),(R Z4824 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1844,(R (R Z5498 u63 63) u127 127),Z1844,Z1844⟩,⟨Z2746,(R (R Z6733 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z533,Z4122,Z533,Z533⟩,⟨Z1383,Z4980,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5701 u63 63) u127 127),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6942 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4362,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),Z5142,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,Z7351,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R (R Z7436 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4466 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6268 u108 108),Z2382,Z2382⟩⟩,⟨⟨Z182,Z3677,Z7703,Z182⟩,⟨Z1029,(R Z4738 u72 72),Z1029,Z1029⟩,⟨Z1735,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1735,Z1735⟩,⟨Z2575,Z6518,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z4871 u72 72) u102 102),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5550 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6829,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z560,(R Z4175 u120 120),Z560,Z560⟩,⟨Z1408,Z5049,Z1408,Z1408⟩,⟨Z2209,(R (R Z5778 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7057,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R (R Z7455 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z927,(R Z4520 u102 102),Z927,Z927⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3759,Z7730,Z244⟩,⟨Z1091,(R Z4763 u72 72),Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5432,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,(R (R (R Z4045 u63 63) u72 72) u127 127),Z488,Z488⟩,⟨Z1329,Z4919,Z1329,Z1329⟩,⟨(R u103 Z2010 103),Z5602,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2928 113),Z6851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4240 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1424,Z5078,Z1424,Z1424⟩,⟨Z2241,(R (R Z5862 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3306,Z7122,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R (R Z7475 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z979,(R (R Z4587 u63 63) u127 127),Z979,Z979⟩,⟨(R u29 Z1567 29),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6364,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,Z7754,(R Z294 u72 72)⟩,⟨(R u88 Z1136 88),(R Z4801 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1828,(R Z5460 u120 120),Z1828,Z1828⟩,⟨(R Z2678 u124 124),Z6668,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z512,(R Z4088 u102 102),Z512,Z512⟩,⟨Z1355,(R (R Z4951 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2044,(R Z5648 u120 120),Z2044,Z2044⟩,⟨(R u106 Z2992 106),(R (R Z6886 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R Z5111 u120 120),Z1450,Z1450⟩,⟨(R u45 Z2303 45),(R Z6004 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z7296 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z146,Z3632,Z7580,Z146⟩,⟨Z1009,Z4703,Z1009,Z1009⟩,⟨(R u88 Z1641 88),Z5341,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3861,(R Z7820 u108 108),Z343⟩,⟨(R u88 Z1180 88),(R Z4833 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1850,(R Z5504 u120 120),Z1850,Z1850⟩,⟨Z2750,(R Z6772 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨(R u106 Z2171 106),(R Z5708 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3054 60),(R Z6952 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z722,(R (R Z4367 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1474 29),(R Z5148 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,(R (R Z7400 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30567 ok30567)
