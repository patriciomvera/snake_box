import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s24011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783718705078321192) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 7527091331768779194412) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 138002668650576) (lf 59928820162573) (lf 59928820162573)) (lf 140753462165712)) (node (node (lf 110512261111943) (lf 918841538447507508) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025317) (lf 8264961099116549947444) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1098953083654438920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056427)) (node (node (lf 14429642899) (lf 1144026463994478659) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 9298167937122211463254) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 9002947946860493013028) (lf 942147) (lf 942147)) (lf 3277107)) (node (node (lf 1368103) (lf 9372080982320913285148) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 1130504671606538262) (lf 13490495621) (lf 13490495621)) (lf 1908967) (lf 3260777))) (node (node (node (lf 1597587) (lf 1144006675268616232) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 7896125292435443646508) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730827) (lf 1130537662458789992) (lf 16040730827) (lf 16040730827)) (lf 139104664576181)) (node (node (lf 5167751181) (lf 918841538581725238) (lf 5167751181) (lf 5167751181)) (node (lf 93696104703966975552176150) (lf 9298077846437966217268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 7674584201973245181964) (lf 778315) (lf 778315)) (lf 14093884496544365527102)) (node (node (lf 1261056277933637652) (lf 6346436651858344083484) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980123837) (lf 1130517864806744072) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 8486322024707362447522) (lf 9297942731852075089960) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 137999715860516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429645) (lf 3195253))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 9297969756748374245422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 8559919828922833928200) (lf 14027432137) (lf 14027432137)) (lf 17114783987)) (node (node (lf 1215997189164187654) (lf 963875884313002048) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362543159) (lf 9371864823832450269238) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 1153022669206519822) (lf 8389369885) (lf 8389369885)) (lf 2105569)) (node (node (lf 990895282651824268) (lf 6641611578635998052380) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581247) (lf 1130533258238197772) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 9076734940747651481668) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 2751766537) (lf 9298023796645367906344) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 140754334040102) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 10134560903) (lf 918829992434565166) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 8265042160611307880494) (lf 16308936883) (lf 16308936883)) (node (lf 16443482309) (lf 828737104132898824) (lf 16443482309) (lf 16443482309)) (lf 17248985321)) (node (node (lf 10134659219) (lf 963880284506996808) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992488) (lf 9372081002112122585152) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600517712) (lf 1153011674626949142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 1466531) (lf 9371765730346996776988) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1130537656418992142) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1153049061244076102) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 128105521160357) (lf 7379481350381815316524) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 1130531062973005892) (lf 128106595131529) (lf 128106595131529)) (lf 17114718383) (lf 864780749122306076)))) (node (node (node (node (lf 1138821) (lf 819747502097350696) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 9371765739143089799212) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 1130534362313244752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 900812293645844612) (lf 1008913530995081268) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759972) (lf 7527136372163099492404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360342726) (lf 9076861008551869251592) (lf 135254360342726) (lf 135254360342726)) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 1135024764781297750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 138001863180315) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 9076861023945032040484) (lf 1876131) (lf 1876131)) (lf 3506485)) (node (node (lf 88859811120685952419553314) (lf 7084324435803647606824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 137998776336406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241449) (lf 3195245))) (node (node (node (lf 4630585349) (lf 810742494416699427) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 16040681671) (lf 1130537662727225452) (lf 16040681671) (lf 16040681671)) (lf 2007269)) (node (node (lf 95118293049477) (lf 1008913531129298998) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 9298167918430513791028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1153029266142167052) (lf 1810635) (lf 1810635)) (lf 1153061709118619838)) (node (node (lf 221195) (lf 7895963154052764991516) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 1130534357481406472) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 9076861034940148318264) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 1384489) (lf 7527082322370501181480) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1130538757407031332) (lf 57729259987013) (lf 57729259987013)) (lf 16980484331) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1008913530458210348) (lf 13221798021) (lf 13221798021)) (node (lf 4362461225) (lf 7896026214343152943150) (lf 4362461225) (lf 4362461225)) (node (lf 1712329) (lf 1152999579059339272) (lf 1712329) (lf 1712329)) (lf 17114783959)) (node (node (lf 1171591) (lf 1008911876090257472) (lf 1171591) (lf 1171591)) (node (lf 4362543145) (lf 7896107289032050409536) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 140747018534926) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 12751913102) (lf 7895990175650529263644) (lf 12751913102) (lf 12751913102)) (node (lf 17114325175) (lf 1130485979371716622) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 1153049061109858372) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 57727112224777) (lf 9298059825442386935848) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 138001058037816) (lf 57729796874249) (lf 57729796874249)) (lf 9298226494919463764140) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1135002774548742190) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8265060175009817395246) (lf 1482805) (lf 1482805)) (node (lf 120960373522580) (lf 882780299661443080) (lf 120960373522580) (lf 120960373522580)) (lf 140753999134952)) (node (node (lf 3556941843) (lf 1135017070347386952) (lf 3556941843) (lf 3556941843)) (node (lf 516147) (lf 9371864833728054919240) (lf 516147) (lf 516147)) (node (lf 1585320401323098192) (lf 9076861016248450646038) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 7896107269240841109532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1130494775867523092) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1153049061915164752) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 1044936279962468516) (lf 9297942734051098345516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560226109437932765320) (lf 140754334285892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248936173) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 900812295390167080) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 138004279394392) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138)) (node (node (lf 1138699) (lf 1144021519816441908) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 9371810779537410097204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 7674485122781442850828) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131228)) (node (node (lf 5972877321) (lf 1144031966183538774) (lf 5972877321) (lf 5972877321)) (node (lf 4094074909) (lf 1130481580922486792) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 8707800042780114944038) (lf 1892515) (lf 1892515)) (lf 3506487)) (node (node (lf 96218610196615) (lf 8264916056523206393896) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 1130537656955863062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638012073) (lf 3342701))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 9371954890327439704108) (lf 7449468943) (lf 7449468943)) (node (lf 114362766901390) (lf 140754334679156) (lf 114362766901390) (lf 114362766901390)) (lf 16980549813)) (node (node (lf 774704907278172292) (lf 1144021519950659638) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1153035863212032012) (lf 2056395) (lf 2056395)) (lf 17249067261)) (node (node (lf 10478164998020038606868) (lf 6641602571436743295004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 639588121155059724) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 7674737355146901635140) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 57727112241189) (lf 7084369471799921393704) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 4764803079) (lf 1144008871808360492) (lf 4764803079) (lf 4764803079)) (node (lf 368681) (lf 7379562416274619760686) (lf 368681) (lf 368681)) (node (lf 15101206729) (lf 675614716802023432) (lf 15101206729) (lf 15101206729)) (lf 16577650871)) (node (node (lf 122889) (lf 1135014321366990912) (lf 122889) (lf 122889)) (node (lf 12416639157) (lf 8265060184905422045248) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 8560036929110215540756) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 15033958556) (lf 6715425576528734748700) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 1130511268139532302) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 936857580050448454) (lf 7047274535) (lf 7047274535)) (lf 3473751)) (node (node (lf 57728185999369) (lf 9371864816135868874792) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1130537659237564472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1648378493627318318) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 1144021519413788718) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 9298122879135705120814) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184144532) (lf 891787498916200456) (lf 134155184144532) (lf 134155184144532)) (lf 140753999036600)) (node (node (lf 12147925139) (lf 963882481382768716) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 9298167929425630068808) (lf 1548467) (lf 1548467)) (node (lf 140752589652176) (lf 1153012775078117412) (lf 140752589652176) (lf 140752589652176)) (lf 3260709)) (node (node (lf 99517413499013) (lf 8265060165114212745244) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755778) (lf 1130517865612050452) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15503777959) (lf 9076861061328427384936) (lf 15503777959) (lf 15503777959)) (lf 3195235)) (node (node (lf 1044936279962452104) (lf 7379508371979579588652) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5167996939) (lf 138001997561926) (lf 5167996939) (lf 5167996939)) (lf 17248936145) (lf 1008892084880957468)))) (node (node (node (node (lf 1204363) (lf 1008898681950724136) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 7896107278036934131756) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 138005219033176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1675403390463279156)) (node (node (lf 909820592747806859) (lf 900819991971561526) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508519) (lf 9298059832039456702516) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 7231790286609372577804) (lf 778333) (lf 778333)) (lf 9335178535360133824700)) (node (node (lf 5973155861) (lf 1144037459110920259) (lf 5973155861) (lf 5973155861)) (node (lf 8389107741) (lf 1130494775062216712) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 7674728341350577111096) (lf 1990819) (lf 1990819)) (lf 3440955)) (node (node (lf 100617059360903) (lf 7084333443002902364200) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 1130504672546062372) (lf 13490512007) (lf 13490512007)) (lf 16040943787) (lf 3309935))) (node (node (node (lf 10000343173) (lf 864785690951942188) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 7379508373079091216430) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 6789032397843495747592) (lf 1712209) (lf 1712209)) (lf 69826975162455)) (node (node (lf 7527046286980775231620) (lf 918839888039215168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 9371846809433940754486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 7674584203072756809742) (lf 8389402717) (lf 8389402717)) (lf 17249067201)) (node (node (lf 12684861589) (lf 7895981168451274506268) (lf 12684861589) (lf 12684861589)) (node (lf 8523341879) (lf 1130512367516958732) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 936856480538820676) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 31338833174537) (lf 7379562412976084877352) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852101) (lf 1130533259983028262) (lf 48933703852101) (lf 48933703852101)) (lf 15906676909) (lf 3416479))) (node (node (node (lf 2617434119) (lf 864786796906020910) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 9298023799943902789678) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1153011673687425032) (lf 16309215443) (lf 16309215443)) (lf 16577896633)) (node (node (lf 663565) (lf 1144021520621748288) (lf 663565) (lf 663565)) (node (lf 106115288703145) (lf 9298122889031309770816) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 140747421188116) (lf 8523620447) (lf 8523620447)) (lf 3375385)) (node (node (lf 417827) (lf 9297969746852769595420) (lf 417827) (lf 417827)) (node (lf 12953559225) (lf 1044913185855070222) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 9076734941847163109446) (lf 7986798663) (lf 7986798663)) (lf 3391835)) (node (node (lf 101716168335497) (lf 9371954888128416448552) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 1130517868833275972) (lf 114912455614601) (lf 114912455614601)) (lf 17114718439) (lf 810733699330375708))) (node (node (node (lf 335881) (lf 878307492533633076) (lf 335881) (lf 335881)) (node (lf 99517816152213) (lf 9372080992216517935150) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 8560226073697495678984) (lf 65426915254295) (lf 65426915254295)) (lf 1040507)) (node (node (lf 810733704834072708) (lf 1008918473160097859) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 9371909871923351961676) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 7674737337554715590692) (lf 942183) (lf 942183)) (lf 3211559)) (node (node (lf 8412526040113757855906) (lf 9298122869240100470812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758963909) (lf 1130538756333289492) (lf 13758963909) (lf 13758963909)) (lf 13282128667113555558440) (lf 3342691)) (node (node (lf 11745468587) (lf 9297969755648862617644) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 1130534361642156102) (lf 1663115) (lf 1663115)) (lf 17248886993) (lf 1144000075715338268))))) (node (node (node (node (node (lf 548871) (lf 878297596123529256) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 7896026213243641315372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1044949469739221019) (lf 59928551661581) (lf 59928551661581)) (lf 140753327947984)) (node (node (lf 110512261111941) (lf 963869282075697204) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996881045) (lf 9297978767246163886132) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1107960283043397640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701)) (node (node (lf 12282159239) (lf 1144026468625399884) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 9371954913417183887446) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 9076734923155465437220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375413)) (node (node (lf 30239724216359) (lf 6420241649148895789096) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369609413) (lf 1130511268676403222) (lf 15369609413) (lf 15369609413)) (lf 15638257865) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 1144021519011135528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730823) (lf 1130538761970434152) (lf 16040730823) (lf 16040730823)) (lf 16980549861)) (node (node (lf 42334217805837) (lf 1008906378532012067) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 9371864822732938641460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 614427) (lf 7674674273965792755724) (lf 614427) (lf 614427)) (lf 115457101795695841518534718)) (node (node (lf 1261056277933637640) (lf 6641584557038233780252) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058221) (lf 137997836812296) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1153035866164822072) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 8486285992611741450374) (lf 6715425583125804515368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1130531060825522212) (lf 1646665) (lf 1646665)) (lf 68726792429613) (lf 3228021))) (node (node (node (lf 13221601413) (lf 963864889196724268) (lf 13221601413) (lf 13221601413)) (node (lf 3154485289) (lf 9371756733043346669614) (lf 3154485289) (lf 3154485289)) (node (lf 15101206733) (lf 1152998479547695112) (lf 15101206733) (lf 15101206733)) (lf 16577880279)) (node (node (lf 1171595) (lf 963875879145463872) (lf 1171595) (lf 1171595)) (node (lf 3825655849) (lf 8265105215404137693238) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 7305793436785970806798) (lf 1843421) (lf 1843421)) (lf 2105537)) (node (node (lf 1237135) (lf 6715398554930970476572) (lf 1237135) (lf 1237135)) (node (lf 17114341567) (lf 1130534357749841932) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1153035866970128452) (lf 16443547813) (lf 16443547813)) (lf 3342663)) (node (node (lf 7046766629) (lf 9371810772940340330536) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 1130511270958104632) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 11208302727) (lf 918841538044854318) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 9298059828740921819182) (lf 12282388627) (lf 12282388627)) (node (lf 14832672917) (lf 1153022668803866632) (lf 14832672917) (lf 14832672917)) (lf 17248985273)) (node (node (lf 12013723795) (lf 1008916274136809539) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 7896125307828606435400) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 1153022669743390742) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 1351717) (lf 7527136358968959959068) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1130538755930636302) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9076861042636729712710) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 128104447385737) (lf 7527055302971760164908) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1130533261996294212) (lf 128107132035209) (lf 128107132035209)) (lf 1958063) (lf 864776894858919964)))) (node (node (node (node (lf 1204357) (lf 878301994170105896) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 7379562415175108132908) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 1130537660848177232) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547)) (node (node (lf 900812293645844612) (lf 1135006070465912884) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 7896071253637961613364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211594469526) (lf 1153051256106614792) (lf 118211594469526) (lf 118211594469526)) (lf 14020088513050675216444)) (node (node (lf 1543675913) (lf 1135024762163740739) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 138004279394331) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 1153022670817132582) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 88859811084653856798556166) (lf 7379472340983537303592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1130531059885998102) (lf 1630279) (lf 1630279)) (lf 1908937) (lf 3244397))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 9298122878036193493036) (lf 4228243495) (lf 4228243495)) (node (lf 16040681615) (lf 140754334613612) (lf 16040681615) (lf 16040681615)) (lf 16443547829)) (node (node (lf 112710479093893) (lf 1135007169977540662) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418967) (lf 9371954894725486215220) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 8560181039900245147660) (lf 2056413) (lf 2056413)) (lf 1153061709118554302)) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 1130537656016338952) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 1153051259327840312) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 2751782949) (lf 8264952085320225423400) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 140754334023716) (lf 40136939708425) (lf 40136939708425)) (lf 15906726093) (lf 3277175))) (node (node (node (lf 1105927) (lf 1135001675037114412) (lf 1105927) (lf 1105927)) (node (lf 385065) (lf 8264961095818015064110) (lf 385065) (lf 385065)) (node (lf 1843409) (lf 6051198663690790535176) (lf 1843409) (lf 1843409)) (lf 17114783927)) (node (node (lf 1433743) (lf 1008913531800387648) (lf 1433743) (lf 1433743)) (node (lf 11511056563710617616424) (lf 8265042170506912530496) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810637) (lf 9076861011850404134926) (lf 1810637) (lf 1810637)) (lf 3416479)) (node (node (lf 1581213) (lf 8264925057125391384604) (lf 1581213) (lf 1581213)) (node (lf 1564847) (lf 1130493675953225742) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 9076861041537218084932) (lf 7449944167) (lf 7449944167)) (lf 3359063)) (node (node (lf 3825541129) (lf 9371846801737359360040) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745161) (lf 1130531062167699512) (lf 57730333745161) (lf 57730333745161)) (lf 1957999) (lf 3506559))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 9298077843139431333934) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184259220) (lf 8560172030501967134728) (lf 134155184259220) (lf 134155184259220)) (lf 1153056760913526968)) (node (node (lf 3557007381) (lf 1144024264971190339) (lf 3557007381) (lf 3557007381)) (node (lf 516123) (lf 8265105225299742343240) (lf 516123) (lf 516123)) (node (lf 15101305041) (lf 1153055655092715542) (lf 15101305041) (lf 15101305041)) (lf 3522845)) (node (node (lf 88255274414891845003001860) (lf 8265042150715703230492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1130504671472320532) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8781713142954398154832) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 1044928033423917192) (lf 9371729710346070769708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 936857579513495579) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960209) (lf 918820090991370268)))) (node (node (node (node (lf 1204359) (lf 900827139132686376) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 9298023798844391161900) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 138004547862616) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 80396297311661228071944203) (lf 864791188308672547) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1499191) (lf 7527172400960118521908) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1152999579327774732) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345131196)) (node (node (lf 5973155863) (lf 1135030259721961539) (lf 5973155863) (lf 5973155863)) (node (lf 8389107765) (lf 1130484879457419272) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 140748629147686) (lf 1925315) (lf 1925315)) (lf 3277113)) (node (node (lf 127005338443943) (lf 9371720700947792756776) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 1130538756467507222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449976939) (lf 3162479))) (node (node (node (lf 4630683653) (lf 878301994438541356) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 9372080991117006307372) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844003982) (lf 140754334695542) (lf 130855844003982) (lf 130855844003982)) (lf 2023543)) (node (node (lf 918820095354028164) (lf 900825489529700416) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453719142602) (lf 140746884317196) (lf 137453719142602) (lf 137453719142602)) (lf 2105599)) (node (node (lf 10478164998020038606860) (lf 6715389547731715719196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1130493675819008012) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 891820484265033796) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 3825541159) (lf 7379517376979811090472) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745223) (lf 1130517866820010022) (lf 57730333745223) (lf 57730333745223)) (lf 130307900154029) (lf 3219847))) (node (node (node (lf 1543626759) (lf 1144021519279570988) (lf 1543626759) (lf 1543626759)) (node (lf 532525) (lf 7527136368864564609070) (lf 532525) (lf 532525)) (node (lf 1761491) (lf 1153003977105915912) (lf 1761491) (lf 1761491)) (lf 9372058511608756486326)) (node (node (lf 663567) (lf 1144019866924613667) (lf 663567) (lf 663567)) (node (lf 106115288719529) (lf 9298077853035035983936) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832738461) (lf 1153022669609173012) (lf 14832738461) (lf 14832738461)) (lf 3522827)) (node (node (lf 303139) (lf 7084360458003596869660) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 1130512367651176462) (lf 4362592313) (lf 4362592313)) (node (lf 7986864231) (lf 8560226107782356140102) (lf 7986864231) (lf 7986864231)) (lf 3490135)) (node (node (lf 101716168335525) (lf 8265105207707556298792) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 1130538758749208632) (lf 114912455614661) (lf 114912455614661)) (lf 17114718443) (lf 774708756574732316))) (node (node (node (lf 7305658333200028598407) (lf 819754092724666420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93089501971846011145191444) (lf 9371909855430677545006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 8560181037701221892104) (lf 1761367) (lf 1761367)) (lf 140753864818872)) (node (node (lf 99516339626117) (lf 963882476215304259) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 9371954905720602493000) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 7674674287159932289060) (lf 843877) (lf 843877)) (lf 3309861)) (node (node (lf 125906229502117) (lf 9298077833243826683932) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 137998642118676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 9076870070726705397868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3228003)) (node (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1044943972181000219) (lf 1679563) (lf 1679563)) (lf 17248919785) (lf 1008913529384468508)))) (node (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 8265042159511796252716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 17181925464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549875)) (node (node (lf 1155085) (lf 900819985864613942) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 9371846808334429126708) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 8559955859918876213260) (lf 761939) (lf 761939)) (lf 14093884496544902529118)) (node (node (lf 5973155849) (lf 1144037463741677664) (lf 5973155849) (lf 5973155849)) (node (lf 12953559221) (lf 1130504670667014152) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1153029269094957112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 127005875364007) (lf 7379481348182792060968) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1130511269615927332) (lf 127008023060679) (lf 127008023060679)) (lf 9224444023324234301610) (lf 3342703))) (node (node (node (lf 11074084997) (lf 878307491996762156) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 7527082325669036064814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 7231754255613330292744) (lf 5436448841) (lf 5436448841)) (lf 69826975162423)) (node (node (lf 918828892453707908) (lf 918839882200670272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 7896125297933001785398) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 7674593210272011567118) (lf 6510321693) (lf 6510321693)) (lf 2105597)) (node (node (lf 14832345237) (lf 8264916049926136627228) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 1130517865075179532) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413)) (lf 3162439)) (node (node (lf 57728185999399) (lf 7527136365566029725736) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (lf 16980484301) (lf 3441021))) (node (node (node (lf 4764917767) (lf 878307492130979886) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 9371810776238875213870) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 747672310840082440) (lf 14430134419) (lf 14430134419)) (lf 17249001705)) (node (node (lf 663561) (lf 918844280247222339) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 9371909865326282195008) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 9076861015148939018260) (lf 8523604055) (lf 8523604055)) (lf 3408153)) (node (node (lf 1351843) (lf 7527091322972686172188) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 1130531059349127182) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 1153035867104346182) (lf 7986798631) (lf 7986798631)) (lf 3490139)) (node (node (lf 128105521160359) (lf 6641611587432091074604) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 107758045659163) (lf 128106595147913) (lf 128106595147913)) (lf 1958119) (lf 878300893853155356))) (node (node (node (lf 598025) (lf 900818886352986164) (lf 598025) (lf 598025)) (node (lf 134702322573477) (lf 7084369478396991160372) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 8707800026287440527368) (lf 65426780905495) (lf 65426780905495)) (lf 2072827)) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 9298167931624653324364) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 936838888352776228) (lf 843843) (lf 843843)) (lf 3260711)) (node (node (lf 8412490009117514285188) (lf 9371909845535072895004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 140754333892628) (lf 125907840344261) (lf 125907840344261)) (lf 13282128667113555558440) (lf 3178857)) (node (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (lf 140753462198504) (lf 1144021518205829148))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810740302842593320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1130531063778312272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1990771)) (node (node (lf 92368171745412) (lf 1008905283517022260) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 140746615881736) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109)) (node (node (lf 14429642887) (lf 1008923975214694486) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1153035864822644772) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 56628540203047) (lf 6641602578033813061672) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 1130512368188047382) (lf 13758931077) (lf 13758931077)) (lf 15638257833) (lf 3342697))) (node (node (node (lf 1089541) (lf 783720896249823267) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 9298077842039919706156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027382927) (lf 140754334580840) (lf 14027382927) (lf 14027382927)) (lf 2072821)) (node (node (lf 95118293049483) (lf 1008906383028650038) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 8265105214304626065460) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1153022669072302092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153061709118619886)) (node (node (lf 1261056277933621256) (lf 6715371533333206204444) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12685058205) (lf 1130531058946473992) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 140749837107256) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 8486322021408760414342) (lf 7084360464600666636328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 1130533259848810532) (lf 44535120453701) (lf 44535120453701)) (lf 68726792233005) (lf 3277173))) (node (node (node (lf 11074183301) (lf 1008900885470511148) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 7084369475098456277038) (lf 4362461229) (lf 4362461229)) (node (lf 1712333) (lf 6789041405042750504968) (lf 1712333) (lf 1712333)) (lf 16577880247)) (node (node (lf 11745222795) (lf 963877535526600768) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 9298167919530025418806) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1153029266276384782) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 1564823) (lf 7084333436405832597532) (lf 1564823) (lf 1564823)) (node (lf 12819292335) (lf 140754333827084) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1044942872669519940) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 31338833158153) (lf 7896107275837910876200) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 1130512370469748792) (lf 57730333810761) (lf 57730333810761)) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1008901980485607470) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 9371846805035894243374) (lf 16308953267) (lf 16308953267)) (node (lf 16443285653) (lf 7305793433487435923464) (lf 16443285653) (lf 16443285653)) (lf 16443580601)) (node (node (lf 945853788350218387) (lf 1008916280780783688) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499739) (lf 8265060189303468556360) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 1098960780235833366) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 140754333843470) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044949469739286608) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 128105521160329) (lf 7895990184446622285868) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747652) (lf 1130534361507938372) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114718383) (lf 878307490923020316)))) (node (node (node (node (lf 1335429) (lf 864783498371137576) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 7527136367765052981292) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 1130538760359821392) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275)) (node (node (lf 109962438189190) (lf 1135014320561684532) (lf 109962438189190) (lf 109962438189190)) (node (lf 9002839869819446395028) (lf 8265006135112823734324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254360342678) (lf 1153052355618258952) (lf 135254360342678) (lf 135254360342678)) (lf 14020088513050138345532)) (node (node (lf 5972877333) (lf 1135024766928781398) (lf 5972877333) (lf 5972877333)) (node (lf 8389140541) (lf 17181925403) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 7674728331454972461094) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 88859811120682653817520134) (lf 7527046293573482151976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 1130533258909286422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1908905) (lf 3260781))) (node (node (node (lf 2483134469) (lf 810742495423397932) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 9371909854331165917228) (lf 3154436111) (lf 3154436111)) (node (lf 16040648847) (lf 1130537662861443182) (lf 16040648847) (lf 16040648847)) (lf 2007221)) (node (node (lf 112711552835717) (lf 1135014320695902262) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 7379562420672666271798) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1153030365653811212) (lf 1728715) (lf 1728715)) (lf 1148555360443678910)) (node (node (lf 10478020865789331144716) (lf 9371702679952213475356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 1130538755527983112) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 1153052358839484472) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 31338833174565) (lf 9297969753449839362088) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 1130504672680280102) (lf 48933703852103) (lf 48933703852103)) (lf 15906726061) (lf 3342711))) (node (node (node (lf 1006706695) (lf 1135014320024813612) (lf 1006706695) (lf 1006706695)) (node (lf 532527) (lf 9297978763947629002798) (lf 532527) (lf 532527)) (node (lf 14027432137) (lf 6124985639985762959368) (lf 14027432137) (lf 14027432137)) (lf 16577781975)) (node (node (lf 1006739465) (lf 1135012670153392192) (lf 1006739465) (lf 1006739465)) (node (lf 106115288719541) (lf 9371846814931498893376) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072797) (lf 675621313871790100) (lf 2072797) (lf 2072797)) (lf 3449251)) (node (node (lf 1843357) (lf 9297942725255005323292) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 1130494775464869902) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 1153051260133146692) (lf 7986815079) (lf 7986815079)) (lf 3408215)) (node (node (lf 7046897705) (lf 8265060171711282511912) (lf 7046897705) (lf 7046897705)) (node (lf 99135164195684672269221896) (lf 1130533261190987832) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826438324271) (lf 3539327))) (node (node (node (lf 11208417415) (lf 1144009973803499566) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 9371864819434403758126) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154513055892) (lf 1153029265873731592) (lf 134154513055892) (lf 134154513055892)) (lf 140753999134904)) (node (node (lf 99516339626131) (lf 1144024269602144328) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007679) (lf 9298122893429356281928) (lf 1007679) (lf 1007679)) (node (lf 17248821469) (lf 7674593222366639472676) (lf 17248821469) (lf 17248821469)) (lf 3178789)) (node (node (lf 99517413531813) (lf 9371846795140289593372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1130511268542185492) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 9076861048134287851600) (lf 16577781959) (lf 16577781959)) (lf 3539297)) (node (node (lf 8560118005452542083208) (lf 6715425585324827770924) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249747592) (lf 1130517868967493702) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17248936169) (lf 918841536836894748)))) (node (node (node (node (lf 1335431) (lf 918841537642201128) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 9371810775139363586092) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 138004682096728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329415221)) (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 7896107282434980642868) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 6051198665889813790732) (lf 5973401673) (lf 5973401673)) (lf 9445872513900345000124)) (node (node (lf 3825377289) (lf 1135030264486920288) (lf 3825377289) (lf 3825377289)) (node (lf 4094009373) (lf 1130485978969063432) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1153049059096592422) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 100616656707719) (lf 6641611585233067819048) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430052551) (lf 140754333909014) (lf 14430052551) (lf 14430052551)) (lf 16040960235) (lf 3211631))) (node (node (node (lf 4630814725) (lf 864785690750451747) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 6715425586424339398702) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855843971214) (lf 5239505895649074839560) (lf 130855843971214) (lf 130855843971214)) (lf 69826975260759)) (node (node (lf 918828891447050372) (lf 900825483422752832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 9371810780636921724982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 9076861010750892507148) (lf 1810525) (lf 1810525)) (lf 17249067201)) (node (node (lf 85837127663780156267462668) (lf 7379472334386467536924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 8560181070686570725444) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 2751782921) (lf 7896026211044618059816) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964745) (lf 137999850078246) (lf 48933166964745) (lf 48933166964745)) (lf 16980484325) (lf 3375485))) (node (node (node (lf 2617368583) (lf 810743593928343587) (lf 2617368583) (lf 2617368583)) (node (lf 532521) (lf 7896071250339426730030) (lf 532521) (lf 532521)) (node (lf 1990867) (lf 7674584199774221926408) (lf 1990867) (lf 1990867)) (lf 17249001717)) (node (node (lf 106505) (lf 1144019869408149568) (lf 106505) (lf 106505)) (node (lf 12953526455) (lf 9371864829330008408128) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 1153029266679037972) (lf 16980353181) (lf 16980353181)) (lf 3162383)) (node (node (lf 319523) (lf 7527082315773431414812) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 1130517865209397262) (lf 4362575929) (lf 4362575929)) (node (lf 7449927751) (lf 8707800060372300988486) (lf 7449927751) (lf 7449927751)) (lf 3539287)) (node (node (lf 92919941079177) (lf 9371909852132142661672) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 140754334187576) (lf 128106595147973) (lf 128106595147973)) (lf 1958123) (lf 878296495806578716))) (node (node (node (lf 1122313) (lf 878301994975412276) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 9298167915131978907694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1153030365385375752) (lf 65426915254343) (lf 65426915254343)) (lf 2056315)) (node (node (lf 10537312389) (lf 963882483530252364) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 9372081006510169096264) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 1153022670682914852) (lf 827459) (lf 827459)) (lf 3326245)) (node (node (lf 125905692565637) (lf 9371864809538799108124) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 1130531059751780372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 9076897092324469669996) (lf 1908841) (lf 1908841)) (lf 3260771)) (node (node (lf 3154485291) (lf 7896017206044386557996) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1130531063107223622) (lf 13758980235) (lf 13758980235)) (lf 15906709713) (lf 1134992876326379548)))) (node (node (node (node (lf 1597579) (lf 1134999476013858856) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674276) (lf 9298059827641410191404) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1130533264412213352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007283)) (node (node (lf 3020136461) (lf 918834384642424867) (lf 3020136461) (lf 3020136461)) (node (lf 93694038668630720082395158) (lf 7896125296833490157620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 9002677717688710758412) (lf 1007709) (lf 1007709)) (lf 14093884496544902529086)) (node (node (lf 1261038683465875464) (lf 1144052852273938499) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559213) (lf 1130511267736879112) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 7674737348549831868472) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 127005338427527) (lf 7895990182247599030312) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909063) (lf 1130512369127571492) (lf 15503909063) (lf 15503909063)) (lf 1941613) (lf 3482023))) (node (node (node (lf 13221568645) (lf 900827139401121836) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 7896017207143898185774) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 7305541231908302716936) (lf 6510223437) (lf 6510223437)) (lf 69826975031351)) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 8265060179407863906358) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 1153012773601722382) (lf 8389369933) (lf 8389369933)) (lf 17249050817)) (node (node (lf 14832345229) (lf 9297933718055750565916) (lf 14832345229) (lf 14832345229)) (node (lf 12953575607) (lf 137998105247756) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 57727112241161) (lf 7896071247040891846696) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 1130537658029604902) (lf 44535120437257) (lf 44535120437257)) (lf 16980484269) (lf 3473789))) (node (node (node (lf 4765048839) (lf 900815587817930787) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 7527172397661583638574) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 1153012773199069192) (lf 16443400389) (lf 16443400389)) (lf 17249001657)) (node (node (lf 1225023080049508360) (lf 918844288233209928) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 7674584207470803320854) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 1368227) (lf 8264961085922410414108) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1130533258372415502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1044943972181147718) (lf 6912794663) (lf 6912794663)) (lf 3539291)) (node (node (lf 128104447402121) (lf 6715398563727063498796) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 107760394633284) (lf 128107132035269) (lf 128107132035269)) (lf 16040911023) (lf 819740898585133084))) (node (node (node (lf 4899282953) (lf 918833285130780707) (lf 4899282953) (lf 4899282953)) (node (lf 134702322573461) (lf 7379517383576880857140) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 1153035862943596552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089211)) (node (node (lf 5838921751) (lf 1135019264605519939) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 9371954907919625748556) (lf 1466539) (lf 1466539)) (node (lf 942187) (lf 8560226089090658467876) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 8412526037914533249156) (lf 9298167905236374257692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 1130493676490096662) (lf 112713432342661) (lf 112713432342661)) (lf 1621353597059530792) (lf 3211625)) (node (node (lf 15772000427) (lf 7084369473998944649260) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1130538759688732742) (lf 59928820162629) (lf 59928820162629)) (lf 130857723298000) (lf 774711505823563816))))) (node (node (node (node (node (lf 1106053) (lf 878300894658461736) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 9297978762848117375020) (lf 3020251173) (lf 3020251173)) (node (lf 100344237589254090412032012) (lf 1130533262801600592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913395)) (node (node (lf 109960357789828) (lf 1008905279020490804) (lf 109960357789828) (lf 109960357789828)) (node (lf 6936804533563976614036) (lf 7379562419573154644020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1153049057083326472) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347548)) (node (node (lf 14429905047) (lf 1008923970718318659) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 9372081019704308629600) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1153049058962374692) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 88858040197222780681601030) (lf 6715389554328785485864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 1130517865746268182) (lf 15369543813) (lf 15369543813)) (lf 1908965) (lf 3178861))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 16040730767) (lf 1130534364192292972) (lf 16040730767) (lf 16040730767)) (lf 16980549813)) (node (node (lf 112710479093899) (lf 1008906378532118582) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 9298122882434240004148) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 7305793435686459179020) (lf 1810643) (lf 1810643)) (lf 9445881521099734106302)) (node (node (lf 237595) (lf 7527028272577902870556) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 1130533257969762312) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 1153049060304551992) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 8486322024707295297670) (lf 7379508369780556333096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130537657895387172) (lf 48933166964805) (lf 48933166964805)) (lf 13429720636300764741676) (lf 3162487))) (node (node (node (lf 13221666949) (lf 1008900880973979692) (lf 13221666949) (lf 13221666949)) (node (lf 385069) (lf 7379517380278345973806) (lf 385069) (lf 385069)) (node (lf 15101206729) (lf 7674485120582419595272) (lf 15101206729) (lf 15101206729)) (lf 17114783975)) (node (node (lf 11745222791) (lf 1008911880586788928) (lf 11745222791) (lf 11745222791)) (node (lf 3825639465) (lf 9371954895824997842998) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 1153035863346249742) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 1564815) (lf 7527055294175667142684) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 1130484879860072462) (lf 1564855) (lf 1564855)) (node (lf 9003074085041038983332) (lf 140750642413636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391821)) (node (node (lf 57728185999397) (lf 8265042157312772997160) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 1130517868027969592) (lf 48933703852041) (lf 48933703852041)) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 10134610055) (lf 1008913530592428078) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 7896125293534955274286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184259268) (lf 7674728314962298044424) (lf 134155184259268) (lf 134155184259268)) (lf 17248886969)) (node (node (lf 1220629) (lf 1135017065582231619) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 9298077857433082495048) (lf 1007677) (lf 1007677)) (node (lf 1585320401457315920) (lf 140747555405846) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693)) (node (node (lf 88255274414894044227608610) (lf 9371810766343270563868) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 1130493676355878932) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 140751447720016) (lf 16577847527) (lf 16577847527)) (lf 3473761)) (node (node (lf 828755251310133384) (lf 8264925065921484406828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936859236700815496) (lf 1130537660042870852) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040960233) (lf 900805692213452828)))) (node (node (node (node (lf 1597573) (lf 878307491728326696) (lf 1597573) (lf 1597573)) (node (lf 7315234829) (lf 7896071249239915102252) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 140754334384208) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243)) (node (node (lf 109962438189188) (lf 1144013269854871604) (lf 109962438189188) (lf 109962438189188)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254360244374) (lf 1153055654153191432) (lf 135254360244374) (lf 135254360244374)) (lf 114852565098911132447113276)) (node (node (lf 3825393673) (lf 1144031961552699459) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 1130480481410842632) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 1153029267886997542) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 100617059377319) (lf 7895981175048344272936) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 1130534358420930582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638012073) (lf 3309933))) (node (node (node (lf 4630618117) (lf 878300894926897196) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 9298167914032467279916) (lf 7449468967) (lf 7449468967)) (node (lf 130855844004038) (lf 140754334629998) (lf 130855844004038) (lf 130855844004038)) (lf 139104664461493)) (node (node (lf 112711552966797) (lf 1144014369366499382) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 7527136373262611120182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 8707800028486463782924) (lf 2056403) (lf 2056403)) (lf 17249067261)) (node (node (lf 10478164980977407000588) (lf 6420241642551826022428) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 140754333794312) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1153055657374416952) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 22542605918217) (lf 9371756729744811786280) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 1130511269750145062) (lf 57729796874311) (lf 57729796874311)) (lf 139104127639757) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1144008874291871788) (lf 2617319431) (lf 2617319431)) (node (lf 4362444841) (lf 9371765740242601426990) (lf 4362444841) (lf 4362444841)) (node (lf 15101206733) (lf 1153002877594271752) (lf 15101206733) (lf 15101206733)) (lf 16577781943)) (node (node (lf 122893) (lf 1135012667535679552) (lf 122893) (lf 122893)) (node (lf 101717107974313) (lf 7896125303430559924288) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810589) (lf 7674584206371291693076) (lf 1810589) (lf 1810589)) (lf 3514795)) (node (node (lf 1843393) (lf 9371729701549977747484) (lf 1843393) (lf 1843393)) (node (lf 2089151) (lf 1130504671069667342) (lf 2089151) (lf 2089151)) (node (lf 7047274567) (lf 1153052359644790852) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 7046766601) (lf 9298077839840896450600) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485877768) (lf 1130534360702631992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826438291503) (lf 756694358065217564))) (node (node (node (lf 13355901063) (lf 1144009971319988270) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 8265105211006091182126) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269451923604) (lf 7674737322161552801800) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 135256306679992)) (node (node (lf 10537312403) (lf 963882476215304227) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558540946620442) (lf 9371909869724328706120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821457) (lf 747687704002871332) (lf 17248821457) (lf 17248821457)) (lf 3195173)) (node (node (lf 95119098552453) (lf 7896125283639350624284) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1130512368053829652) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1108015258624950360) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 1044936279962468488) (lf 7084360466799689891884) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249731208) (lf 108857557303323) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040927441) (lf 963856087936163868)))) (node (node (node (node (lf 1597575) (lf 1008898686447255592) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 138005084799064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329300533)) (node (node (lf 11476787339) (lf 864791188510081078) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 8265042163909842763828) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 6789068428839538032652) (lf 6510288969) (lf 6510288969)) (lf 9445872513899808129212)) (node (node (lf 5972860937) (lf 1144037461594194016) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 1130493675550572552) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 9076861025044543668262) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 127005875314855) (lf 6715398561528040243240) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 1130494776941264932) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 3285391))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 7084360467899201519662) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 5460866824533992112136) (lf 130855441318030) (lf 130855441318030)) (lf 69826975260727)) (node (node (lf 918828892453707914) (lf 900827140743299136) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1153051256375050252) (lf 6510321741) (lf 6510321741)) (lf 17249067233)) (node (node (lf 10537312397) (lf 7527046286976412385308) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 1130504670935449612) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 1153030369411907652) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 7046766631) (lf 8264961092519480180776) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (lf 15906676941) (lf 3391869))) (node (node (node (lf 4764852231) (lf 878300895061114926) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 8265006131814288850990) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 738665111585325064) (lf 1728659) (lf 1728659)) (lf 16577896681)) (node (node (lf 5435924489) (lf 1144019866924638272) (lf 5435924489) (lf 5435924489)) (node (lf 12416639145) (lf 8265105220901695832128) (lf 12416639145) (lf 12416639145)) (node (lf 6510338135) (lf 1153030366190682132) (lf 6510338135) (lf 6510338135)) (lf 3457297)) (node (node (lf 352291) (lf 8264952078723155656732) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 137998239465486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 9002947965552190685254) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 128104447402149) (lf 9298167911833444024360) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (lf 16040943791) (lf 878297595318222876))) (node (node (node (lf 73733) (lf 864790095440904244) (lf 73733) (lf 73733)) (node (lf 93091568025198314593337364) (lf 9371954891426951331886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 936823495189987336) (lf 48934106488855) (lf 48934106488855)) (lf 1024123)) (node (node (lf 12147990677) (lf 1008918477656555596) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 9298122895628379537484) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 7674728330355460833316) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 6641602578041397330052) (lf 8265105201110486532124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512599404548) (lf 1130537656821645332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621353597059760168) (lf 1153056760375722092) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3309923)) (node (node (lf 3154468875) (lf 8264952087519248678956) (lf 3154468875) (lf 3154468875)) (node (lf 1925323) (lf 1130533262130511942) (lf 1925323) (lf 1925323)) (lf 17248919761) (lf 1135014318951071772)))) (node (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 9371846803936382615596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415751) (lf 1130534363923857512) (lf 14027415751) (lf 14027415751)) (lf 16443662517)) (node (node (lf 5167620109) (lf 918834384642531382) (lf 5167620109) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 8265060178308352278580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 1153002877862707212) (lf 761883) (lf 761883)) (lf 14093884496544902398014)) (node (node (lf 1261056275651919880) (lf 1144052856904466556) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1153030368606601272) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 6715398561535624495238) (lf 8264925063722461151272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 1130517866685792292) (lf 14430036103) (lf 14430036103)) (lf 68726792478797) (lf 3178869))) (node (node (node (lf 10000375941) (lf 918828887084204067) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 8264952088618760306734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 7674476113383164837896) (lf 6510223433) (lf 6510223433)) (lf 13798700558169410289718)) (node (node (lf 3154239499) (lf 963875879145439267) (lf 3154239499) (lf 3154239499)) (node (lf 3825655861) (lf 9298077847537477845046) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 7674674275065304383502) (lf 6241755165) (lf 6241755165)) (lf 17249050817)) (node (node (lf 121506572181645) (lf 9371720694350722990108) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 9002947964452679057476) (lf 15906676901) (lf 15906676901)) (lf 3260743)) (node (node (lf 3825541157) (lf 8265006128515753967656) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745221) (lf 1130538757541249062) (lf 57730333745221) (lf 57730333745221)) (lf 15906480301) (lf 3506557))) (node (node (node (lf 9597689991) (lf 900827139535339566) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 7896107279136445759534) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 7674674271766769500168) (lf 14161584277) (lf 14161584277)) (lf 16577798329)) (node (node (lf 3422724115) (lf 963880277192015939) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 738672808166719510) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490073)) (node (node (lf 1400995) (lf 9297978754052024352796) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 140750776631366) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 101716168319113) (lf 7084333445201925619756) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 138001863344196) (lf 114912455598217) (lf 114912455598217)) (lf 2089199) (lf 878301993364799516))) (node (node (node (lf 4899282953) (lf 918833285130903604) (lf 4899282953) (lf 4899282953)) (node (lf 101716973625493) (lf 7527091336166825705524) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1044909887320686600) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2056435)) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 9372081008709192351820) (lf 2056371) (lf 2056371)) (node (lf 876611) (lf 8781587017975575740452) (lf 876611) (lf 876611)) (lf 3326247)) (node (node (lf 8412526040113556504708) (lf 9371954881531346681884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 1130494776001740822) (lf 15369576645) (lf 15369576645)) (lf 1621353596925313064) (lf 3228009)) (node (node (lf 11745452171) (lf 7379517379178834346028) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 140754334302278) (lf 44535388872717) (lf 44535388872717)) (lf 140753462198480) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p24011 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c3bc4ddf86d201bc24383a088e333cc2388e4900ca33ec08c8ead0072333a3d6c0470712118c75c473f89b2377a238ccfd19f20d843d6804b08e23154030806319ba33b42ae8e6119e6197c3328cfb1a06340423b829b0e7d39862388c551cc233ea39fc6070c7e1cfc3d5447199f211c41da8cfa9cc31eb4030811319b91e263d987888f5b33e423883a319fa3acc67c847119f60e9c67b8cfd07460ed462a8cf31d6e33b402e855d0366398468184750532383437f871f0f5a18fc3038e789cc3398467e4eb987e612ca75bc03d03ba022a75ac52d0c313ace67d83b5074e315467b81e51d6300f4045473f8f2e1cfc1c94eaf841e14a42018e829d5b11c4755c3a3010d3aa601c808a9d4f17443cdc6ff0e3e1e6a752c0cf1d1a3282751c03d010d1c563e2871505dd1076265841c9cdf162428d447199fa11c47368cf31c9201847374e9f83520232724ccf31c92315274dc2971cd139ce67d8e9f010d11c67398c5519fa11c47368e9a9d4305746d54e9b87b633ec74d8e9d8072021a74dce9d19e53a566798e6f9d363372253c03908d911c67398c5519fa39b46798e6f0b223a52236c46d094e11c2737ccf919e633ec7518ced1d4233cc67d81a91cde3a1e02e8e869d4733ec0ee8ea181163a7e01c8e9d8232333a732c05d1cca383274dc11319f53a6618e821a9d2704347494e9783ca023274accfb02323a4e6678e9180720212747c03701093a3601b80869d170a5c0c64e89895a1222209c3670086104a743ce631cae3832742c3f3086538360aa8e0c9d07164c2d34e81826e02ca72bce570e81104e20983888823104420584b29ccb399437f4e7f86be0dd273ec555071d39ee09b803f0165392e72586fe8c83190428d4e739ce633f23b8c7b30ee2140a0d2c15d03491e9e31f879f0f621e9a739ccfb023639ca73ccd010cc23412706c55b1c1939de15381a49ceb11cc14981089ce739b46794e7186be00a41ba4e6f9cc2340a736c6671a0939ae0148e4c9cd305542ae818c9bb715946ed4e67828632e2732c71f0e86382a731c3610ab211d41c84e618cb6341272fc18b1c7f38fc37f4e5d81fa0e4272dc13702a139666d6873c9c871ecc7214e578ebe1bf272ace510af5394e1c78e519bf21dea727c22f031539361af852d06e9392e38f8743071d392608d8cfa9c8f114c24646098c12150428d4e45885a33fa721c73106e9390601f81371c290a4614d82909c7f1c7c3c285769c7b156423d8390856f018404542b5856a0bdc15b4e3b806e388a6f7c1531bdd0a460aa82909c7300ec032808a8523154402c818c851b0a44178828c9c6f0e542444dab80e236aa352c5df0d4936ce1a68db29c6b0c34183830913f10d2632583489c670fcc2184e3181c203e2717c54f0af538b62a2817e88bf117c2594e2b812a02c2714c0a1195d389e1a282ae82d3054c016821102d1389607b828a9c47025405a4e2181c202540114e1f82ba069e2b781a69c3b1f3438ec2ef0e5a1c7270dc29f1c331f24387c7af0e1d385e10e822503f602ca70ac0950165384e22a86109c231cf43d0c7b30f41383e0af81fb0045383614c818c9c1715741c7c361071d38261b0805d0721381e37887a58f2e1e92702c15d0ad6146a701c5791c03062c6ffc72b0ef537f61e483af163d2dde5e8826b16ed1ede28d867f0c1a12ca365c7b70d961d8c271437386be0dca6fdc361071937e63d8873a9bef054c0b446898cee1a226fac061010d1a1e33b86868c1719fc3054df386be148c1dd83729be31174259460b8c1612ca6f7c26b0a4a00c40b54ded8a460efc2bd40bb8c621a5205bc34f0d55002605b8009017537ae2658379082d37a62c5844d0c05379e18b85a50d1937963b4876b0e51378e33d84cd0c4a1a6234bc4d10d2d378633d86950d2e182429d851a811f056c01d85430502077c0be408d811e001c0464ddf89ca1a846eec7c30ec11b763d786dc8d5b0d343564ddb82ba0a940ed81a49b8b152c2be46a78a4a05a21a4c3490d4d000e00180011b89376613283029baf18b43374dd584ba0ac26e9c7b10ef5374607081088d5b19f43564dcf86ce056c02480229b9b114c2594dcb899612ca3c9c7b10f2537265af84b29b8f1bbc3be47378a8a01241c446f58ebe1cda377c7b30ddd1b2636486f49b8b148c2bd8dc39b3a0dd26e0c425084608fa6dfc56f034936f60ae81a69b77032c11f4db981ea03bc0114db7819607e411f4db5899611a26d9c67d0bca1aaa3d4c15d0ae2069a3c5c7a90f1536c62dd85bf145d36be33d86969b5b1ecc3984dab8ae206923a5c7c50e9536a637187628ea735f43b1474f8ed61d4a366c6cd0e9d369e3a9876b0e211bce39b875f0de5369618e8d909b471c1c3d786e48d4f19f43534da18006000429183731b3f15ec6cec7310f661df26cdc7070f5e1eea6ccc1f90475365e36787be9b2b1f0c3da4d9382be05841814d9183f208823b7c6770edd360e6c183569b1f1c8c371c7b90dc536360b6832304351c163dc87049b170dac1b684b29b1309746c3c1f906460c0a6c2c127098204c26c1cd7d0e451dbe260868a8e571ec437b46d18da21caa362c6c50ede140a6c0c0e1004535fe229846a9afb1ee43db47c38f8a1f0a6bdc323043935e63e187c50e411b3e36786e889d3049c25d830b0261139e274849909cd) (ReplayFast.packedGroup 6 0x10d267bc1e9011900ce0198e4c99e7097c0724ced83ba018c0444ccf9cb20e422bfc469095a105a2bec3f3082d13ce2bf84f30af932e6032876e99430fd404c4c55973a12ca3e2cd9d0f551ee66ff87aa8f671eac29180330efa1ec66d68e7e8f5f0fe421947ad80aa08b42a8818a8f57148c2bc47a98daa395c37f479d87fe37ca3cbc7770da91e0629e83888ef312b421847778e863b540c547758ad6068a3b9c57107411dbe2b183a08ed712a4218476986ce1eb23afc03f1cb91d762a88e0281830d9c060475b876639b2304c3670c111a9e02e8e9a82a7054c35347598cee379a05dc67b017504c609381308d1f19dc347416782a6059a0b5c15302d504ce0938132826b049c09a412d824e04b2097c127025d0dc61af837086ef0d7c1bb418782aa061a1c8c3610721062e0aa818a831305540c4469d8cf21a72351c6790d451a7e33c869e8d3719e434d468b8cee1a2a1c9c36107251a3633b868c8d4319e4350472d877e39e2049c72d01251bae39686ea8e2f1dac38b471f8ed61da236fc76b0dbd001638f80048e831d7c3a047498f3a1d223a2c79d0e891b5e3ce86d68e0f1ebc38347018f721c02363c7b90d8d1d1e3dc87468e331f1438c470b8f8a1c2a12dc79704b51d5e3cb87aa8a071de428147378eee140a398c7750a051c6e3b98502894b1d7425247198eae129238bc75b09491c063ac84a485df1c6c17746d38e320bba363c71705dd096e380825a81271b4c04940058d8e0012389c0571cf91bfe02e8e688def056c716452b8cfe384a0b4c52b02d11a9633e86a48dab017470546978cf61a5a355c1c71bdd184633f86108407057c10146a98cfa1aa234cc67d0d55068e0ae81a2834305740d0417f82b605fa0bec15b02f905e60ad817882f7056c0bd419f82ba067a2cdc6810b351a5633d86948d2719ec34946918cf61a421d0c3690741099e0b0826682ef056c0bb44718cf61a6222ec3190edd0e261b38388871b01b46df43758ada377a165c06d1bb502de33e80b6844b01c43d4418d86ce1cda060c40f0711024617e82f9056100ae2a783611caa0e32001c225000633e401580571ccd000e62a822500c20da40c68e4519e60dd467d8119199e03840ae80390046024423883d719ee148c1d183951c7a042468182930286153465c8d050af61dec3c087b10f2e1b5438980c108e23154112818d1c8a33cc1ba8cfb0232333c03083951c7a340c2a683a307ae33dc68280028183315401c82250182033c1268ca1059604dc1348e3086eb31541128e4519e60184739418d99da11c40db847118aa0dd41eb8cf719f633b42a88ded0ef61ec437b84710aa2055411286ff031a050c02a8cb886eb33b462a8e9f19f611c42a8845d085a33fc7648cf7077e37b43be87b30e620dd40008e0088bb32e402a845d08e215440aa822d1cbd2e7e1df8e4288bb31542388b9f0a42148c680845d19ed39160ec8daa9a0b0734238437586ea11c266ec55102aa3b040c646ff98aa0f5c67b8cfb07460e5423885510526315411280610212002c0708ccf1a0a390a112c6ff1d29087e10f82f304491186254843288bb00f41b485410712118422e8eb88f0b178c2fe46ff99f6315437f81d900c63a4c66e46ff99ba33b467d810d199e11c402c802b036e33ec2a881551c8a32e4116818b0dfe1c7c3c28ea518aa11c41eb8ded19ed39160158c55007201942388551010e0e8c1eb8cf70a46380c7224eb3877e0dd2752cc5500b200ac0328ea49cf300cc1ba4e5d826e03e400c80b09c0706dc7014dd383b20232682c1a901091cee2a78ed31ba638ba015c47119f233ec1d9802b036e3974667811919e61cec3d8877b1cda34143318d008e7700ac23881b70e76337467c81550a9e3b1272ecc55005611c40db873b19ba018467c854f19f60ecc0708ed30f621dec759473b88e233e467d83b30056043439d8ccf0a42148c73c44138a7a104a39dc1550a9e0d84717877b0f621bdc39d8e5d031936261a28d88805711c467c802b076633ea374c6e905de1dac38d402b98aa33b4031802b199e00e476181d901093b0e6678cf919e633ec0898cdd01c23b3c3a0875f0f063b442384e3d81c23b32015cc5519da018c2388ed703b238f439e87b30e623a3c650802b06ea33dc01e80849c7b31546e18d0303b2018c2388cf90a9e0d841c88e3d08e633741528ec29daf33cc08c8cfa9b87018c0ec8dc29dab1c7c37f4e8b83763a2a769c15506c21bdc39d818d1cea0e42768c54f039a3aca767cc5500c611c41d9854f06c20e4473184731a063b3615681089c0306dc0aa8dc5045e3802765c3f308313b2662a803d1d8f017c0434e0382aa08bc7014e4b8a9e392a762c6f7031608b47334ec398aa042400580849c8700cc7218dec9d8337fc2bd4dbf82ba0ab46df4ebf9ca615e275ec3f3085d370e0ae8dc286eb0d7c29183749d6737b47368e799d6633da231c3611cf1117e231845e9c871df41af85231c853aee0aa818c9d1705542a88e8a834f01b40ae82ad034d39de2a7838e98ab315467d81111cee337275bc13701f13ace2328d009b5705746d540c5818a008a756c4c309e139e623b83909c9f05547274e778286034465c4dab854a36aa736c5211c5d39862a78e529b8715bc73b4cfd86be00a46e146ad8bca1ab2238ccfd1cda11c2724c6ff0a06)) (q (ReplayFast.packedGroup 6 0x37be31e869e9bb7096438a4dab9b56101a6b6cd6d023936ae3a486e68e9f1d3c3e54d738f7a1d242044d6d8dc61b6a3c0c0470f0134260c7823882f314e40bc4cb98a7200ec0bd4c89837e333a3b4c3db19711bce01a8d170de6393211bc5370ed1042e11b8c8901b635b408584271a111dd603487749ae301040bd4d6f8a6239ca6b1c0450a860a140be474d8e9a11f2684c2371bde32222ccc525199d080e2cc8202999714942a58ec5199d32d60e98daa821708dc644810b01aa32d2085cd091ae208dc644810b079635ba085c10b1ac635cc6658e1d084a35b26b9c23701a232226a5c2331cd9336e1e980c0821708dc64480511ae634246b8854b0216336c0218ddb1a95336e11b8c8919b637be0688cca99b7025411b8c891bde352c70e8d6d081e3a046b7811719b5387611b80db191137be6848d710a4608dc64480511ae6152c0858ebe9b7f14dc1ee80c1808603026bbc5571c9d34a613f817c9a2f09b4297816a9a1335bc11b8c89023635dc6944ce984ba0aca085cdbf1bde35c411b8c89036a072c0e08d171a5234241658045021633a26f7c237039e32226bbc6671aed379e2b881a29b7f08dc6448dbf1a1207240d781c51ae2345c69482cb19d208dc64481111add36fe11b8c891bce34a46df81b51a2d379e11b81cb191136fe0d482371912073c6b88539059605f4674827f0217042c66d4d9f80c63a3a6cac3af0af136066cf8372999f00b41058df68f73016414b8eba8f3b150c0be4777806a0ea40b58dc71c5d1cb61918d908dff132c76542379ade08dc3968d630eee1ee468486ff004a00f401b8d4b196a0e9c1058ea48dff08dc0308eab1ade08dc3968d630f721e746b88d0900c21bfc2988cce8dff1e746b88d090eee01846ba86ff1a96038401a8cdb1cfe1ce4364816b04d63ae4042473d9bbe1bb237fc77700c2360437c873d010a077468b805d0aba1bfc73a83909b0301846d68e73199f333c6a54d7580c2333e1f080868f3b34243bb854f076614943ce8ccf1a5215ec3be877b1b5a1bbc6fc86ab19b639cc6a58d8104da11946ba4d8182d600041c7479d804a00f401b8d4b196a082c3ce4ccf8a4a0ecc2a787771c02076468b8de70af11ee63968d63046e35bc3dc8d710076380466781d51a2d333e1d987771bdd1ee601d823703c638023bbc1a90eee342401d8e008eef070c0d581bf1ae2345c1658d288e5b35bc3968025007a00ec01b8d4b1a1232d410587771d3e082c7528e8b019e332a3cec1c3077e3a923bbc3a307b63a940e18d708e5b08dc6b7877719961cb40d48e008e5b0da4030879d1a2e37d41d183d707b60f646a58d711ada148c2a885790f8a1df465a8dad012a39f43968d0919b6056c6c0479d80c2021c0ae836900c20e8c1eb83db07b2352c6b88d6d09e61df46d6872d0f3a336c7108cb48eef08dc03080bd1bea0e8c1eb83db1a9635c429187b91a2e391469481cd09e61df46d6808503aa39e211bcccf196a00dc3bb8d6300ca08dc6b883db010d1e0e6ca86a0846f1ddc6b18065046e333c65a80370f06345c04387b987461ee23c1c7771ac601946748ccf196a00dc6b78ec301091dde67482371996014c6678cb5006e35bc23b87830eee345c0318ced011235c40d481d50a9e0ecc68483910a4a36fa3bbc47700a600dc116855d0eee35c470e87431daa3a7c67f4e1d88ee0e4475983a71ada352c29b80c08eef15741d981b70eee0e423c1cce908ee332c02983a31c3a35c42a783910e863b543c18d17036e33fa3c1c3a319d211dc66580531c3a35c42a783910e821e0c39e8dad00c6397c6b683df1a961cb466d8e91035237b272fc0d31995387666583e301a635b211bcccf196a00dc02f8085199e32d46748d6f035238746848ecf07463a5468b81d903ba35c429282371ac6016c23b854f1b7e0e4211bc15d0746025402f803706d20f5c6a58e7d0a9635cc72f82369d2b0e8c70e8d0903523a546b183d707b6352c6b885511cf93a5670e8d090352157474a8ddf03ca1dec6b885250af13b3e6678cb51d9b017c7464eb388ee0eb41c84e1d83be3a52667cce91ade033c6658ccf00be3872752c5311bee1bcc73f4e8b87720e9c7454ccf819e332c02f8ce91ade3b341d180d91ada0f6475283e31ac6352c6b8805b08ee00bc2a78ccf1d653b366b781a9074633a47618d17022634a40ef81e51a1235c4016820b0a4a1544764c1531d8b1bbc3be85789d87076474a4ec18a8a05f275cc1e51a5138760438039021a336a34ece1d0d393a9601e83df01113a6e2a2817a8f730f5c3dc4177807605da74ac1131a513a2e7458d6c9d270aec15a829713693a2e2128d629cfb00d429285790efa36b437783731bee0fec1028e3a8f73352c0db87b9199539e66848e73806a39fa3dcc5510f7139b62a881bd031539a62ae805d045e1e5a11bc2370ad636f23bac2370ee9399e07f80228f8b1f143ce4e5f8046098c72ec3470565118e02d84629cb30cf41ae4e5589c61c043b14e438ade068a71ecd9d09e538b611885d09c2706cc3534e0b80ca0212701c3f30829380603080849bff04ac0a84df380b23a2a3dcc7b90f5937be2798de78ef6377e6fc86d49bb70e3c2918e549b7f37e43bd8e2e9a0b148c66e4d038a4215ea3cec02f0f3934061a3814899ff08b40c54cfb807a14dc1c44cf98bc6) (q (ReplayFast.packedGroup 6 0x172c2fe4fe180be02227efc32302da3f7a7d9c0af1f650d2635983489f8703247e14fdf850e0a347ab86130b3a1a227eec58d02da07a27edc1f304393f66260868c9faf35f43464fd584be361a7e9c4c106323f4409840c5818e0312777c0f31ddd3f466cb845c9ef73e947bd4fcf81ee0a1a7e6c3791df9117e22f828a9ef3133c6c542138646084c7bc4fcb80da068a7e4c0ed01e6008a7e3c4cb1f2538961928e249f8b03dc0a84fc38186008a7e0c06d02913efe17e82f305113ef613086109f770a24145804502f53ee642288490a350d362f2834c9b6f12f42608970869b0d346db4fb7864603dc2678141042e0a322cdc3f70b353ed612f80229f03132c1bc8f8108cd3d3e18b84c11e9e3e127d9c4d302813ec60c880c704793ebe12a825313213eb626584149f4f08ec7d3823e9f57010c1f74fa9849a094c4f34fa780d206927d2c6b31eb13e8e13083029f430d9c1b483e49f3f07f428d4f2b86d63caa7cecd8b1c1d3e6e00c81089f330954126899e8c1b183428d4f97817a03ec0a44f9580be33f27c9c37908293e4607b81409f1f0cc46c14f8d8da20d5a7c5c45d01ce184c2364f89815e1bfa7bdcf7b15553e1e1a383029f0705b47ab82869f0312b420a4f7b95be3e047c1862d04aa276448d8917049a094c53b8a310b5a16e47bd4f7d81ee3df27c1cf8315bd3e162608eea9f070954126825313b229dc518816d03f235ea7c0cadf05ba09544ec4f7f9d3605ec01d83ee9efb0de42364f27864a3c9a327c6450c9e146a7bdce8105ee3d9a7bcc137050d3dde2ea85db0a35397612e8e5c9ed7112430045dd864605cc0fc821c8baf175c2ee851a8e7f19e439f42a387520a8a72bc55d1cad15e62a885789e170c3478547778a621dda6cac54f1b291f161dd87c49a0b0efc6824f278c5a3c9a7adc4cf1ed53d1e2908f1a9df314bc7a34eb389a23be272fc3111cbd3a061918e809997070c6654ea580b63aca6a5c04f1a9533fe01a8ea48253015467f40938252024a12dc15904b53c4618a8f109bdf0ce46f74f53864e3d6a262c3191ea5106626284189adf01946b74ed189aa3b42735c3c11cd53b4e18b8ed28f5b06dc3d64f758aaa08c42c985d085d314fc1744e9b80923a6a774c4d51dd132e60f18cb88ee701c43b946f780921bda788c4bf1e213dce07a81409e4f097407b8f269ceb0c6426086e31afa04c473a845c9c4f063c7134def89b637ba7b8c6450c9e3c3a323c4bf0c8d3dbe1a580cb02913db626c84e29ed703dc7b4c62d08d53d9e7b3851b0cfe09846c34f67832617746cc4f6589ae12ec27145e18bc23d8e35980b6967b2cf42594d01820e3402221c4c5088613c27b0c433095213c27afc49309cd3d762718ddd9bba1a7a684c3451a113d6e31386929eb3177c05b4f5785fa0bc40b6821c9c430c8c71082889eab0c8c16e816d1c423a027a9c4c1026510661f9844308313d460998f4f8dd61f043464f4d889613c22e3c5c70d2d3b2e2228eca8c8f027c09946418c8e1902354c34f016e1aa42ec86409e970a1c0768e0e9e6b05b40f84cfd869e0522174c041042e05fa151c52319fa38ba150c2a305d20a82736c04f1cd935be1ec8f3499f736b46b743db8ed20f6c67d8f4989960fcc6e64d05837634126e8c0611ba1395e2318e570f713d1e138816a9e8b0de41f747b1806a1ec27a1c05f08611e5e02e87969e8300d42988df69e7f16fc0594f1d87ba3c723cbc55d0f2d3cf629183729e770f4c79cc40d03193cde020853f042e05ea798c05f1e613cd601b80888af3147c0de85789e67130418c868c9bcf01c46f34f3180ca10c2797c2db06b93cb632484889e3314f401e83df1e313cae1b4842e9e5301142374f2785a20a2a792c6ef0efa15da3aec05d0eb916660e185989c63011c7184f2380a20e42790c5951c093c7e1b3836907d53c7629e8f189e3715342bd4f19881a0e22285c50b0b911e3e14c89a28deb1e3c37a83728f331d043cc4f17809e35da753cea703153c561178dc89e270f5c1ea81ea9d93070c76440bb899a0c9c05d4f11814604ca787c5ab0b6e146a786c53d0a76119a785c4b91b061a32768c6bb1da13c263288107091933e62248395019633e2783c331053a0d5c38787249e0b057c0ae82389e0712ec72f4f01820204140114eff89b219e409384bb0e013bf622984688c5f07fc11f46218c4218bc28d4efb89ae136456d4ef98b76106a77bc4bb1dd537c619684d50cf616ec22283f308e237c420a4ef589763bac6d484e29de712ec7758ef19b5213922c1c58307360f92777c0ab02813bb62228e849dd70c5404e81329dd30cb434a4ee789aa3b42772c54302fd090632486a8847b090417c823c9dc71acc32486a49ce701ac1d04759896e39cc3ac4ee18b761052048c18f012208ea76fc7c90d3d06862b781a09dbb3a8421a4edb87f2026273ac0e71ce93b667698d9702693b5e1ba84349da7169425e868e9da30cb46d74ecf897a1d62762c2e904ed3b0e0cc8e269d7f16e42d6851a8e9f0cd434f44818e9e120275cc25d05153aae0ca82ae9b4f369c14f4e19853e386434f4d9b8626366c3454e9f8ad6068274ac7c30d413a3e1318e8b88ae0392740c16d051139e6229848a9ceb184c1454e738f7e1c7c26f4e5f81d604c26cdcd9b04ed393e1478e2185fa087270ec45308cd) (ReplayFast.packedGroup 6 0x26c7e8423588d6115c22a8266812f08d404b508b840e1c52844c18f04793b9601d8ee4a10f050c68450858e161c540f98f6f019603ec11c81810539420e19c863d1c3637ba840c20705dd41fe0f98dbaa0fb184c335507b895e119a83cc6c320be41de1798dbaa0eb0874839c04120e314e40be506f84ca18742954d6d81d635b2836d041095a37aa835c5bf0dfd41a62608e5ea0cf0cc41ab506583f20d2c6f04ec180923b02831c6e50e0e09ca830c039002603e282fc33f06b941763df86cf1cbd18a6314851a8d33130418c869909891e76110821d00821e7282dc01b001a02ca82cc36d06ce119a82bc041007e0a1a80cd053203202d282ac28b008a0a22829c011000e02d2828c01d001e02c2801c4cb083612b423749bfa0062ac416189be9ae335c40a8502f837631727cec0cb1ede0fcc2f286ad086640bc2208374994307fc0538ca0847b032c11e40699f3a414c16e80691f5e28468288a10847b178c11e4edd9dba08f2829c2db1f3941061bc8db49d87040c7614f9da0820bf46dd8f9ca0a309444df427b8b0209ea827c7cd0d4141360af815d0475412e1fb8dcc9ae30c947c880f71ae141067129040a09318f4351504788a64116265837908cd410e0818e669bc3032c7b78de100da08e2820c15106363e7419f90109f4719fc7d1503f807e01041464de1847e08e42b581a4840733ec3be4097812e080a05bc4d51dce37842ca80b69ddf134c1928eeea06f163c7b54f9d80d240dc7ce82db02a13fce36e81209f530d1c7f948f791ee23ec0114e258c5a38926b8cfa91ae20a1a7cecf9d00d240de0a58a56a0271ed43464fa9850e150c1454e8b9f86097c74545b187e6111421985d50b613aae1a38eaa9f0f09747c34a579f52404c52b4fbb851214fc7dd501b83d207c40318dbc9fbf0c947ef447189a211c2809c24d048e2842238c5bb08e13fe633d8f489fe30d440a84fd18b3a1bfe22286fe9f3b3e740a84fb78d6a403a7cec6c306363dee1a0835c9e9718ac30f8f769c030cdc19d8ac69b1f3f447c24d8786861ae41ae477f8b1a180a34cc6eb1e9506761a1819c8c4311247f845b1888a10cc2ed851b1e1e150420a427d895e12ac234419d8d721a62034c19d05ba01a4191827d09aa16c47db84708b6318c4034427d9ef6054213dc56f0cd509e66c78356833b06747bd806902a213547fc8278842b040c07f8f9c84271e2c3bf419d84f23dec034867b064638040a88d871b26135410a827d04f605046c5867b09aa084c2d881f902e23f5406290130c42067411c4e01869609e67bd8f9884270c8c13c821305fa09ec10e42798646087c1428140842b135433d832308e2085417e827920360a3213cc32304f2380210ac323060608541444de18cf61a9405b85671bc13e667cc90369c03085c0a0448f9c02123c042500b81f63dba0b8c32302e2402a80ec32302e240727bdc0690d7a02ec034412f813e04ba034c06906963dea81ec0a5013140ee18c8646a073162c7b54d8586323612814c39708693dee7bd902920720b7481b5039a0523dec03482f905ee0c8c81b816d1b1a396c1435029868201a2810c5bf088a17fa7dec4590c86187c7de459b9d7e166c28d4069a01a01a280dc137043501a67bd901b14ae092c7bd901b00d20b744df4f9580c23e5280dc2db00d1402604d90209ea30c642608f509e971f043474f3f9e7e086a079c7c31bdd01a67bd83232036232c4639029206e05b4034825d032a0a1c0a880f31e9501a67bd901b205240dc0b6900900d140a680d903902da079c804d0091ef6231c465815120523d2e0b683231e9540e67bd901b206f295c12589bea06b3f0c0a44f4ba026363417e8f4a80d307c42b280691b7903c60788fc2a0672c6c0e68b249f8312a421b406980d23f02818c62d051140be1f98436a05b1644043502b872a10ba814c061091d40260b68323007200dc8045007a00e3172813c303096202626b6c3191ada3612812c2790605408e6858c5d038a33c2810c6cf0989407e191817101e60a1a809c0a92025407601b821aa0370c8c80850198016042280bc19b0475390e0318e42a02b018c0d25013864604dc0528fb5050d4046361835c9c3f07c40f480631c3d3aae0818eaa8db31c2c36c4f7b86a23dea807c64b0d4917762dc85dc9ef73dec806c1f91b770d2c6dd500b8152086a7bdcf7b049a29d27f9c651020e0aca7efc09b1f213f3e3c987869ef70544191830d1f3205b47bd833505ba16347ee81f102ba018c7e787c10da209341ab88670582292c12e81971d020a1c30f80f301da3afc707821c9f9f05747e78fdf1b7a03cc076850f0046383c7f94f7b84d23dea804cd8d05fa0a1a7e7c2cf064605b412e8fce9f23133c7c8448f80be0522200c4bd08021a320d0c4531eb5067e0d08225033e01b4247500798b206c4643500586620b041ab42a181fa18f4150500385920b044db5001889202327ffc2fd051d3ff6186868a9ff7189c774c6bb1dd13fe60fc83270b7a11c4140821c8427084c1814dbb8bc636ea7fbc5bd1feb1aec7a94ff3814a36327f8c58b07d93fbe2df821e8d5302dc2e986a89bc3362c6f046998bbe1a6234bc5bb0d2d3e3618586468f9b3e343e64feb8bc63faa7f6c58d0bf53fae0658eec9fd305847da4fe78d0207f41814fe5864605cc31582889fc7)))) (q (q (ReplayFast.packedGroup 6 0xa3a7a5c339148909e618582789ceb19442444e4f89b244142714e25866a0ccc1988a4e9c430da40ae90f49ae335146b28c69077631fa61fc465050d30d618b868a901f12e425d87f68f0b0c347eb427984f204ca3b5cd971d9d166e37184c501360c8c11082fd1ce91416519903b127d117e06880cf01a630fa17bc4b108650a1606d80d91869098603783a08023004400380b082e715c428d40f1892e287a04bc38d091100fe01f82f7064617a421585d50be217b404b84dd0d8603c431682611bae38840b9845f1c661dac3bc828488bf0da421487b7099e0542130c62d0d8617a42f8880f1c4a09fc2cd40f1864617a421585f10bda18841f78f1f08523d2c0788e2102e63ddc33f826108bd03c619185e908563d2c32e837f01e23dda01fc4dd012e0bdc28286c31dda00fc883862d0bee3f1487f403f89ba025c17b85050d863bb4331910704fe17dc01f859b81ee393a0fec51b03fa166a282c6c30892441a236cc6921f231fa17bc785012e1374361846d0bda17c42f185051bae0bdc3bc8f5a85ef0dd4680814903de0bdc6b8450588da178c36182dd1f3511b63618785012e1374776910708da3dfc21b446d82a218b407b8e8b034211b48298cdb0a0a0e82883c4331eff12b47adcf5b02a11e1604b84dd08921b0c316858b07de0dfc7e290db086617a47bf828d02b63a6c3c281ee9eff112431684dd0b163f1486d843307de0dfc78f82dd1efe054431683251eb60a3c22a81611eed436e25684a908d53ed686d87ca9bbb3774272478588920fb478f85fd0f0a3d2c2ea8e051f6a0892882ce950ec1440e1238a14a1f713643a750cb849a40fe12989ea9f230fe42184e9f9d3e068c1a38103029134061128d010ee503c6130852a812f1b0c26e80971f2217a4191842b01e20542712c27f007d03c607b84cf1ee603c41b683671b9f18b4237442b82b643ea01fc323007d025e04b8f91085617c42f484dd0d8618b406180c902a203dc7458e25051a40fc865825f1b9d3ed6322866e812f3e4404b84dd06b6030c06481470c5a05447ad832501ee3a2c1b684af08da010c7da5101866a1cfa87fce21031a11b270ad03f1c2940ce258842e9f230324061903309ba051c361862d02a20c9471284cf1d160bf417f903f1b163ed2745c3251f2103c60788e8aa1fb0f2466550338192030c26e903306b61114224862d02a209fc7ad832501ee0a3c1b68f9108da010c7f4503386b613740a88f2b028e032406183251f2203dc7ad862d0cce12bc22b846d0bfa364c011838108253e2681981cb039e2f2a407cf8902a1200e407824d100543de18581329a8b43dc6a283ab1ab943ee0af821ca1f30ea463850f7876e0f0c69950f58ae23c3a879c967013e2b52878cc3901b2317a7aec7fd04a62032677c4d91eb9316e1928fe905160a240ad8fc8836b06d462d81ab18ad06d60e081b519dd43be2698414a1db069c24450d3862a0c648694827849a094c41350e582b64392875c389001a146a86fc5090a2a1722285c5050a150a160c6828484ff09fc86f50e9897212ec25b8972850b11a4142846694a314dc233499b933609541258a509337266c12689b8a1cf200412287fca1cb05740f34d659aa235941db8c769c9f0c8c7274fff85760d5a70bc30d06ad03960a180e4807f385c10f821d007e3ffa871c4dd02a1438625c8ffca1b3091c52a4f9b9f36436286fc18d050211b286ec43f15cd3ed66c98fb50605436e38f84e4a1b343641258247131143664ef82511331435e2df84451f114356254842ea1a7125c50e50d1887e10f452e50cf8892021a745c1431d15425e38f84e69f37094c126825513050f3624b807b087e0f3223ec4d708f918a60088f9a8c3b18743144fd9899a425a6edc3190dc635f42628fd90136376a866c4bf1cbd432e09e84151c45188e29f817e8557133c23440b7869e19f41968d93016d038e15580e28c1b362c30684b28b87170c311869281c7038c3078266a14313342334fb386523eca7b9c4cf065202a47b94de1867e3784842c33d214139261a59084820f041c7b7415582aa39240c44073820a0e7c03950c9861a1a32863c3010965431632184590911430e3098668a183190c3268ebea17f133c6e647b78ada1eda85ec03b1be942ee189868ea173141429f901a9c4f0b5c71350b7865a423a85ac1dd0ce1171e19585c6853f0afc14f4ddb8b3a087a381c3371bb5127618881270e061c2438a86cf093a397a859ce5f066e1ba612c86e8a1630c440759063a0c6397a857c03f01f1413e15e90669b33063c1a28d98a0930cd48274e1b8672412431e80fd1c353c1e12c8f069e0b0d2c0658f04a15b331c0688c7ca05b40b40f34f07857a3c1a855c019001602ca6d7c31d0b7a1afc2668daea1530afc1394d0983f2032c6844f458b223d12824c4db2091429e30184270bf5429616282791cbd084e10985a6a147056c0ae81e8a1430b541ae50958d864252841c0fd2105427e1a0831d212919061988335158d17062e086409d670d9c1b590511d65170626885c09dcb07a477281ee9b47368c0964691867e42522e0c5c10c461a4284ec33d05a60d7284dc5630a35426626885bb1d95425e31286908d631ac47ac509585be0d72369c7070da5424e374812ca1230c84847c625099a1a527f9cff30dc94236359900e9fa3) (q (ReplayFast.packedGroup 6 0x2ec402b8b4c852b1eb402e8b5284572ecc02e8bec844f050c11381d503be00cc395803b04561eb45b18299169d08ae5a680d317660f646fa422786d20bfc17d81d503be0ac40d480330e561a04180867f02b6050c11c822704561eb41178b5f0ad21da428d8b510a7e108c6d08b5d07fa2d52115c3690d0219fc0ad8b4d04622eec2b487690a362ebc29f84231b422ee41fe8bb2844f06a40c48a47169a0f640698bb280671dec39781df03aa078c0d484f317962edc0198bf51cca078c0ea81a90ef613cc5db872f00662fd43cb81e3184600cc5fa81d5176e2c2c0ef8bcb03521a0433f82f505f6056c117822d0456089c60f8b5b0ace109c3d48c05052a42543b48be107ca0d5428d853f0a86307439c8c2086ab19d433e88b711da0d5434e47698d0219fc0ad83670a8a146a39cc52706e30ff41b8403383c607540ef8681096212ac257815b06d21cd40198c230f6e05562a184668067078c0ea81df0e6a2f841af8369176e2f2c0d486810cfe0bec17f815b0c66156c14c82b10e72146c28e853f0a86307461080330c0e2dd40aa8c1f0ed21e36116842d16b51da65db82990ab606a40c486fb0eae18fc2398dd11716044c6084155845e164c0aa4739976e0a6418082fb0ad208ec60f822f148e0e6c5248c1108f204645c58dd116e91cd61b48bb717961a0418084b10cfe0bec25582ff02b615141eb87b70a36308c1588569053208ec60f822f148d1cce2a7855117611bd65fb8f1917d91b266098f191801195e5da87ad16ad1816291852117cd14b636182db20bd13f623a85590c7d13de2a8857a8727016c23d839286e70e941fe8529071e00041b944a79eda3794833448587e6372a20fc1ad1cad0f6e0308ea886ef107c3028c74822b13ac259404d8b1a196c09f8485009a011c01e8115190a046462741158236045466c410fa04606e40d68c58809b121432b865b009a129c27b405387b6356c69b83b91abd01361bb83a30bde17d409f865b083e014c30284250a5a44141ba804d09fa0f0408744fd9a9a353c687859309f9181669b83c11abd14b666483c11989014e2f7813f0cb631d46458c8d06ea10942c98c531892014c27e910518b913f611881b30aae062c3cd8e2c89ef13dc6368c85077231f227bc4f7078e0f046a144f79a8e0ef46b344858cb6158432b8587027e0ddc24283a309ee43e4642410f821e339a27bc3a30b0e196c2b08657027e0ddc242811b027e196c87f44858746107c1b3838907f612141d683b5191e31f46df8f1d0bde310c6458c8d041e149c2c985a70f1a1e443d286c9191231640ad907102f609a41918619044218147cf4485990a0ec42228d66883f107c64283ab1a8d107e1d383b518d90f6e1ed8d47074a359a1edc38b075a33aa1bbc3a3011904fe32f865b1a4a2f5409f841f0746121427b837718c60f6c68f83ad1a4636fc6528fe1019e33021bbc3a306ed13de6928047007a334c08b8c62890b107c09f865f0cb634941d1848518c60dde1da8d1f06ea0dda242c1a917aa0f6c0f181dd1a3e33d468583ad00ba15746918f191b7e34ac65281690dda1cac0948d771982109c696441f8cb6197c5ea813f083e318c1ed8d1f1a4a0f8401e8ced1a1601742ae848519c6118c3a18ed5011a021c0d4805f031608b46604485827e196c32f841f18c600f46ba441f827e197c32d80d5194a36fc06d8d22827f197c32d8d25027e318c0688cc10222050c67143778222338a09fc65f0cb60ddc691813f01b232921f1c55d1c1104fe32d865f027e195c68d803707c634ac2c68d2f083e33d401a8e4d0e721b2429684f709fa12140b544fd9a5e107c67a80351c9a1ce4364872f0e5605946cf8d0b0bce34b47348d771a3e01643b4848719c113de67f84858356367c685441f83c63cda1f1c65b0cbe0ddc691813f0cae34bc68d852d07fa0dc439987350f161e941f185a709fa1864134841f19ea078c838441f8cb6195c32f8d251a5e346c296813f06ee348c1fe83710e661e2c1f185a709ee1cbc6fc856119fe06a40d58d0b071a405467186511d4a442a1f1c205041a32e467a4377827e197c32b865b1a5e346c29683e30b1a17d42f78d2b1a5a00bc1bb8ca4805f100c01786f51d5d0dde01b8d6f1fc2347c66087130f323dd209fc65f0cae196c6978d1b0a5a34945ea83a307820ee41d38c631a46347c21283750ed233046718423090a014c20f8d2d096644340d481e303ba33d468580351aee1be46d686ef06ee333c7a08ef907f632941028cd3027e0022886c425198235bc0678ca499d7350c1d38d5a99c333ac6718ce1006a345a703ce0702d5442e3b48d1ea213018c75451078996106a3e6c7cd0e9d3ed626c8fb50e9d12b62618466895312b425484669bbb13646ee51058ee6194475050ff822631d41ba8c52a1f3043c6af837519cd38762618e1ca1eb0c843495097898635fa848c4c109be1d4c22e505384b2420a2e0c4d9061a0cd427287610ec61db43e18d7d0da21d3c34583570c66184c15d866e8b5f1abc7ec86a50b5e17027f4c3210d7e1a5a7eed0970e513f5e35e90909f9316ec7e2c6bb1fb13e6e35d85c69eff0cec677412f897e04ba7bec2dd1fb93d6e3168f7c8b870cac2e14db7897236da77cc0311df13c0e1888f028e77017439d4e9381f63a4a733c0671ccd0a3e1928fc91fd2) (ReplayFast.packedGroup 6 0x15140b9855717890dc6255907a82e71a0433f836902e5085e017810b03ae00cc0d486810cfe056c5928b1f06d215c43b4851b163a147429f8b2709e61df43bd8dad0f26085c594842306e1085e5928b27163a152c2c9821706e30dc45904217884a38b4588402f8216075c01981a90e6a2c942a787a9164613cc3bd8df9005e2c743b4856f165a11d46fd402f80661cd408581d7164a153c0d48b23173e2c4c022821716421ea4279877b1bf2118c58a806d02b62cbc2fb8b2716462c942a781a909e61dec6fc8463162a2e7c58980e116420e2c1b783eb0a460bd417d867b0cfa17c45948713005e2c445878095004623a447690950d8222dc47283738972170210bc10b03ae00cc39a8b250a461ea42a781a91b2a1f143be877b161e36b46fc8373042e14fc59342178a9e1a0433d8e7706e600045938f3d042e1ce23d4c10b03ae00cc39a8b0b16491cd639a810b03ae074c3cbc79717951ce61fd85c88e6b06a41db873909e501460288e528d3b046c5ef41e18cfe19f42b782ad0ca5042e01981a90f52042c58c81e1175e1a741518bb08d3b2ed41b483c30d0212c4255815b0d3a2efc3db8543177a38f4735469d8786148c78d851f8efa36b439a41e18066042c58c81e101b62eca0f0c10b00662c645da80d501a22cd45a6840f1c821a72085c7a90066042c28f8b1f03c22c2e1d98b2283c3042c01987a903c21dec28f8b1f00ba0e3a28fc033021606a40f0877b0e561ea43d6851f16211e6606c8b0e8a3f10b45948d7700b2050c58a41e18f5206a4279810b0066078458e87a90aa206a41d185770a3e2c9c79c860596420e6e1e28b2283c31ea42a881a90a4615da085c7a9021607841db804f1c950786085872b0ef61be46d687a90aa21e640d4860503c20dbc58584650cc62d0c600839b079237125a1c11716f52c2e2bb8427079213ca302cb0b03c32d0c30281e09687198c39a8be89617078428f84f307460f2c79c8c1283c315442bb410b809e1ea40d4810b07960f0c1db81e08ae71eb46bb85728af3108c5f2457398122fb42168b54884f147c2908c2918163cec5fd41e19aee0e6a085c7a90f3206a408584270cc62fa401481e0884f1ea408584270ae6013c0d487a902161dec6bb87ad17ca2d442168ddf17ad15ce3d4810b084e1df46d686051ce1109e30281a909ed07862918e7f1b3a13da085c04f035235dc08581e101b630220f0c7a9035213cc3d4804f021639843b4856901b62fb2085c1a9009e35dc3d487ad0ed2042c3bd80d503c215a42b9842716a515ce3d4804f1cc2042a0f0c5451686336c6ef8bf8821706a40278d770ed215141b387a90f32078434084b10956056c08585670f6e2fe460a875b0cb230b2085c579009e35dc3d687690ae615a458585eb021515ce3b485731e76309a585cf470ed215cc2138b6108ca2d1c08b86568f732edc0278c1f1aee1bf406a8b3f0e82151466d86d517e91ece2138c1e8f531e640f087a9171607840198b25022230423d4c79903c200cc59280d102862d6a3cdc54501aa2cfc66d80db18091e66019858d03dd1e5e08d8c108f2313bc600478d8d0219fc1b4909a8e730edc0288e608e6b148c1e18e708e5f0da43db46a78236305a34ec11716d1155e08d8bf0890f10945ae43d997662ebc5d88f3b17710e6e5f88bdf182a15a43b4438f9bf239da1aac51f0aed0a5660883b71645089e1138b2317e20eac5ef4227844e2c741da8bd6844f0e9c1e08b1e83ab07545ef83bb1801077e5e483b3178907561df83c517b1061e0c383a907662f7a0c3cbf1077e2f5a0aacf19185100ce0198155074642f20aac2fb007600cc1d18ec7029100ce0f18227006605545fa4033844e078c01981d51bbe2eda0aac22703c606a4019872b03be2f2c0ea8bb7052a2e2c33f867d02aa2d6c11680550252061c706854905260f64611415583c607540ef82270e6a0da40d480330e562f2c5db8681096212ac0ad842d183e155c117818902aa0a643db8c2282ab12ac2578154852b016435382971aee2fd40c3878d183d089e0198df90e56077c0ea81a905f60bfc279877d1b5a089c15782950aa21eb41aa80590f7235dc5a78bcf1792118c2168bc486ab19fc33e84af17022d241aa8b93071e2e14245805d0ca635dc2b38b8e871f1a0425884ab02b60da42b687b70ed214fc2a18b83171a2e4439c8425170d0d565c482991d0e06245c2822f085a2e3a14ac22703aa2dfc0ef8bad02262ed2113c1d5044e15241aa8732844f06a4019872b0cfe19f411382950f5a3aec149838f073615b41ecc4870ca50e6e6fc81a90e5635dc75d82930f5a12c433f84ab0cfa12bc1cd86530ace050c6e4439b88e60e440a18b52871f077c1c78143169d0e3e0d480330e5638340a18b62852b089c0ea80331bf20a541c78bb0852b07540ef81a909e61df46d6803b05f60bfc14a82b106aa0e6c5b487b3175e0f5c6fa439b80c237441cd808686ab0da4340867f095612bc0ad876902aa146a14ac3690d0212c4255815b0ada0dd43db876907b214fc2a18baf17662ee439c8bbc844f06a40ea803309e61df46d6872b0d0212c4255815b0002089c14a83690ada1edc3b4854306aa2ebc7268bbc86ab1eb40a18b511c9a2d8214ac0330e560d540a1829486ab07545d8805702862d32113c1d500661cac1138143052a))) (q (ReplayFast.packedGroup 6 0xda41b3856100fe1d8c11584e7051b0ef41d88d3284570f04115407f87a60d9c3718d7d051a1314799809b0b3a107403f88148ac30f4c03f881a851b0f4c1b385610f2608ac69c407d8f121e6c146881b0e72003c010801d002e23dc1e9812b06d20d9c059809f00fa30f46218c3b075217e4620428d8f360a322a2c5451b091e6e1e9879987461e82146c789051a1a741e98319098204ac1b48021001e0d9c13480f90f32313c66b83ab19a91e6635986c31236232c19a90a4851b1e24146862d01d62222146c0e70a26143c2838021002e003c28b836706da007423784cb11ee03ac44482dd051a05b47dc876b8ed63c423c4c7390f1114e630985388f13003c095801d01661e6c3c4903b1f0a2104260812b02a20d0418e86c31cbe0d7416d87988f1310e41e984c106d21b8c37587630f82139c79983bf074e1e242018cab0bf232b23cdc43909821e6c3b184e509421e243aec75d20751e6e1e983a30dc61e843cd8f030f311e8600b800f010d1e6e37184c506ce00fc06a8c6c8f3340ec44041598ec6139a0abc15702b21b1a296c31b0a591e463c88c1a8e730d9c1b68db50a861ce214fc259053d1e4e3718d7d098a100c79944eb87ce12b41f243d389d611241e9478986d20db427284d709b223d479689028ed31284272475d813e36aa39cc4cb20b113ae1b783d287bb1ce427784eb07b91ce61b38d4317b215ca39ac33506ad1a7603488888ae713b46c5456186321b8c6be8401098912b62c7808487a712b44728561087210f41e988dc8ac312b447284c106d20db42b084e509ae13644708f2d11d915861b387630dc635f47c58d848a8b365c79944ad86ce0db426184ad08d2150e30980e71fa512b61b3836d095914fe309846e8a731674801451f81363d421eec36717d2362a1e9c36b06ce0db426584671f5a105c309859d01361a621ddc49311c108ae1b48367078e0ed46984227806e3eaa0c4c299045e06220ebc52f006a381c75a417ba1ca2032085cc7f0386315a028c20d037e37da024c56d0c1100be028804904562f1c60081d70ed20bec17f84af005e301408585610aca1224158811302322e1c08d8b711ba22c82017c051009208ac5e38c01005e05ec6b1811916e105ee028804904562f1c0eb87690a9205ec6058227039a340a113c04900a205ec0eb8769005e3b041348c01181614841138c090efa1e8430c8607181a15b42b78bed0eba2eca115c02f03ae3b042a284ab095e0a0428f42278ad215ac2b38bed04560eec60642178c9a1222028c051005e075c3168ec080a300bc0eb80510a8a089c0d9c4ab095e11aa028c1d70ed2085c2b7856703660f741ef817b1f1201443dc8b2480a3075c0d983df07ba3e243b482170ade159c1e9817b0a7213cc3bd872b00a22ec478b8bf880a3075c3b4854902f6014229cc539163d085e0eb81b307ba14fa0d9c02f03ae0bd42a28e9b06023ce410b404983ae1da4024856d0872159c8194049836601242ba81d70a7f00bc6eb8ec087d70c646c18f3283670fac0eb8545005e12ac25781b2890f0b446eb43e1836e07345d643bb8c0e398c708861880930fac0eb802f0a8a12ac25780490367023c28f404987d6075c02483e11822121c5fa84390ed215141b3817b0d0219fc5e581b307762eda0d9c1b31d0e39a46118567183d012621c81d707d6121c017804909623d0c04543eb81b600bc1f58b271e6e1e6229ccb19165206dc73443eb8b3a10e40eb876907d6042c2b485fc87d7075c21c876907d6075c21c854506ce19fc0ad8f770bf9147e113846a890f00bc01d8e0a884f08bc736403386020bec01943eb8abe40ca1ddce0520650dc606d8b0e86df162c7d04227808a34a20ebc371005e358c13e417b8746075c1b7817b031a089a0bdc36f03ae089c1f583bb005e011429c817b06de075c1d1830105ea109c79c840f0441109e2138b1f17da0f1c5f84427884e2c841d68b22884f0ec41da8c0087d70dbc0eb802f07d63b0411343eb895612bc7b443bb87760dbc0eb8b2517ea0ed414a43bb83ae0dbc1dd83d996162c7a1ddc1d707370edc1f5438b9bfa2c841db8bec86df0e8c017808c8427084c1b78bf1074a30021b7c3b9074e2fb2109cbd717b20eb45ef41d78746075c1b7839a83af075c085821317c2042c3cd421383ae0e8c1e483cb0776073c1c5802f02b62f7c74d85450ed2063410281730a9215a41fd8213182a1da42a48577009e06341fd802f1d3608143be877b0f121cac6a58e83071615cc79d848684270f645dd859304260d521ddc1d707162f7c0178ec10c5a109a1cdc1d7163a0e8c0858b2507362c840178e9b0a8a0c0417a8f3b042f030411041d782b619fc3408369042e146c2a4817303ae0eec1e1852307460dbc5908b19084a2c440db8e3f0f590dbe0178e38842f075c1df83c30746085c0328b22842f150c1b784ab095e3ca4591802f0115075e017810b0d3a2c941d18e388217056c29c878c806737046f3402f8066042c0eb8217005e15c43b4851f0a7e2c9434ec3c1182114fe1e183bf1645147e58e8be107962f7a017c217005e042c0eb8033163e2fd41f5c3cb17e1085e1f5802f0216085c0eb8bf50a7e06a428f43eb8216056c0b9854307d60dc22abc4231859147e28f84f28a7f0fac10b810b03a61a745e143eb842e00bc08581d302b6) (q (ReplayFast.packedGroup 6 0x1f47d285cb06d60d9c26484d9088a22a425d873f09ca0b8c3b186e30266026c3c948a9888a3e9426484d900fa172c1b583670fee12e439f84e505c61d8c6be868d0b3a3eb242dc523006a070c6c0407d86d60d9c21c8fad0872084c2ce85bf00fa22a40a5885b116e213412988d0916f12e445b868c90b710e4109859d0b7e01f4454814b1f4a1ed43e1885b10a623641228feb10e1216e2e584d90d420cd419d85e310b522de1868317107522a67d285cb0ff61fdc3ea84d909720c5c2f1868d0fae1ed419d8e9480fb179c21c821309ba01f421c836906ce10fc1f288e891130dac1b3910687ff00bc10e415982b20ffa440c36906ce350c6ad83a91ad1219e18a820f02651326264891e90932344880891e903700bc18082f5043920561b5836709a602bc20b449d897612723f9c31b1e5d1eee3eb805310d51ee61b583670bde179c877470989c21d243b346e99bca0d5a34ecef710991a4e2e38eb28a7f03dc40a4517897212dc47f449d89c236a478141658586059412c90b088df12ec25b87ec88db1afc85b41358b7a3b42045c1350d7604d485b808a84e70cac2de869284271344236408b8fe6022c46581350a26143c283800f0a2e0074126825310ce3ee40fc85c7065616f405982208347162c78f4135826a1a7209ec1250dba1c941ab4135922a1ee409a88cb0346127448a8213061a0d9c1b68273027a04dc16283570e4635f429f8ffc84e709cc2ce846f0d7b184c2acc4cf20b11276199833510ce178448d446f83462454109813511960c3423790bb0f761f0438386d1093a0b14762449d922a04d4465830d08370b141ab427383460ca409a88cb1b220934433424386d60d9c2df855884270dac1b384b5097a130447d87f30b7e106a0d1c1351196094c424417d8cc6119a09ac08b02961fca045c8810256008400780f90426220444482d51152096410982bb0d7a219c4408889062211bc2878017001e04d413982df05aa206c0d188a9030607040e18c4d19a2162c045413584261af443388811112141c00787090d9e0b7c16a817d115204d419b81f3093904d6121831d11022224188846f043a086c2de809b122a130409a424384261af416f82428da71b4c13942439092219c121881a8427084c48a8daf10921af443381f504262454190888111120c4409386bf1fd2361c1ae88fb12360cbc19e8f110cf21ba445442138d06084a35ec33f0d7a22044448311025611bc2838021001e22dc1ae8321063a2454424817f20a213046c2809d0dd61f0407c88e5992e3254136820d0d1d22de237850f0a0e005c00782df05aa22dc042881b02fa0694470c079189a06ac62548b78042003c07c488184d21a72237c0e708de039c155481586ce0db42678dce85570d9c1b682aa88df1fcc075846f11111f161668e5888df11bc109479b863618b43cd47b980fa1fca145c327051511be1b3836d0c62133423746bd8d7a084a3dbc36706da133423447a98cf613546c547a19eae3a023cdc25d059a0a2a1ffc7ed0fee144c283800f06ce007405c85c90faa3b3c2d287bf1a9a32dc38f83ff09cd1e66186900482b3014c47f85130a0e003c1b3801d0172172442680a31e2232a465b86e307fa05623c8c58b0c051e266d484e68ae71fa446e80a31079158619a8cee8ab3134c20dc0af083513f621e84e4851b1d3c319828c89db178c39f833b10b50456261811508a213b2236c36b06ce3b8208ac46d022a078c007836b06da007427e85f5089e2374259867b05ea0c0401788e9043a20f405a85a501422d0227ec46d09db045479585ed09e111b60f1846c8993014c3fd411586d20d9c08a844707c90f760178ba5183a309c6658b40822b078c08a814f116d04561b48017001e132421c84ef022a0f745ff8c25010e2cbc03c82a28993078c1b4836b0862050c7b7824d10bd11b626384c911d2014c3f4437786ce0ddc1d383b31a910dde1b483671a6e0efc6b0421380a624520f1c00f0746005c04381e306ce0da4109837707710e4e2ac839286ef17e41bb43b99a8a0ed41e583c11a69084e0f1846d0bf2084c1dc446d86ce0da41bb421386d20d9c10983bd874e0ecc635422b8c4a0e920f1c22b03c50ee61b4836708d90e961b3836d21410a361b4836d0911084e63283bf18e504561b5836d0229078e1b4836703c631a463883a518ed078e1b48367051a0da41b38d39075635420ebc36906da39d203fc5f70439014e1e9807d00a601fc1b48367042610e42778791074e2ffa029c36906d60d9c1b68573022a014a03fc36906d60d9c1b683dd0872014c2768213096501f61b3836900fa01fc1de84fd07a6075c1dc83c50b1a34d20ebc22b06d20d9c0d48d31077e354c0f281e31a3a000c1b483671a620efc6a980530cc201346ab8d5904da181c0eb44fd87a608ac1b4836700a606a41d683a7076634ec0f281dd1a32343402e8661009a34fc6a086071c1a0a6437d875709f908ae115836906ce1e221dec56107a61e641d283bd07460da400b800f010e31c23ccc56100fa0f4c1b48d5107561e6463b456180fa0d9c2b08d388f27132c20b456186d20d9c69983d307620d9c3cc8c6880ff0f4c1d18017001e022c03e83d306d20d9c03f85610f131ce463283ad18cd1ce61dc83a718dd158663b83690ac20e94638456186ce31a203fc07d07a6) (ReplayFast.packedGroup 6 0x1fe00781a9005e2eac340867f095612bc0468b2f039206bc6128bc102ba159428d866514a101f65979109178100860a0846908d6010c2a0840b0711007618c80a31db1005e17e82f3050d003e04782cd03c6007400787e91f4a00843fd880f0fee162c00b400f801e156200bc36906ce0f9421c85c0801f14fc11586131f4a007403f836906da124c007888d123e243418382c509b20cd41ab87210f861d3c3198488801f3e9400e84b91ffa1ed43df87c10f861c7c3688799001e136418b81d71161003e00e807f03c60da400b800f06ce139421c807d09d60eea03ec4391f4a078c146836f11d9007603f82cd003a1f942498fa5118a23640d0822b0ab2136443c88d10c260c4c25c868b0f7e1c7c03e84e480ff0b3400e808b0fca133c03f407d80fa0da41b583d280ff362c00e808b048623441ee87631afa0b343f282ab00fe306a155c4b9003a20ec1558c3480ff362c180802f00fa0da41b5832900fe10ba121c01d059a1ea43f2408b859a022c1218fa504261fea121c08b1f4a132448f807d049a095412988711046214c6cc82431162240c3cc843d1fb9022e045825307ce21341d2882687cf0b343d487d4874b0cd425c830d1eda33bc12a876d0c661ffc368879906ae20cc15d82c5031e0d146ea882e81170cd400e824d04aa08ac1d2832901161d8c3b68d7d0da20f9c401886b09720c347fe868d06ae184c2ce82c51eaa215a1f3c76d0da21d8c6be833507ce207c25c830d0d1a1e641ab859d10160b140ac8d89100d0f9e03e8d9909b21d843e1874f0c661db436887631afa0cd41f388ad09720c347fe868d06ae184c2ce82c51eaa21d21f3c36906da37bc3cc848912190e96166807d0f76203c3fb87d11eda36643b687df0da21e62045cf6d09ce022c28b40218042003c3db83a50c6203e21eec07d06d20dac27383d3887210ba19fc4bb1eda379408a42cd89ba00746ff41a3860e106a08ac30b0e69022e21c881481130b346ea401d802e143c00e831d0d8642140448dbd00fa003c04582df0b1a180486781ee8117005c00780850d86022404581e30346092c42f408b802e003c04281a303c6204a044c01d063a421403e850f067e07e43488fa680a7136427e401d9fae04540458fa507a6414400e84390992136402987d50fee12e427287631afa0224767859d11121fb21e9c3d31ef10eae25c8c34871f1b0c2c58670862f136426b891080a712ec0298ef10d3902263718d7d01121a743fb40b98b161802044c68d1e660c5c3ea401d803a01f41b48ebc803b045404583e7071e0f9c1b48017001e0d9c237801d1aaa34f41d5808901710eae16f836708de007469e83691aaa0f741f383ab03ba02e21d5c46f003a34841b38d3d0756000c29881a900fa35ac1b48d551a2201742368d770df21bbc64483ff195d11b61b3846f003a34f41b48d5507ce02e21d5c46f003a0da46aa83671a7a0f741f38cb9017331ec1d584ac803b0f9c1ee85130a0e17cc2e4846d03c6003c00e80b90ae632c2256c8dd107a003c00e80b51c5111be2ce807d0d8617fa1ffce3b08690f9e1b4836707ce003c00b84ad07bb01f428985070c0217f435f85c887a701f41b49033089211140f1867b11d220f41ff85130a0e17241e988dd0b4a0f721ffc44903c600bc41e85f90bea2eac1068c2a87bb0d9c5f1836917ee01f460e83a907b90f4e007801d01690b66365868c850300bc106800282b30c041ff407d80fa023e08a808a80fb01f4047822b0a2d023e047815884270cb435d908e811f052c2f1808f042601f42e5846f0e7e08ac19d886b0296014c3eb4159811e0a04109408f80fa10f42f18863011e093445e408f8296172c10984d9087a01f42f1886306761a843e386e3071e05641b4800f06ce007405987ed00a63bdc16c884106421afc2de821f04e60f9c1a0808f06b90e3e21e843f11b90dde16f8f7a85b310f447f42139f4a084c46c86c31f4a01f4481843d1f4a084c03e8159001e007416c8cb1016604ac34d42d99f4a084c46c807d1206027c34942138bc63e9416c41599f4a056410988d90bc60b6612688708427056403e85f10bd6084c21c82818b964404276415982b201f42f885eb042617bc21c8fa50b960ddc14084d90e7e139417183390ec62284371814b0c8e1f7a140c3770636143c00b800f0682052c1ae84c905b243d44118085034a0a0403c900686ef0c6c3e242138a2e3b9c23741598bd617c40ac8fd906a210e403e8fa50b96145c424830d2202132444882c504260d5c19985e310e1084e3918d7d0d7a3ff20acc07d071e145c2f785f108723e942e5815906ee124c109852307a51a6e46c869382961fea291c07d0a2e17bc2f884391f4a172c291844911d9148e26c873f09ca0b8c3b087630f8635f434d868b0c66430a1e9c8d102961fda109c12b07a6132439f890d0672075c4564159871e10e40ac821300a622320acc1590fb6052c43c415980fa0e3c28b85f108723e942e58021001e056407c84cf0296234446c831309b2137c3b18d7d0d160aae309905882b3145c21c82ab0ff61f940ac873f063a0ce484287de871f17ac2f88fd884271e24781407d80fa0fec1b4836b06ce084c3dc84d3088a43bc20b85e91a86356c6b488810a9e148c42d80031e6e06a43d58d810ef600041c742138f26084c2f886928f27))))) (q (q (q (ReplayFast.packedGroup 6 0x35c019810d0736272c33d89c9022310e41ad84ef138e0dcc4dc410d81ae00bc18082f5163e17dc591821d02520ecc4c540d7805e070c0e78b16814700bc2928521174d023e27b857b0a9a2efa03ec60507920f2c6004067846201f45a64003800612c479880671d46000a03ec4b1095612bc1168f148007019c026802f00fa028c047800301b62c5a047c08f0716070c06b877d0ef61bbc6fc81530002009c73b8b1e81af070c27940a3805e028c209810d00062c5c06b8b32821b082c1b88b3a8147043406d812880fb019c0268049014601f40888129805e2c5c1068b26822301240268067014601f406d810d8502301a03ec02f011e04340018b210386149401381530dde1df42bb854d00f9043604780a3011604340698b11085a17f2086c02f095e0f240e7898b03d617f403887730ae2178c6de82a7054a1232051c08b005e1a0433f867b0a7a104c2e485e91c4207ac04780a31642035459d40a386020bec11d810d036e028a086c02f16322e5c5dd90fd1669028e01780a3021a2c5c06a8b32821b082c1b840a39316260c1e4822f1651023e60280db1649022e017830105ea086c209815880fb19746064067809212ac257817c80b714a401a820d1d9101563d8877c809b199c024c055184a01f402a8c25009a2ffc02484af00b6197c03384891836022c1da83a7165e2fa40f2803d056d022e5ca8c3305f60bfc1da80a3165e2f0415c81e5053626d202dc055184a01345ff804900b6019e32f8c3308ea306a02dc055184a01345ff80490116019c617855500b61d0c76a808f178201746bb408f895e0b2c245405b87c60e445e0805b05962e52033c00f00aa309402486810cfe157c03388110b0e146a033c1e500ce2cba045c055184a01345ff8049138a076c0f28bc1165e01741f187431daa35dc617806781b617bc6074055809a2ffc0178bab0a4a306c1d98067186611d402a802a80cf01240178bab00ce06c40e48bc11b862cba033c08b185e01345ff8c1b00920ecc2a7802f1756149432c857b18621df43bd86ef1bf23be4231871316f62e545b280e10552019c39d8109178211cc6e18f23165d022e0268bff18360ecc2a78049005e2eac33f867d01162f042b5808f054e370c32c8653165e30c423981c91e4639443ad408f801e1a040268bff1836022c5e0856b02ba15d430e866881170ecc0178bab0a4a06c402e808b18663c6c7288e62811701740178bab03620ecc2a7852509ee33743bd82931bf2022a02ac02f03862eaa026c049005e2eac257804d00aa023c61281b103922f0459787731c8a1232047c05500fb01f402486650365015602a8c1a80ff019474640598a8205ca02ac05517d20134619804900fe309402c83c11d2e2cba02cc00f009a30cc02a807f184a158c340867f011e016428d408f895612bc29a846680ff00bc5d58be90a9a0efc1018dec80ab013402a8563011e2e54086811080ab0134619802f175612bc03f8c250a4a015478d877b0e5604a45ca848d05221dcc5e04129809a01fc047c08f165e045c088cb7b08ca19a2047c06f1d4501560268c3300fe30942a68049095e0f2c1e28b2f181e01942118f19084a0e846178c2b16ca12341aa8e450ef62f04395823300aa062a03fc00f0d0219fc29b851b21d6110c02c84970b1a205a02cc58d1021013602482bb009a04fc612404d86ea2e540248c1b005e2eac03f8b2f1b862f040d8855100b201341e283bf181e2fa42118f19084a30bc6158b650b2608cc753404d809201fc5978dc3178200bc5d581b100ca149427b877d0dde19646188ef9009901fe1ba8b950222306a024cbd500922cbc08d8c1a80932f540178bab06020bec17f84af037e012402f806300ca01845b2823917822ffc5ca82af045a0a5c0478c33092211ec524404d9d3a2dea024c07f17820124338818902ba075c0b9404980fe2f04094804d00fe2f04094818902ba306c3408c25077e2fa402486728253306c5ea812902ba06240b9851d06ea07140ebc5350cd907165ea8c33005e2eac0df8c251e361df43778599168a00dc6fa4189801e057460d802f17562f540df82f505f60d7434083010cfe12bc5ff80a303120714244856f071a0ab428d81dd0ce614ec2a08c25185608745f4820d0eee27fc15e8a0a838b306c5ff80a3031200bc5d58bd5037e07846198475216a27120c4cc1b17aa04a60898b948147003c0ae86810cfe0ecc1d38c2517d2159429b851a80ff306c0178bab17aa06fc03f8b9502522ffc709841f0df21bbc0514129801e2e5402c8bd5052e0bec17f8181055e1a0433f81290ada062402685871132146a0c4c181183600bc5d58bd5037e1a0461281e90ce63414404860917d104a65ca8181183600bc5d58bd5037e12bc619848d08f21dbc0f48e9280ff06045ea82fb05fe01fc37d875702520dd461982b10ab60a64338800f005e2eac0df86810cfe1dbc2b184730c7e181c61885350a361634404412997aa306c03f86fd0e821be4377802f175606fc5ff86d5014700bc5d583ad07660e9c6078c2517d236fc78c8b4502d230aa047c02f132e291c0268e1e8117159c33f867d0ca611cc1c883b3009a309203fc02f175606fc03f8bff0aba04a40a18b6480ff00bc5d581bf06ea30cc2ad8189025230bc2168b6480fb06a40178bab00fe2f540e281ad00f9) (q (ReplayFast.packedGroup 6 0x2f3410e8415041a0ff450b405b83862f3c02f854b0bee016c5e6405f979e0bdc2a58e7c806715d40178b1b03e200cc06d8bc680b3012c0e380510006009c0ae857500b215c402f866f06ea044c5c8405f801e1a0430e40598c261bcc337837502262e0a028c02702ba012c2ba8003009200bc028861300b207540c381730bee151a02cc0490006012c013805900a2184c01782ff05ea0a24290815d0aea0bec33d867d00be2e840e3810d00fa05cc29e8c13011608344c289f913f619bc34290950d8218cc4f789f706a633ba03ecbf10a9e3c945f883af0aea0a540178ba1011e059a02fc05900a2184c017852107960ecc1e2805f173a044458f8bed038e3c645fb85f117f2152c1aa877d0dde08340b3405f878a0f2c02886130aea1dcc02f807d181219bc32885e3044901f603884231d462ca202fc5cb02ba05cc29e857500fa17f202ccbc903be028c1df80651d462f0a028c15d00a22f240ef8bd1077e05cc2a08bc280a3016402f815d00a20ecc1e283bf018201fc08b812902e61bd40c341298a8214ec5f14117981605545f340c1877e0f141d9815d018205cc08b85410aae302a08bc57903a9030600786810cfe061c5fd8bf90a82381203fc051076600bc2a5807f030e2fec5ce8465038e2dbc1aa8dc70d5501fe02883c502ba05cc03e8c0b0a82075203ec30105f610946e08d0080a305740178ba1182e149403e81d5030e2f7c0b98423006a109429d8c1516ae304c2a585931c5a1e54377805080fb003c0178ba1038e14940ae86810cfe1504232851b16e6152479286aa80b305741e583b70786305c5f8805917bd017e0ae8b2316560ecc1df8b1f00b22c72013c04b0aea000c024802f06020bd417f83e1022e07b402f807d00fe028c013813f162e2c8c59583bf163a150423285f701820a1c5898b27161e088c094413f805e0c0425882f509560bfc25783cb07862e8460b8bdf0a8211942fb80c1050e2dcc6098223167a04a613582111309028e5e483cb163501fe58c83cb1769009e01782ff05ea184c144857503da0f8417d8027162e2c8c13683b301462c7c1ba82af162a0a5c4d14027805e0bfc17a861305120f841e583b717422fc4013810d1a2e01fc37683750e5637cc5c4405f809615d4001802f022e07b41f082f509560bfc25781290512269c030813f08ce022c4c5815304da017c58b4153805e2e6458d820d01b62f345e3840d0f0104fe5e886a7165504a6001804b07c215d4017811703da19ec4e4804905f60bfc3098655056226cc36086c3138e26e425c830d1ffa1f043689004822f000c017804b0aea33da088c10d0766035a086cbc904da305a06bcbfb04da2f1203fc2ff05f60ac45e48bb500fe3062051cb2d005e2c5c58d82fb05fe2c64158807f835a1e3a02fc11b1741012e025805f0092000c33084ab095e294433f868100fe00bc18082f505f617b4086815d209a17cc361821d0222035c0518b168223439c0bd410d801e19fc34085810a35028e01781c103962e6203fc00f21ca01fa030c02f00c22e645d3826f16cd01865bb826d04e22daa02fc00f00961a0433f84ab095e017c030815d0aca077428d83db0a6e11a2030c0490006017c17d82ff00c2196c15840618cb601842578df50016003408484890f1a1624046405f8146017c0438039007a09f206bc1bf03562eb2051c2fb029101fe2c28e6e809b00bc5d4826b16f1012e0018bcb00962dd408c8c108097012c017804d03d201760318e9c809b0234025c7971649000e024804d0006012c03f8bf501462c9406b805f005e2e8c0468e8d010e06a40ec8b3f007a2edc1058be100ba3d04376872b1aee1eca06bcb5b01462c9417d80cf167e00dc6fa814880ff012c02680030092028c592842516b601fc0678b3e8147304406a8b3f022e0d6c2778e5b16e9012e086804b027e000c02486630cba028c06b83cb073630645da84230a9a305471f842681af0124086802f009a012c03a81eb027e000c33d867d139204444e5404b821a000c026804905ea12ac025842301ae019403f835b09de054404380390281035e18082fb047604fc01782f5163207ac594822f0bee087409489828097043400180490096035c33180a307b2061c399813f005e00f40a98b9d176215dc3be877b0dde1cac2cc87ad16722d4c2078e2282a7061c01e8733027e0ecc2bb877b0e563b1c32b408f805e2e84106808e81af022c0c3408f8d92061a025c10d009a0124399813f0cc61974051808f0ef61cac6fc804b177e30645fe87ad08c62d8c0a18b92809712bc244813f0096035a09fc02f038606dc5cb404b805e023c3be877b0dde1cac0258b9d176216643d68b391d9a2d4a025cdf90096377c5da404b805e11d473183e300962e5c74685991669035e01781eb01ae2c7c5918475138904360018049005e19746e980d7021a054c09f8b17165a2c7c292854d07b238bc591877b08ea37e46fd413f800604340a9839b027d054e18082fb1b820b5c112413f821a060409f800308720aec024802f06020bd433d867d06b613bc2fb82d705ba08740a98af515722b3454d830d01fa3c1a0a9c153066a38d41ab87210e521f0c38f8def1ebe2ada0a9ca8720a62ab209fc049009a000c32e84390cf619f4257848915de2bb41ad84ef15920dcc575410d8cfa012402680031ba6) (ReplayFast.packedGroup 6 0xd5c39087c303fa37bc09d41fd83ba06dc15d80d71afe2424785859d03c907b644288a5122e09648418d7f1209035e0ee82d701ae04ee129883081af077404282dd039e054409c81ab01ce0aec0ae815b01ae184c31286590cca38d40f081eb00ea419c39087230e4a1f0c6be86dd1bde047407d8e471212210c1d5890481af0cc40ee808505ba073c0a8813903560aec0db8e3503c2419c39087230e4a1f0c6be86dd1bde035c0ee8085039e054409d82bb04a60794422884b0b3a3c2a06bc08503ba073c0a8813b01ce0aec28a85110a12057428c815b03ce114c0f6846703d6164406b41ed88a60574006801502b601d4043811d01f639e4789846683cf24244788ecf108507960ae800d002a056c2c681eb010e03e41bc84a883c3094c42741b7810a073c7748150836700047a441ab8cfa0d3c6c94085868202120c3c231045e32f207cc44d1f250216042818705be06cc07c81ab0ff903e604281b301f2073c0c382df05aa06dc0d5c15d02b62f040d58baa836f19d433d867d02b6201440e8821102e202418984b904b20ce45868bab040e083438a901283670d6c0c3c08505ea404207cc08505b6061a042c1e1010902c6260905d1e6502166c9831f06360c14006801f02b6006c058808501f206dc0f281b30f9e201440e87fd098a130407586eb0f820d6447241e5810a05740ad835903cd06de00f800d01f205740ad8251036e2382042c00d002a02140f28359214507960f281dc83c70d040f0c3211b25077e18e800d02be056c00d8f3f085504363718d7d021907760ae800d002a056c0edd02d2145045e261811683b3114405c41d79e920fcc0009041026e37aa0eac63d053d073e26181cd8d823d320e5c2d70b2219ba0e4c00d003602c42e3905a838b18946bf41c3862242920e0c489091618cc07d8e18837f1f0436881a2836f20ac07587d283671ff404e87ce834f117c1428c4701aa32420c5c0a1013e24fa0c4c3b91ae21ce41de8c64830f0bfc18d802f206105f611f904d00b905ee25f809f04f102de35780b682e710fc27340198926138a009c019002603120b5c4931ec905a61ca848a82b30cd40d1415588d638c4233415387aa19ba09fc4531c6d04a619a811b860e13048524117888e13c2089c5950ad200a2088c37d0156105a086c4c51e66026c2ce8418801f003c2d740d7801e43aa062c00f18b50306007828e8147003c0fe408f801e1872045c00f208501fe00790c080fb003c2d84071801e3dda030c00f2069017e0078fc280bb003c062405b801e1aa202cc00f1ecd015e0078f7080ab003c7904051801e3afa026c00f0bad012e007864e8093003c7804035801e3c3a019c00f1b7100b60078e668057003c7074029801e146a011c00f0045009e1688dd4804b15342908576800712e426c82d8800300040128027009615d400181a91f12018c7584001804a000c013815d000205cc2a0804b0aea19bc013800100661dca000c00f00520094028802702ba012c2ba8003005e1a04258867f095612bc0008c550a9e00b401580350ade146c304851d00c238bc023877b1bf2118c1c88b7d00ae069c07080c5169500d60178b990cde119408c8b668057009c0148001095e12c401784ab18aa00b4001804b004a01442ba82f505fe00ac3198489152a30fc337402b801e009c0148001095e12c401784ab18aa00b4025805102ba1a0433f8ba90ade146c28e802a805b00bc239847508ee2ea40f08b7c8003003c001804b004e0094028815d005e1a0433f82f50cfa0bfc257852500021504232851b050e15242b7857b09121df4377802d134e2a6c54a816b032e00c453e863d16f100b6007804b0a4a000c01380510cfe1a040ae80250002150428d84650ade00a4016803508ea00aa01acbc504d62dba016c04d17a50006007804b0006009c012815d0aea1a0433f80010a7a146c2b7866e8003000c0258525004e00a40288575005a2f345fb8c290a9e38bc136877d0ef61bbc6fc866f02d6118c0008b8d072211cc0f0402d805e0bfc17a80030512012c292802700520094028802d01ae01842a78e2f008e1df43bd86ef1bf205a42318035166e2e040708eb6806b09b408d8b9100b22caa016c02f05fe0bd4001828900a208340ac89f080530094028804b000600bc25884ab095e2e845e48525038e00d45f88e2f0efa1bbc3558b7308ca305c0868d1702ce00b459e8413005100d60258003004a009c0ae857502e61dcc2a0866f006719441ba8f6f04490096028802702ba012c001802f004a2e845e48bdf038e00cc0b980350efa13ca01ac02f174200d45e481c70a4a1bbc7a0816b00920432019c02f17422f240e3852500662fc2024c53b00530834609402580a2009c025800300920094014852500aa2f0c5eb81c70a9e38bc3be877b0dde37e4355846302362db45c18b1d00720166036808680ab01645e281c300a901660e386f30a4a01645fd8cfb0efa3c6c32a8bfc80b3071c02ac525006701547174029805e12c425584af173631542a7802f173207341518b9f162e01745b3402580a2009c0258003006600bc5cc81cd173601c40ae817309e61df46d68059004a00a40438b1680b300bc5cd851d1cfd00ce01380510096000c024805900662f0c02f8bcf00b6332c59b405f978600bc18084b105ea12ac2f885e9178e))) (q (ReplayFast.packedGroup 6 0x239c2ef83f3090a3a14088829188ae017a06bc28d09ae0d841b2847f0d9a1d9427184b9001e1f243aa86d101ae247419a8def034622ac793888a81af0a34109800f86c20d9426b847f0d9a1d9406b87f5001e1fe47b684b71f921faa007c4d706c20d9423f86cd0eca035c3fa84e3096e003c3f5428d839e1fc41468fa512310a3e07380f501de048407d8060851b073c26d836506c2052c13c88c9110e0cd40d187210e9611fc07d8f6f05170934432423789b60ce431e80fd046e0afc12c8da6850f22d446d8fe911cd0a160a588ce85031c24203427d8296232213cc1cf00d107ae1b2836103d5073626381cc84e30d7c1b1875c84df19440fe426d87123872135c6b70bbe1a942258f6109e243542b68e72848712fc0e141eb83d61d3209ec07b027909061af8361072a0fe473c8d330702012211dc25d1f51079e1bc81e70c263e04254859d0a3e37aa11bc36506c218f4241422d9d1240aa115c6491c6d088e82287ea84330e543f741b99a4e321c0dc8d14808307e41788263043a36440208022842f437457d421184ba0a2a103c1db1b524332101c1f9009a3fb43ce4053897a014a100c31d212907be0e984cf072a07ba0fec1d3099e114c2448e3703df0e7c0008dcd07ee0fe400641eb86c60d943804091868a02420f3c4cb1fa6117407387bf201215fa0f2c58b089a0fba035c06b0edd078e2df8da483b712dc02941af80d22a5a0c9c59700510036006819282bf00340ed4113801a044a007c00d001d030600680c081470034051415b801a1832047c00d011d022e006872e810b0034045407f801a01fa03ec00d00f901c6006807080c30034030405f801a017a02ec00d00b9016e006805a80b3003402c4057801a015a028c00d00a10136006804c809700340254049801a012201ac00d006900ce0068032805b00340164029801a00a2011c00d0045007e2ce8fe2801b007c128800c803f02140f2801e810b02140f28202810b056c042831d02be08742ce81e3103a06bc04d8f5102961f3a0f2c205001906be0af815b1d320212087c10f1a1633d40d78c62835b06b468a41b19a4e342c0d88cf48327023c0c941d388a60e7410b4193899e00cc6bf40978bc6114c1a58f6f019633e480681050202025c2c6801f047a08fc317802303260bf4100808f03ca184433786690052074c1c3854708ce17dc23041e5811e0dd4321843703ca00a204bcf6f020e114c04b823c83cb0e1c25440979d42025a0efc6010b2a180a01dc1ef007607a20edc4cd0c4a1aec7e285b50b521a5433482f10b0214ac01441d988aa12120e4c4531e11002e0058007021107164d7892d13b227540d5c1e71e0503e626580f8830f1b040ec411189a6044200ec4bf003905a615f905282c3152c1aa40b38eea02ca0aec4cd0389004e005801281130cf404440598bba01620a3c629203102ce2b58e9e814701c405140b1860e3c1a043c533217101ce064807280b71acc02d406788a605a2018c6af211d006e1a186b50481005637484e2801b081c006814b03bd00367828207001a056c00d80150856087c1958329013606dc42c88cd0fc2131437587c108ba184c059824b0996079440640159e0a081c0188067065e056c2ce815d001a00542de85bf049a21a4430830d097a1a3412a87c110021b441ab82bb03b5019e2ce85bd0b7e019c126886080cf057c0b0806706060ca409d40678cfa00040fe824d10d20c3425e82550d1a20043e0858f0da23ffc85140318b3a3c14103815d001a00540ad801b10b202c404d8219039223347a882110fc222e4125880d03d6021c1d1858f028e364c33e88d51cf600c42e5822f0b9e019c5e08b97176e39f42fb8baf1e2640ca018c15d00622f042f48bba80632164125815b045a061c5d58b65184a2dec617842d0a4a00c45ff873d1bed061e2f485f7181210f41114147828e06ac1978859097a057446a8187044705344634187887a1cfc1178231030e17dc65d40b18b3a081c0af815b04360cac1948323119a1f8405888768423026c0578f510fc107ae0ae815b03d6163c2fa85f3116601ec21d8c7c8393081c195815f02b604d42de86bb0392088a105c03f00d1081e00f808504073d7412a8251106d07f619a833310d9078e33d81e283db185c30a850283cf1b8c3b1816a83c30a242a1828683bb18cc71b413f8c9204fa08bc6c1022d06de1a8813b839e054209cc6c1088503ce1868f8f0d15035e25c84e2803f077404281cf02a2035c46380f305ba21dc16b889504b2073c463815105760574006801502b6133c00f81390356235426c833920a6230422981c108ce3c4c0438001046e07aa00fc895002a007c0ad8d7f1182042407e8493199a33941388cde81e70b7443b82d7112a096415d815d001a00540ad86130cc6196433286a503d6235404384d90672189446684b9099e366c82980e711823bf422983d70381035e0ee808505ba073c0a882d705760574006801502b6035c09d86630cb219940f580870c4a38d426786a5036e3bf40f0833506ae094c390883101e6210a0dbc37907be437c301413b9f4a035c04281dd05ba073c0a882d7057604ec26781ec827702140e78151099e06dc0ee82dd1c6a035c16b82bb03c20cd40fe83571afe1c8439187c31afa43ec09d863d03cd07f60ee82dd036e38d416b82bb066a) (q (ReplayFast.packedGroup 6 0xc4c02e87f1001e052c46482c500de241c24a88e3019a01842c5844902223d8c48c8335032a16742fe4111839e172c2ef891901ef136c82440cd899e0fcc82083790882115c20b8111014e017c1cc877880df073c01887f10296232402e81931226133c6bf84531e12074c30988a7011e03cc340828080bb00c40e787f1026e073c01887f104fa073c018805d066a0ccc48c85e110c901760e78031037e23e414581cf00621fc407a80ef001e0d7c1b0805d0696328401981c1120e1254471837901ee246467e8f9500de319466180cd194d03de01881cf0fe203d4077805d069632840e0890701ee221c11b88a7010a05220e0c049029106fe01881cf0326244c3f881bf0b4a211c194859d1b220a2a0dfc031039e064c48984bd039e00c43f880f7110e064c4898195837e43220c9c1cf0062084c3f840318062003c24b84930fce1fbc229819304561fe20c9c03109b2003c24987ef08a6125c3f38f090fba0ce410c8e371cf218cc07d869f0f921f2c387871f053e076c3ec862d044504fe1ca86a10d3e172c319822c814f029c0558022816f0e7c2454031816e003c0ca8031123a125c24988e7027e242a018c32d0062124c0c9890e832b02dc00782130329064e1968de30cf6133c22981fd03a6373478686430325065626c814b119e0cd4249890b08a60684784888b11560b1412c81ef038102de0a5800f016e124c24b84b91f4a23ac48788d7099e114c0d08f09111e22bc16280f30c26119c1bf825303fa074c4288643014502de05b800f06be052c24988c3032a125c46f858b099e0dcc21c843d11e60de41f983e5082a2c240ec81b3872e00d20cac30d066a136425c867706ca13ec27a84ff06c61c6438087610f6a1f1c12680530d1a1a8412985d11f9e3a0a05bc00f092e136425c867706ca0d8c05b84e50ec21d8c3b687191afa1b4417582e50d16184c267845308d603dc0ca84d9097213943b087c306c60d9433b871905d6077434f419590f6052c0d188b482a743141f2837b00e102de21c80b7087a114c46d858b072a04f6310848b07ca00f40a18f91009102de22981d6801f003c0a981eb027a06540a58679097202dc26c836506c639541758cef0c6606cc25c84e30ece1d14229835f06c20f3471b88b4836712e41b283630cf2136472a82e509c61d8c6be868b0eda1b441758cef0a0213ec27a82630f321e9c30c40b78972136405b88830296098c46140b78cf213640d988f31d16026c05b41b389720d7c1b2836106c6395427187670e8a0f3446f835f05090656007819504de242a0cac153029607ac09e84d902a609bc46781b311fa12dc131819511160aec160823b115506ce19a81b301ce03dc44581a3058a1c8439287c30dba43ec090863301f6391a0d9c4d3036509be1098152827b07ac0a9800f039e241c0e7813d0342221c15f826f114d09060cb802883673f340d9415d9e920fcc222867f000203e401a83790b0504f60e7827d02ba039c0e7827509aa09e4443867b08a612cc1838335039e04f412088e284eb0cd40ae80e7039e244c18683570e4a1b7409080fb041307bc73c415d839e09f422984cf0cf2073c19a815d1afe068448986131e12221c18688a706ae03cc12c8723093e018436387051afa3ecc13a86890412211a140cf4900c107ae7d281530426073c1af8363123a246425c81eb120210f40a588d709ce094c3b188510e8e0ca42028407049a167404d8d9110dd07ae007890f02a6084c48e81a1111e114c26981cf123212e40a588d71e1222bc19882bd01e63c2c309859d208e119c37f8001082106de22d810101da33ca0a9c00f0fde073c3f88153096e12e43f58ff90fe9054e0e787f102a6136433c800f06be0d941b083631caa138c17587671c9e1d142e583cd0fce08642248ebd17d610f43f541538ff204ec007801b0fdd01860e784b9097a23e2007c28d09ae003c07d80fd00c21f741a381b70fc63f5c3fa867709723edc16a87f903d618cc674815306261f620f5c4d706ca0d8423e81eb0d9a0bac76f41538fc60b5425c84e3097219dc1af836506c20d8c3b087630ece1c646be87450d16184c0a983cd0fcd054e1af836117de054c5ed41b780c206da0cac36506c6138c0ca876105ce0b9438c4061851a003c0a580fd01f6135c03082811176084c467867709720d7c1b2836106c6138c72a87670e8a0f3445a828586f22f6a140c0fb01fa018414084b5097203f407d8285042623f445583471e4e222c1af83610d66247419a81a30e4e1ca43a2871f079a139c473843906f2162c2be8bdf044e0524148c29109090a1685b8285111623f4455835f06c2403c48e833503461c9c3a283cd11ce0de46a3428189ae0a02142cf27017622aa140c35f06c2138c3b38745079a0a04793889f1eb6226a140c26306be0d941b1887f10f60de41408bdb1ca90a061af8bdc80c3135c25b80b701363a2c140826310e60d1c25b826301363a2c26780a100c220b2140c09b099e225c1a380a1107201867b98329028203bc0304263860e0b140cac36506c6005417582ed1ca9035e15982b504c6065401140b786be0d8c25b843d0501003e146800f06c20d9426b847f0d9a1d9427184b9016e084c14240b7851a0d841b284d708fe1b343b284e70872138c25c84b7001e1d443a2835f01ae19f405b88fd079a) (ReplayFast.packedGroup 6 0x1aec19585bd04e6170c30d820280fb0fcc305807c8463054410980c0845f02a401140b988ae02e2115c1ff1d860312114c4bb096e25ba076c2cf02da09747c380171d56407c0fd80ed0045089e29381e080a740ec6d480528447181c2e785cd03c307847414219897213943a98ece83a3074481742158d821dfa105c58d0cd507be29381ed8c321e940c741e78cfe37620ecc67f03b107962d381e18f160782007c00f03d90016007800483c3003c38d41d7801e1cda0c8c00f0ee1063e007873082e3003c362413383f6021202bc6030b3a015c0eb40d9863a01ba060c1cf001502d606c8c928163089c05a8e230f5d01b621a843320520e641fb808f0066436a005c06d001602c40608ad681c30de40f240c1a01a094c51440b1801601b456b824d14dd002e0b2813302e2094c0f0834b0972032c7b78feb201a178c07d8255047a36ec317898f030206440c782f30212280c0a3800b01c20b0407980b10282184c4fa8fc1018232d406241e19f4a078412689e483c312e486b824d04aa299c539899d066a014c3b1876d1afa1b4487090c90346184c2ce8f55147906961a38149034a02142588301207905c60b284b900da05c47f5900d159e283c21e8ecf02fb169405087bd0f7e1d2438f8769081105c67d2806d14aa0594099822b001e2b6c19d8efb117e12e433b8a0f21ae2b3c029843d0ec21d8c39f87c31afa17342e7869f02e22a2c189868d0d16168430a87310e6e1dc43ab87410efa18fc15f82590e16092c118822f045226f4012829d0e2a16341c98c0317e610945ac417195b60cec50790d7159e014c25c843d0e7e1d9c36b85cb049608c44de81711fbe03720b8c07500f6082c81b8ac881cb07e4194834b0bba3e8c0b8804d047e05f40768fd504be12bc07240af815e3fba0b2c06d02c90696042821507f240f20b2cad9049a29c48068253145504ce0a8806d833a01b45818133160205940a5897682cb19dc2608319201a01a45528a2902ca28a40348aa503c22b0c0d2825113a5078672f86cf024e0ce412c82bf210242c20d2c2f305e2421c71341658d861a4403789d302ca2b0a099c06d14de0d041238a290402092c4e9406d82661b0c11e8dbb1fd640347b785e305e601b4348806f20be0694165850b0bf504ce0ce813303c208dc1a086c30402052c0f384d903de10e421e843f043209bc533822314bd09be19d826f0b16180c300859d0b961e0c799426f8496271210cc96f044625a20f7c4d9097213943b186e303de25247818a3c83df12e426c84e50ec61b8c19d873f0b9607bc81d824b125107be6be86e303de376c2628d851e0611747998ec10136039c29c8a9c83df40844b741e7843229ca0f0c14b046e079c1378439087a10fc0f781e11b1e3d3c309859d048e299c7c08a5e84df136425c84e50ec61b8c0f78f851e0627d20f7c949048e24e20f3c1ef14e5078651081e7143104ce0ce813303c2052c4bc41e183c22c1426c84bb0a5a2a9c7788f0283c310f47f58af682672c14538833b09b2052c4bc8237154e081c7818af70dc21b0c09981e084c708c406e4237868208b636187f28457094c86c42238b7e37a210cc24b13a907be1238a2c83d7162c57141e19456091c53841dd80a201020ebd07d0d1d06fe191816d04ba078209dc4b90006007c72741338f861a842e59020822316ec7fa40cd89821b843da88671e6502e6077904080df1b0c842405d86164012007c00f00ba04ac09d405d80de01740078fd7017203340ce8493092e243c4758453022224048238543208104467eb81110171033602e800f09760d941b18fd7017219dc0938e5500de0674066811112023d24000844103cd0446007805d097610f413840b980de067448e406f80ba003c25d836506c619e409384d91caa125c03786eb1cbe3bfc3b1816b01720ce40df800f00ba12ec03786eb05c604cc04d813101ce044426c836506c63bfc3b184e5087219e409387170f7e3f5c83681d70f36222c200887e83af003c02e84bb00de1bac1718133067213641b283631dfe1d8c27281270cf21c5c3df88ab0802227a0dfc8df0392226a0c9c62d208d02e60df836506c601740078eff0f8e136435085cb0d3e18cc25d8679024e395424b811106a21d8c27284390e2e1efc36181930c26117405c8286837f0d941b1805d001e3bfc3b181da8327017400784bb06ca0d8c33c812709b2395424b806f0dd6397c08886c30cda19a416d858b10f5044602e84d9001e12ec1b283631dfe1d8c27284390cf2049c72a87c7022205ac24b88c3116a114c7848897067204fa088c05d09b2003c25d836506c63bfc33c81271caa01bc375872306160cd41ab811909d1033602e84d709b2243a037c00f00ba12ec093836506c619e426c84a480c3057c2da85a90c9a190c014405d839e01bc0e7800f00ba13047eb891280bb073c1b1836500c2246433c800f024e033438c86e1001e073c034805c819b073c030891909b6241c0078069110e397c370831108a619e40938f09114e0ce412c8715039e018448c84db120e0d0404b886503ea211c100824b103101860e780610d62244a037cdff001d01860e7806f11f23e74030886480df003c0e7806f10ca0d343b5884680df073c030c19d049a232202ece5f110d00c61ca83f3088210ba007c031039e064c4898069110e)))) (q (q (ReplayFast.packedGroup 6 0x5842248aad00f601ce1e8840304c5013602081e70b7201440269016808307e41a383291b22206c0528073060608e4063804081933dcc26781a502860324061805f00663a3a0e2c05321c501861a382d104ba3f941918fe7009633a407d8079023e039c117405380a6052c030418b858609ca044c0fd0551018600681fb0012062c21e86c319620d043f9843d09ba01844bd893f09ae0864128898101120712030c43d096e0184371876302d6139c24b844915dd07ee25b8275092610f426b84e10eca1b743b186e3063a003426e834101b21b0c11690951ef6071415d8079024603f44b090cd1509014e0a58052831b18f4240418383060a82029cfd700a50226190909480a710f412f84b709b2124c27187610f8637bc0fd8053055a097c0fd8089027f41dc037408989b2124c25b84e30ec21f0c6f7813f0112091c4994089827e12dc3618f7f0c660b540c6821f0636397404483771f9618b413d421f848e24c209fc4d9027e1d644a6418d896e13647bf8633031a081e123893c831b12dc27187631afa091c189868b0c26092c335858d1241014e25b84d90926138c3b087c31bde1d8c371818d025e014c77980e70f36281a0fdc43d1b5e097c1a080d9201a136424984b709be1d843e18def045a08040fd8943049624920fdc053040e2a0a0b7c221043e0bf40fd816f010a0aca12fc00d04bd007e3b087630f8635f4350801f0d190ab64af82191265057e7e2815f0b6a16a402542ab85920b144d441199cbe2a2208ac7630eda1b8c36884e9022a0b0408c8abf1402219c00142a980f20b0c09141df83be24da067c0cb019d0a6e8058122831b40ec0c6429583a6023a145c251138109960198140841309944b3418d9cbe3c444fc40cf8bc63b72030ce5f1e2227ea006c097019e0184006818d033a29b20c6c00d09b2052c067802100c2278c4a38ef3027a4342030c061001a052c7eb90e8820b084c57f406180c2052c0064061801a067401080cf0d860634082824700c228920efce5f13e506360108009144e25d40c6809d1965041600680cf0676091c26c86c3004224dc09e8a17087e125c8488ddd093a184c319810513e505f6328817c831b125c09e8ae8819f10f4067417d85aa0e3a0a9c4b703bd033e0108209096e0034067801b02a629e4142817d13d5054e00682090042033c26c81db0ec635f40a98ecf1de6052c4a64153829604fe497805313d1033e010800d0036033c09f813d048e03c209fc209001a033c01084d90676076c3b087630f861b8c09f814b031a091c0a9418da1a6191a0a9c4971269033e006801b0042082427387630dc6033c0a582470a09033e25b833b0e7e12dc7bf86330d86114c2468f09031a033c0a98cc8850b29e476789ea8507261476789ac84133f5c006410585b619b2006d0e3027a00042678209217e028c08283f9001906c61f981b0804700ac01140ed865203b2017c283005d075619c81d484073fdc101427d8d06030213ac02104dd075607e81d484e30c34185897284cf0ccc19a8a6c82770c3409d413d88a60e54224858b027909967888a14845f18b475c422595663b3c4fe421b9f4a29e20efc2191d9e16942508d7283bb0b0408a41d193d22934184900480c301847e241c7842605420ddc27521f5067e4ef80a114a505d68818a5a82ab136414286a0820338d400a400d83a60032062c65d091901ce0fc8072807305b479a803903d2018c06280a503f900e601c80172039033e11290ec81471a0482540998132400405140b5a15a036c0698c488103020401940a3851602d40dd407383320c0c132819b03b9012665f80d118bd0086024831d043600840fc86911bc1008610d8049063a3dec10d80cf00920b7c04682db063a008403985870b02197c33280a308b209f424682fd0286055408085f520ea0882080c1a708c241cc2f3821c80e7012416f808d04360c74842819f05b6074c0e88175214e17ec039810082eb16b40e3410183a617542f58423011e206c862829b02020e1c0ba41d18c06077c0e3c07f037b023c33441bb8516331a01ec3e507da00f424741b188820a547e341ad836206b40dd81c719e106e60dc81d118c606f468541ad835a341a080c31d06820524080826704e1086e361804883fb05b47df8d8c831b050c723402180921b0c01080cf8b1611241ca86010c0643142ed80508043435c02486c3063a033c1ae82f905f6114c26781d31b9a0fdc010808f026e119c0c6821a819f01243618001099e07f403f8dcd0cbe17ec21086028133026462480d51925026606880cf1885008e011822f01310a9e4b38ae121e61312152c6010bfe160402842a38c56161c339429f8b3a0c8c7c1429b83a6028a056c385015a107214cc3f3088a10ba119cad5152243344b341538466344a018c445072a162c0a9803080930124871417582ea151a14bc16d1af508ee168823a809306840244285a2020a1214ac5c50b6600a2146c3f5006507460e881b88517034c0678cb0805f00bc8124287866a0a1619d8f4a80933dcc0fe804904110a0622c848c81c70b041628a8480930ca40808105028a050c02480e300560294813427d88b21842054c0a902de087a13cc307209d08be052822e84eb18cc0fe427383060a72138c02b060504fe224813e84df08c412fcfd7018108c60e782308407) (q (ReplayFast.packedGroup 6 0x25547fb8052811300340028077003e0c2c044849300321d8c3b686e30da213a472f900501ce02445518ac11fee18c45138211059e093c4e84091867e1584319804105760aac31286bb0415022657c83350386010454e401f84e2007c4b7897512e6135c2498019066a15840018763002a18f42ce8d7d05920b144ad868b124e255430990891eaa251c1228936803f09c404880190ec61db43718d7d0da243dc72f9005003e2bfc5518ac1219202641078a26803f09c400c876d0da240143b186e31cbe35f424984d7066a0cfc2b08e4f059218d431c809301122afc00f8114811335f419a8e4f012602640448a25139e09148448a6a81130cd4727800301121a2c2c9883f03dd02663168024812721f455080030d16164c0f7409191de2be457b84d9066a04a40488abb05821e64079904907d61c8429385930f8643ec31b863b03d902460948a9d0c5a009451080cd0f8643ec3198089092e07ac24340899eda000c3b186e310cd01de0028077097643a47eb896280ef01dc00280190ec61b8c04486bb01763f5c048408980ee00643b18d7d0dc61d843e18005011208dc56a896315a637bc22e8aaf0c260094049404f8cf20cec7bf871d0c6a18e4027408980ee00643b18d7d0dc61d843e18493000a0244361808912ea25cc4aa8def0626256c34580d905aa184c004866d0c663dfc4a3908901960262044ce5f15462a846f78a7f01b20222049cf851419024608c896281133e140ef4077800a003412f8ace80e703ac7f94053864e189c7a982d104ba16d42d48fbb0096082a026c33b0d4500e61a3832903f20132012c323068e0b4412e8eb920aa0a247f38fe5005e012c012401989ae0062011c3330345004e0648150800b3e94002400f866e062a002c00d000a0d4400781c5087a08c47af876d0da2008c009803904a628243cc8ffb146500e6071803920ce094c5044013800a003c011801304aa094c84489928027008c002800d06a208c421e8f5f0eda1b443b18d7d038a003c0098ffb049a0a12009c013207d008e002800d038a003c011900d06a208c425b80530582093452740539c4a124c26b8015049a0c3409a8a7880730c2418389fa80270ccc12281a313f5003e0028351096e0034007843d04623ed4129863d04aa071401c8053130e09344ee80131ff6281a009c2dd03b61d8c6be84b7087a44042e5800d21c2184c7d8801302123dba029c00f1e4e071201cc1db04aa12dc21e835104623ed431e8f27049a04d43b18d7d01ca265c52682dd0b1a43843098038809f096c0c740418d7602ea012c1331cb9007e6be830d21c21a3400a86130b3a0aec3d0859b1249003e00281db0eda1b440ac87630dc63e34129800f003e084c498401f83b61db436881590ec61b8c7c6801f026a080c4a0401f83b61db436881590ec61b8c7c684b7087a44042e58249026a16f449186bb1fd9003e00281db0eda1b440ac87631afa12dc21e91010b9600341a882311f6a18f4319849304a60cd426c800f020227b412682bb0592276c0488282801f001400683510462003c18681db0eda1b440ac84b7087a3ed431e8a830ec61b8c7c680c912b1003e00281db0eda1b440ac87630dc63e3425b843d2202172c006835104623ed431e863309260cd426c8015049a0aec164800f003e403451a401f8652007c6cc8a4100060d1c2ce816f0152029404280d6803f26b44ca80030b3a0102007c95112823664491400580a6007c25b800d0462124c77d843d09c21d8c371800f0412084c002400f800a00340298231003e3fdc25b84931df610f427087630dc604d41194005896e0034029823109263bec00f843d09c21d9436e87631afa1b8c57082a70eb228540028025001e2ad2012c0fd0112270c16e858d1e6a00e403a8613023e1a1c073829e801f0ca412e82d1068e01847f38fe5138603b47be867f0481001677d8493087a2b843ac8a15065212dc27087650dba1d8c6be8a9106261a3434584cf0b3a184c00281f91036010455a80fd057e04841a580e7046a0c0a002c4b709263bec21e84e10ec635f4189868d0b3e133c3458759142a0ca43b286dd0ec21c2c3b688d314b6032455a80fd057e096419b829d024604840c2804f00ee039c074800f0282001404d83f103ee02fc049401f838a00947fd8025038a00340298231003e076c3b087c31bde1d8c6be8f270449009600680530462071400f8efb0426076c3b087c31bde1d8c6be843d092608940638025211201cc3ac828a80e7124c0ed87610f8637bc3b18d7d044a42243b286dd131201e4163829a804b009421e819f14b2054c4ef402581fe091c24984b70676393c2e68f7f0c7218d431981db0ec21f0c6f787631afa08943b387450dae10f441a8a1313120c4c001868b0b42184c0e5817114161dec03d802500e503fe128824b13bd031e4f78759151d007e00680531df6007c0e240238192071200fc4b7001a08c421e81db0ec21d9c3e186d71bde007c01180e5148a0554745862d0136098c03c89b105ba163401c4023803e0ca4168825d203e3f941a38fe70096397408180ff00563e1c25881430045007e006823103b61d843e18def026a124c0648ab314f640340ed87631afa12dc189868b0c2a000c2d0859f11261d9c3a286d70ec21f0c21e8a45050e055412585cf136205c42c6877b003e) (ReplayFast.packedGroup 6 0x2cc14c404f800a13744918985135e26b402780708117022c0bb808d0b1606b2045c10f02f206e201fc005011609d42498a911f362a3c01f90d712a5022e12389ee808307640d840379f4a00da01fc33b097633bc72786350c72173401f4037806e00340208111046e010404590e31dde026406080150152124c020833b0972393c2e58eef1eb600041488eec81533c9c55940a580be3bb2045c041046e022c4b340999f7a06dc04c408ba1ae05d203ec2bb030501c60ae800a806f00dc002403f89b212ec27187630dc63bd481d84d90976138c3b18d7d1c9e19e4093831900061a2c0ab8226806f04ac01b84bb001a057403e80c1007e01c418c84931eca1d8c3718d7d098a3f443464071946601ae2df844507e600f407c8eed053201ac2fe40379f3600da01fc33b0cf20fec25d8127018200fc18c84931eca393c7bf80030ec617342e7863500e100fe22283f3007a3bb401f85bf01f202b4041403f888a0fcc509803f0d86022a027c493067619e40fa83150976049c7b28e4f1efe000c3b087630eda173431e85a30e2a1b8c0ab804f01be04c203ec12b040a00dc03e408380020a4203ec0c109ae124c77a40719afa055c345852703c900fe5098a1d06820c6c361807b087e42540468c7c807b176c1f981d900e200d41c18fac806f13441938697213211c401f807d006e38aa018c64520dd00b60d08230801b003401e835109ba0104018802d049a2902016c04109ba08ec005824d014a1d8412a89a1068e0b448468a790f8643ec3198dd519d20cd426b86a10b9608ec22283f3085e3bb43b980c3005a020c7a240a5816205ac5318f5b129900f6006824d008202945208f9b007902960208111149a02943b686d103a2017412a894d134205b405740a5808204441a880b114c6086c00a81930461022e2c5862d09960de47e3866907ca16ac2db808a8133111402f80a51dda38cc2db8112806337c40a8400d849a0034846804107f60c3425c803110aa290c19a80990032124c3b1800319de393c6be82530c7218d42c9822721c1026613a803d84a6276a018c04107f612e434184dd0476002c00c84930ec61b8c6be803d21c2184c293802500620cd44f58f851e4e253a018c4b92196094c6778e4f104a18e431a859303c100367d28e250062010400682c9049a293c4cb858d0132124c222813a813309d412989dc801b01041fd8e250062003418684b90d06137478583570b3a1c8439187290f861b8c6be871f21c2006400580a901323db424b8193148d02a600c827501522822018cfa5001a00c4198830d09721a0c26e804105821e6478580f30e421c8c394859d0a4e1f0c371871f0032002c05d84d9094e412487d84e5092e172c2a985930c0e10e42fe86190b161e7c42e81708177006413a89eb015302ec77781b7088a0292018c00d066212e434184dd00820b043cc83fb1e1603cc39087290f861c7c00c800b04ea02640548031143e03c40b940a989ba1a0c25c87990e521c7c00c800b0e461b8c02080a901773bac018896d0163125c0b940a989ba1a0c25c87990e521c7c00c81a10015029626983f300be3b2c218839f014d026629384d90d4243ec30386190f461e2c1228e82801b00341268a34801b3e94160830d0972419c39087230e521f0c371871f003209d404c800d13b63bac4a0400d89ba1a0c25c830d20ce1c843e187290e3e0064005800d07f609d41988f0b01e6149c12289fb10521364350822321f5026625c801904ea1374341800b013206ec521409989721a0c26e8019001609140dd89fa81271acc32583490cd6174c2ec808e8123096419b86d2811331e46b283b318dd02162c385b90c0501de03882a4802f05b46c681fd0a86005a039c25906723922036ce490dc1014e15f80731cbd01067d28004807b12e4864401f833a001200ac49309b20ce431e8041093633ba002c005007a007c00a84b9020900f601e8213003d00f60068005002a12e457b84930936126425a801f00a62b4c01e8aa11e4e2afc020cdef01fa063201ec335001a001457b849309ba0564162830702d21c84392872920922afc3e186dd0e3e172c1a3869f09ce18cc21c82170b16032414780b102820bc417980410196050c01e40419db601b201ec34705660ae416b8de7007900be36c82a8802b007c109801f000a0034020801515f22bfc00c830d0ec61db46be86d121c240143098ac1068e01dc19282d104ba009475c90550512289c0178245045629b203bc00515fe0c348028ac1003e2a8c0d182670072094c51340158082007c002800d00ee09bc24980190ac21d8c31a86390c7a35f400a8f27157d00562b08633066a393c13484d9000a0c3487090c9002a184c29385930576021444e81ec810b0c941a3825d1cba009475c90550512021401781ff049a094c4f14077866a001403b84930032158472787630eda18d431c863d1afa1b440ac8aa110fa29fc18690e121920d5c2938593055605c48448787147609142d34077801a09ba020c00500822b54029c14b003d010600f8005001a09bc00c87610f8637bc020814b155d0106064814b141a052c020908904a226ea020c14b048e294a00fc005001a007c25d822921d225d4020895502d2057c4ad401f80ee0014006801f011225bc4ba849300320cd42b0876d0c7a1b444ad81a30d76))) (q (ReplayFast.packedGroup 6 0x25c02780a300f607d46b680cd01f60c74028821c80eb007c0a88341007e01cc15f807501d615143b5859d007e007c0ae807320d2096415f83131b6e03ac83181630dc2049c0a88677033a04f4059c059007a0ce40ba4075813e41a437386d7087601ec06e8f971ad901ce0ae801f02a20d0408a81110ed6035c04b82010232092c05f403f800a00fc0738feb00c2091c07485bf10363d2201fc01f000a02ac0a883410ed603a4806806104960804064401f807e047c00f8ff9015900fe00f803f02a205746d78120807f007c01f809d00e500fe00f803f00e7034c7fc80cc807f00fc7f58073048e04c2039cfe902a100fe18a8127003e001409080e701d604b437086b1010619e400280e704a6091c07880a3020e00fc08882bb00e5019e04f80a10171007e002801f01c205fc033406d848e0182033c00501d23f5c12980e2803f3fc405981270622191c04f86e102f204cc00f810501e6034c12c816b033a05b403883392115007e1fd80090622191c37286dd0dce1b5c25f809f003e1ac4075831100ce3dbc0658151007e33e407d82bb023a01ec0688059021e2cc419c806c80cf05441a086bf06423dec15d806701f6050c08e807500f6069c224815880cf052405e80dd00f6019c0ac401f887210ec00f813d02b300f41238042803f3dbc0a8803f0bc608f435f801e826705e4083815103021afc190909d018f05640998251018d05661238158830304c412380d282ff36bc0a8417982a240341a08daf0262080412580ba81673fc4059811f1b5e1afc19080b902f24274128816e82f302e4050830f033a02c433c86bf06420d0408a8259057e0ce412380991ef63dbc0658cf90bc608f411f80fb015e060416581f308760a742fd870d0b3a1d1c36384a3093e10220bbc4bd032905d638a831d1fb505b633c867700e100ae0b6821d1eae415c0154077810a01da036c127057e09640368e5e82e705c41d78c7e82e3022401283c5075a31ca012c3c9078e0092044c0891aca0f2c1da8d5282030cd43e6406981d201a4080816901ad02e60e780b882df052c054416b81d6368c03f4161889e180a0acc24b018501fe12c80eb2151014603f828100a1000e00181ae82af000c3204155800626fa0a9c0031f3105060018e008277000c6d841358006228a099c00313cd04c60018a748243000c57d411f800625f208cc00314950456001895c8227000c540411180062af2087c003156d04260018ab0820b000c562410380062b1a080c003145103fe0018aea81f3000c56b40f380062b72078c00315a103b60018aca81d3000c4fb40e780062a7a072c0031549038e0018a8c81c3000c55440df80062aaa06bc0031409034e0018a2e819b000c51140c9800626aa063c003133d030e0018990817f000c4db40bb8006275a05cc003127502ce00189648163000c4bf40af800625aa056c00312e102ae00189568153000c49540a780062732052c003138d028e0018a688133000c4a5408b80062bc2043c00315bd020e0018afc80e3000c583406b800629da034c003146101660018af2809f000c572404980062a5a021c00314c100f60018a1a806f00dc6bf40298cfe1a04014403781460a5201ac0031f5d008e0018a568033000c508400d8092034c06d8c448017000c565824d14c10016034800380063e947f5800480073e940028003006e003403540039f4a001422280350032002c0d5849300e200dc006894d099600f418980031dda16740114037a1c600d67d28005088a134c01e81d9006900667d280050032002c01b814b088a0034265815d007a030477681ab0926008c2ce85bf040e0c4c001403789ba05447d2800509a600dc0ec815d0462124c2738439007a00d201bcfa5000a134c00c833b09b21d843e186a10b96076422280359dda0a640118035072e000414880ab070a15f2011ce03006e0e14041401980461a0c7d2800500d63e9400283f30016008c18984b900321d8c6be868d0b3a00dc000848508ae111401e86ff1f5a010c05240238046052c7d280050016013c4c081ab02ba2c12027cfd70047013c0118fa5000a002c0d58fc91301008e7d2800500460162027cfa500b20012011cfa5000a132c005808715c2008c394871f01623d7c57a843906f2013c70140879f4a37c4002407180163e940d5894e80d7057406040658b16178c7b5402f8b161134070837901720f9403280a71bd60a34836401180223a32007c02f001d001e80d803b010e05fc0038dbc80a703f4029403d888a00f201fc321007d01860058a3e80b30574118404f87e6076401e81b3085d012e6f78d7904f100fe35f905e804f07e414b85ad00b100961d88d5c8043320c628847b18e1007e1658600802b17fc3008581006900367f4801e80173e94010800b046e290c00284d9029625040ae8a3d0926005477a8a3501b2276a005c021001a28dc52d800509ba044452c84b902ba002c2498015003229143b2834704ba0b4436e803f064600947f28fe700c2187c014804b1332065c013403f89b2277c77a8f27128900de1f980f880433e9401b802100d6001201bc00d006e00fc0278fe90009013e0068037007e01c416f814b0496013a038c037001a00fc3618005088a01c42c6803d0c0100ee0f4803b0c4501c601b800d007e1b0c0a5800500e2022c02740719bce) (q (ReplayFast.packedGroup 6 0x11c00c4011801a000c0838117047a066c04e4003801a00e4006802b000500360e7815280070134261808d00ae0034027802700660044170801d18c2025401e8e7b000500460468057001a013c01380330c5a004400e8c611c2a00f401640118c5a09a40468057001a013c13f801104623ab422981430189004602b804f004e023401e802118ee00fc02c82050021008601e81b502163a84165865f004101666408c570a5e059c37886ef0f4a1df430c84f90c0e15dc641865f18fd015e225805182a6403400c404f827201360a98039a0ca0062019c03302720552019c02702aa00e415d808d0d820a8c3168033046200f46424039807202244d882bf1349003600686c101690036002815505c20032024c0b904a202a2022c27d0069008601e80208087091c06b4001879e000201fc43b000100f624a8000805300a40ad403985920b1416089a2804f01ec000401d804e43c2008c011131a094c4dd401184a20954506400b85a6184c361858d0ce5002601b831101d604ac01f812d0dd61f04004800500220b540058c9d01221b0c00e858d1dca42240cb808f0072034c34c859d0baa3fb201cc24702623b4c051401d8186029c00e80ba80230cf401b831101d604ac01f812d0dca1c1c36e8009035201e4163811d04ee03ec12b82d5192e30e415782b31c860664748400b867a00dc095803f05aa024436180110186034c84a858d0d320bc42ce8eab0c06112474e800a802300dc07582d50d860244188812b007e04b437587c10dc21f0c01c86991da616740538fed002216342e5817d0126030433890890106136c319804d014500e604880bb2112060201bc005006e024407040379bfe001401e80e9063a00e406f803700c20d0400d80e500861b8438586c3040203647bd80c900fa044a021c319000a1314323809b20d6039a01ec005006e01b201cc19d1bfd00de80680050d0604ac7f58050802304ac00280eb02a21b0c005812b0021002e2c6812b000a03ac000807b02a20b7c36181f10dee00e47f686030846002c004803680731bdc1748623008a025a008c011193e418474e400b888a002a01bcc3b187a0ea4620402b8bc6061a013c0db01aa328a012c3ed004a000200bc0e301f2017c043400b87d20624000c0010016073c076400b829e0014361800b00ea012407580170cee41a42a286e10dca1bac2ce87070f82009c3b5804f005601c416a800b00ea005c260804901d60c4401b82c7014a163402b4037840a334c107875f194900ae02486c3002e19dc005807520d21b8407585450b3a1b9438380270622083403f4027801601d41888127007a036418e807104b201fc0b180b3043a0d340f987030085005e0058075009203ac045803506423fa484e804f014a023404f80791886313c85590ae80170534000814b01d9000e01b82308003000c0008ee304d50006000800b049a2992005c2530072002c1a6800300ea04e40008ae91f1a1b8c391825500ba272c68480708017000c0008a1f1b663dbc06585e50d5a13bc76b4001800602dc0008253001609344f0400b8002005c19a82531fd6285c094817b015a002a00bc0910002094c50e40018122000402c8a99049a095453189c90696009a000c003016e01640018001014202bc2c6812b06460b747be8f35002e018c04d90ab1ea21674015400180b20334000807103ba1c8c3718d7d098a3e34799809b0b3a02f4126872d14b902f6391810d0005000606880bd00020d446c4899a81a302f402c80cd84aa269a05ec059000602f4360858d019a02be0578a92819b16fc0b040bd859e06fa050c44f0b7e085202cc003016e0cd4001812b0386090c09c80a080730534001400b858201c2001c003017a016400580710096006c07f400b86a2002c7f8803904a600f205ec3510bc2002a05bc14d00e902b6126800104aa02b46c49089131502be18586470dc61c8c19a825504a6093425f805d00e2070c056ca39134e34244f840a180ea13040488ae6813b112c7b780cb0bc6098421a40979932326c1e18c3681231a0c0af81cd0069022616382c314f501d60e780ae80e3073c0874057888a015a033cdef0036030201ac07100ea071a00cc035003100fe033803f019901c603a810501e60014070809702d201c43598db3049a04c203ac0750d721afc0388105000a03840b4809680eb3f5c0828f59000a038412c814b023e0c44075812700e205b419c80750262022417786cf025a04bc04d809d0242078c0694089800a038403a907f026101d6038833902da0afc12c814b023e0c44075807501a60c7404481f3012204b4370870b03aa025e00d81648123034c04d809f044204ec0904089862209640b68071067201d4069812705de02443678163025a04bc04d8fef024101d6093809d03ea424a039c14b0171017e0b48108804b02240b8802502e631c2028c0e101d202ac3b580e6808f00e40a8403f81420274056403384da38740239096803f0b0416281128037007c267801a803f00dc00d8453099e03d4077813700be007c0e083f9218e3b6a00fc0f501de017c09b845305f2051476d80b70065006e0e4801b003e025c04c401f82a2006c1a0824701720804125816e8037007c01f8313024e19dc039825902ba41a4370807502a2006c04183390e2a07cc0e982bf1b6e03ac8318163027a) (ReplayFast.packedGroup 5 0x73c00d80010d86024400280090182000c0a58011001e00dc83480eb001a1b9436e801300ca031a002c00b0002002400280030d86163416f86010c06178c2ed80068017000400480050892111400886830006052c1a0801b001e36dc060801f007a425402982f3008636ec08c4009800203640058035000200143618017001e007c0109069001a1b9436e8009002a004c00d827c801300d40008005002e007c00790690dca1b7437087c3001600341a08319098200843618677063a16b42dc805b003609f400984490b16033c30080770bb6172c0de867f024e18cc307830303e6002412c8e1b216601aa004c1030012136c0a086a2802f052c000401588921e42005c0010d86427a000c05100161acc00b80010006055a000c0010023000c01a40018032005c000811b001d000600180170016006400281a30e4a1b743918d7d0e421f0c1628091005a1acc2c6801b01820004015802f00523b3c034900d049a0052000c1a30e4a1b7439387450e4635f439087c3058a06a409a810301ee136c2e581010c7218d400e8029097a06542ce85930bfa10e42248027007a004400085270d1500060eb81910e821df41c98577000100767f590d70045006600280030031005e002800b00061acc00d801680330064089400b8006006c00580231fd6178c065834b1ede36ec7d881510c5e051c179801c8017000c01a800500620c347d281570122006c060800b0b1a385c39087290f861b3c01280fd0226040c83480f7001e172c86b85fb005216740bb4025806a055c70b87250dba1c843e180110892021403b80250a1a0104014c1111bde020a012ce170e4a1b7400884490e521b3c2c684bd006617542ed808f037a00947c6800e804b133c01483f90852436c0408024806717ec81b859d00221e1436d40318122006c0608fa5010e000c08480e303aa1c4436f800b04b2386c2e580fd206e004200ccfa5052600d4071830d0122037c80287210f86019a00ac009009601aa009c027007a0492004c1190007000c06c8003027e000c00482d500621b0c00280c7088a004a004c0190012031a009c58d002a180c2db80550075000e00980232112000a016c307062603ca010c021001d00ae07e8010804303ac01b4011807a009c091400f82a2003c806907905be0122007c011033a006408a800501560afc1a0809904b202c410086c30152003c00d8044801f03f470d800f0b9640e401e401980de0bcc06c8dbb0031007e01b80aa8017007c08482bf01c500260058008803b133c13240198296004604c824700e5003615f82c7017d000e00680030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24011 : (runProg 6 (evenMask 217) (s24011,get4 s24011 0) p24011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h103 h106 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4258,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z5445,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z6604 u108 108),Z1940,Z1940⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨Z177,Z4436,Z177,Z177⟩,⟨Z1348,Z5593,Z1348,Z1348⟩,⟨Z2212,(R Z6866 u108 108),Z2212,Z2212⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z551 79),Z4619,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1497 93),Z5855,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),Z7543,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3559⟩,⟨⟨Z936,Z5192,Z936,Z936⟩,⟨(R u106 Z1753 106),Z6252,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u124 (R u120 Z2659 120) 124),Z3797⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),Z5475,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2006 103),Z6664,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2979⟩,⟨⟨(R u8 Z263 8),Z4480,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1384,Z5623,Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z6951,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5073,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1530 93),Z6000,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),Z7707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨Z984,Z5338,Z984,Z984⟩,⟨Z1815,(R Z6376 u108 108),Z1815,Z1815⟩,Z2751,Z3843⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5519,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2057 103),Z6725,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4530,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u12 Z1419 12),Z5679,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2339 45),(R Z7127 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z722 u77 77),Z5102,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6084,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2556 113),Z7746,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩,⟨⟨(R u24 Z1001 24),Z5371,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1833,(R Z6448 u64 64),Z1833,Z1833⟩,Z2777,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z5546,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2179 106),(R Z6832 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u76 76),Z5752,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2457 u16 16),(R Z7319 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5137,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7786 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩,⟨⟨Z1030,Z5421,Z1030,Z1030⟩,⟨Z1860,Z6548,Z1860,Z1860⟩,(R u120 Z2822 120),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5453,Z1102,Z1102⟩,⟨Z1948,Z6616,Z1948,Z1948⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z190 u72 72),Z4452,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1355,Z5599,Z1355,Z1355⟩,⟨(R (R Z2236 u108 108) u111 111),Z6876,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z562 u76 76),Z4686,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5914,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z7559,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3569⟩,⟨⟨Z958,Z5316,Z958,Z958⟩,⟨Z1761,(R Z6268 u108 108),Z1761,Z1761⟩,(R u124 Z2669 124),Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4317,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1152 24),Z5494,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2015 103),Z6680,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 (R u106 Z2986 106) 124)⟩,⟨⟨Z290,Z4496,Z290,Z290⟩,⟨Z1396,Z5645,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z7000 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5082,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1534 93),Z6016,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z7725,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨Z989,Z5343,Z989,Z989⟩,⟨Z1821,Z6396,Z1821,Z1821⟩,(R u120 Z2762 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1206 24),Z5526,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6747 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4535,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u12 Z1430 12),Z5711,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2359 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3328⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5109,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1592 93),Z6108,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R Z7758 u64 64),Z2575,Z2575⟩,Z3675⟩,⟨⟨Z1005,Z5380,Z1005,Z1005⟩,⟨Z1837,(R Z6508 u108 108),Z1837,Z1837⟩,Z2785,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4414,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5554,Z1307,Z1307⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6841 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u12 Z462 12),Z4584,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1473 29),Z5760,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7390,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z906,Z5151,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7807 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩,⟨⟨(R Z1037 u88 88),Z5429,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1867,(R Z6568 u64 64),Z1867,Z1867⟩,(R u120 Z2868 120),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4274,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z1968,(R Z6632 u108 108),Z1968,Z1968⟩,Z2942⟩,⟨⟨Z194,Z4468,Z194,Z194⟩,⟨Z1359,Z5607,Z1359,Z1359⟩,⟨(R Z2241 u111 111),Z6893,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3205⟩,⟨⟨(R u12 Z574 12),Z4692,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1506 29),Z5960,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z7607,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3578⟩,⟨⟨Z968,Z5322,Z968,Z968⟩,⟨Z1789,Z6284,Z1789,Z1789⟩,(R u124 Z2674 124),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),Z5502,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6708 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z294 u72 72),Z4512,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z7015 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z694 u16 16),Z5089,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z6031,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z7733,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨Z993,Z5352,Z993,Z993⟩,⟨Z1825,Z6416,Z1825,Z1825⟩,Z2769,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4367,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5532,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u120 Z2073 120),(R Z6772 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4548,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u124 Z1443 124),Z5720,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2363 109),Z7221,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3339⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5115,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7769 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3721⟩,⟨⟨Z1009,Z5389,Z1009,Z1009⟩,⟨Z1844,Z6524,Z1844,Z1844⟩,(R (R Z2810 u39 39) u56 56),Z4128⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5575,Z1327,Z1327⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6849 u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u106 Z495 106),Z4598,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1485 93),Z5781,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7500 u64 64),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3493⟩,⟨⟨Z926,Z5160,Z926,Z926⟩,⟨(R Z1733 u42 42),Z6204,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2617 113),Z7835,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩,⟨⟨(R Z1041 u88 88),Z5433,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1880 45),(R Z6576 u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u120 Z2874 120),Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4295,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,Z5467,Z1141,Z1141⟩,⟨Z1974,(R Z6648 u108 108),Z1974,Z1974⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R Z244 u77 77),Z4474,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1369,Z5615,Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6907,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3209⟩,⟨⟨(R u12 Z581 12),Z4707,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1510 29),Z5980,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),Z7689,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3593⟩,⟨⟨Z979,Z5329,Z979,Z979⟩,⟨(R u103 Z1798 103),Z6360,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2720 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5511,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z6720,Z2030,Z2030⟩,Z3016⟩,⟨⟨Z298,Z4518,Z298,Z298⟩,⟨Z1412,Z5671,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z7087,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u80 Z709 80),Z5096,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),Z6068,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),(R Z7741 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨Z997,Z5363,Z997,Z997⟩,⟨Z1829,Z6432,Z1829,Z1829⟩,(R u120 Z2773 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4378,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5540,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z6805 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4552,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1450,Z5741,Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R (R Z7277 u64 64) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5125,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1644 80),Z6145,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2589 49),Z7774,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3735⟩,⟨⟨Z1023,Z5411,Z1023,Z1023⟩,⟨Z1851,Z6540,Z1851,Z1851⟩,(R u120 Z2818 120),Z4139⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4428,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1341,Z5586,Z1341,Z1341⟩,⟨Z2199,Z6857,Z2199,Z2199⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z506 u76 76),Z4603,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),Z5806,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z7531,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3500⟩,⟨⟨Z931,Z5181,Z931,Z931⟩,⟨(R u106 Z1749 106),Z6228,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R Z2651 u56 56),Z3774⟩,⟨⟨(R u93 Z1070 93),Z5441,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6588,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2883 120),Z4187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4260,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,Z5448,Z1091,Z1091⟩,⟨Z1943,Z6605,Z1943,Z1943⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨Z183,Z4447,Z183,Z183⟩,⟨Z1350,Z5596,Z1350,Z1350⟩,⟨Z2215,(R Z6867 u108 108),Z2215,Z2215⟩,Z3158⟩,⟨⟨(R u79 Z555 79),Z4620,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5856,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),Z7544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3563⟩,⟨⟨Z941,Z5313,Z941,Z941⟩,⟨(R u106 Z1755 106),Z6256,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u120 Z2660 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5476,Z1146,Z1146⟩,⟨(R u103 Z2009 103),Z6668,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z2983 124)⟩,⟨⟨Z267,Z4493,Z267,Z267⟩,⟨Z1385,Z5624,Z1385,Z1385⟩,⟨(R u45 Z2310 45),Z6984,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5075,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z6004 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨Z985,Z5340,Z985,Z985⟩,⟨Z1818,Z6380,Z1818,Z1818⟩,Z2752,Z3845⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1202 24),Z5520,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2058 103),(R Z6730 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4531,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u12 Z1421 12),Z5693,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7128,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5103,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1583 93),Z6088,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R Z7747 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩,⟨⟨(R u24 Z1002 24),Z5372,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1834,Z6496,Z1834,Z1834⟩,Z2778,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5549,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2180 106),(R Z6838 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z446 65),Z4571,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),Z5755,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7352 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z883,Z5139,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z7789,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨Z1031,Z5422,Z1031,Z1031⟩,⟨Z1863,Z6552,Z1863,Z1863⟩,(R u120 (R u103 Z2823 103) 120),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),Z5454,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z191 u76 76),Z4463,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1356,Z5602,Z1356,Z1356⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6877 u64 64),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u12 Z567 12),Z4687,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),Z5930,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R Z7587 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨Z959,Z5317,Z959,Z959⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,(R u124 (R u120 Z2671 120) 124),Z3813⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1153 24),Z5497,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u103 Z2019 103),(R Z6688 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z291,Z4507,Z291,Z291⟩,⟨Z1402,Z5646,Z1402,Z1402⟩,⟨(R u109 Z2316 109),Z7003,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3261 u111 111)⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨(R u93 Z1535 93),Z6020,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z7726 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨(R u24 Z990 24),Z5347,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,(R Z6400 u64 64),Z1822,Z1822⟩,(R u120 Z2763 120),Z3855⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5527,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6750,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4536,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1435 u60 60),Z5712,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7165,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3331⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z5110,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6116,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2576 49),Z7761,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩,⟨⟨(R u24 Z1006 24),Z5381,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1838,Z6512,Z1838,Z1838⟩,Z2787,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5557,Z1321,Z1321⟩,⟨(R (R u106 Z2185 106) u108 108),Z6842,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u12 Z471 12),Z4587,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1475 29),Z5774,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2476 80),(R Z7396 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3458⟩,⟨⟨Z907,Z5152,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z7808,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩,⟨⟨(R Z1038 u88 88),Z5430,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1868 u108 108),Z6569,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2869 120),Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5462,Z1127,Z1127⟩,⟨Z1969,(R Z6636 u108 108),Z1969,Z1969⟩,Z2946⟩,⟨⟨Z218,Z4469,Z218,Z218⟩,⟨Z1360,Z5608,Z1360,Z1360⟩,⟨(R u12 Z2249 12),(R Z6900 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3206⟩,⟨⟨(R u12 Z575 12),Z4703,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1507 29),Z5964,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩,⟨⟨Z969,Z5326,Z969,Z969⟩,⟨(R Z1791 u39 39),Z6288,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2682 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,Z5508,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6712 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2999⟩,⟨⟨(R Z295 u72 72),Z4514,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7021 u64 64) u108 108),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z695 u16 16),Z5090,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6048,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R Z7734 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨(R u24 Z994 24),Z5353,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1826,Z6420,Z1826,Z1826⟩,Z2770,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4368,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5533,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6778 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3051⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4549,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1444,Z5723,Z1444,Z1444⟩,⟨(R u109 Z2364 109),(R Z7247 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3370⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5116,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),Z6136,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2586 49),Z7770,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3722⟩,⟨⟨Z1017,Z5403,Z1017,Z1017⟩,⟨Z1845,Z6528,Z1845,Z1845⟩,(R u120 Z2815 120),Z4130⟩⟩,⟨⟨⟨Z139,Z4423,Z139,Z139⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z502,Z4599,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5782,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z7514,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩,⟨⟨Z927,Z5163,Z927,Z927⟩,⟨Z1735,(R Z6208 u108 108),Z1735,Z1735⟩,⟨Z2626,Z7844,Z2626,Z2626⟩,Z3769⟩,⟨⟨Z1042,Z5434,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6577,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u120 Z2877 120),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1142 u88 88),Z5468,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R Z6652 u64 64) u108 108),Z1975,Z1975⟩,(R u124 Z2973 124)⟩,⟨⟨Z247,Z4475,Z247,Z247⟩,⟨Z1380,Z5616,Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6911,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z585 12),Z4708,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1527 93),Z5988,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R Z7696 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨Z980,Z5330,Z980,Z980⟩,⟨Z1799,Z6364,Z1799,Z1799⟩,Z2731,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5512,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2043 8),Z6721,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3017⟩,⟨⟨(R Z299 u72 72),Z4519,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,Z5674,Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z7099,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u80 Z710 80),Z5097,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1568 29),Z6072,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z7742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩,⟨⟨Z998,Z5364,Z998,Z998⟩,⟨Z1830,Z6436,Z1830,Z1830⟩,(R u120 Z2774 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4380,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,Z5541,Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R Z6811 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4555,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u124 Z1452 124),Z5742,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2394 45),Z7285,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5129,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1651 80),Z6148,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2590 49),(R Z7775 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3739⟩,⟨⟨Z1024,Z5418,Z1024,Z1024⟩,⟨Z1854,(R Z6541 u108 108),Z1854,Z1854⟩,(R u120 (R u103 Z2819 103) 120),Z4140⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4431,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1342,Z5587,Z1342,Z1342⟩,⟨Z2209,Z6858,Z2209,Z2209⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u93 Z1492 93),Z5809,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R Z7539 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3503⟩,⟨⟨Z932,Z5182,Z932,Z932⟩,⟨Z1750,(R Z6232 u64 64),Z1750,Z1750⟩,(R Z2652 u60 60),Z3793⟩,⟨⟨(R u93 Z1076 93),Z5442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,(R u120 (R Z2888 u88 88) 120),Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5449,Z1095,Z1095⟩,⟨Z1945,Z6608,Z1945,Z1945⟩,Z2893⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4450,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1353,Z5597,Z1353,Z1353⟩,⟨Z2229,(R (R Z6868 u64 64) u108 108),Z2229,Z2229⟩,Z3175⟩,⟨⟨(R u79 Z556 79),Z4674,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5862,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z7545 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨Z954,Z5314,Z954,Z954⟩,⟨(R u106 Z1756 106),Z6260,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u124 Z2663 124),Z3800⟩⟩,⟨⟨⟨Z35,Z4313,Z35,Z35⟩,⟨(R Z1147 u88 88),Z5479,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2010 103),(R Z6672 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 (R u106 Z2984 106) 124)⟩,⟨⟨Z281,Z4494,Z281,Z281⟩,⟨Z1394,Z5638,Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z6991 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5076,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1532 93),Z6008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨Z986,Z5341,Z986,Z986⟩,⟨Z1819,Z6384,Z1819,Z1819⟩,Z2754,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),Z5521,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6737,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z342 103),Z4532,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1425 12),Z5700,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2357 109),(R Z7136 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5104,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1590 93),(R Z6100 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z7748 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨Z1003,Z5376,Z1003,Z1003⟩,⟨Z1835,Z6500,Z1835,Z1835⟩,Z2779,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4403,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2182 106),Z6839,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z455 u77 77),Z4572,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1471 29),Z5756,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7380 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z894,Z5143,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6168 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7797 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨Z1035,Z5425,Z1035,Z1035⟩,⟨(R Z1865 u108 108),Z6556,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u103 Z2833 103),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z5455,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1962,Z6624,Z1962,Z1962⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4464,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1357,Z5603,Z1357,Z1357⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6880 u64 64),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z569 12),Z4688,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),(R Z5950 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z7589,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩,⟨⟨Z960,Z5318,Z960,Z960⟩,⟨(R Z1786 u39 39),Z6276,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u124 (R u120 Z2672 120) 124),Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),Z5498,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2022 103),Z6692,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 (R u106 Z2988 106) 124)⟩,⟨⟨Z292,Z4508,Z292,Z292⟩,⟨Z1406,Z5653,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z7008 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z692 u16 16),Z5087,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),Z6024,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R Z7729 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z991,Z5350,Z991,Z991⟩,⟨Z1823,Z6408,Z1823,Z1823⟩,(R u120 Z2764 120),Z3857⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4364,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5530,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u120 Z2068 120),Z6751,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u8 Z354 8),Z4546,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1440,Z5716,Z1440,Z1440⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7181 u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3333⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z5113,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1594 93),Z6120,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z7762 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3718⟩,⟨⟨(R u24 Z1007 24),Z5385,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1840,Z6516,Z1840,Z1840⟩,Z2802,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z5558,Z1322,Z1322⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6847 u64 64),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z491,Z4588,Z491,Z491⟩,⟨(R u29 Z1476 29),Z5777,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2477 80),Z7493,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3488⟩,⟨⟨Z920,Z5156,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6196,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z7810,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩,⟨⟨Z1039,Z5431,Z1039,Z1039⟩,⟨(R Z1869 u108 108),Z6572,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2871 120),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,Z5463,Z1128,Z1128⟩,⟨Z1971,(R Z6640 u108 108),Z1971,Z1971⟩,Z2953⟩,⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5611,Z1362,Z1362⟩,⟨(R u12 Z2251 12),Z6903,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3207⟩,⟨⟨(R u12 Z579 12),Z4704,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z5968,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R Z7622 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩,⟨⟨Z970,Z5327,Z970,Z970⟩,⟨(R u103 Z1796 103),(R Z6292 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z5509,Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u111 111),Z6713,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3011⟩,⟨⟨(R Z296 u72 72),Z4515,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,Z5662,Z1410,Z1410⟩,⟨Z2329,Z7029,Z2329,Z2329⟩,(R u124 Z3297 124)⟩,⟨⟨Z696,Z5092,Z696,Z696⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2550 113),Z7735,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨(R u24 Z995 24),Z5357,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1827,(R Z6424 u108 108),Z1827,Z1827⟩,(R u120 Z2771 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4369,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5536,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6798,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4550,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u124 Z1446 124),Z5724,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2365 109),(R Z7256 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5118,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1617 24),Z6140,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2587 49),Z7771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3724⟩,⟨⟨Z1018,Z5407,Z1018,Z1018⟩,⟨Z1847,(R Z6532 u64 64),Z1847,Z1847⟩,(R u120 (R u103 Z2816 103) 120),Z4132⟩⟩,⟨⟨⟨Z141,Z4424,Z141,Z141⟩,⟨Z1329,Z5579,Z1329,Z1329⟩,⟨Z2197,(R Z6855 u64 64),Z2197,Z2197⟩,Z3105⟩,⟨⟨(R u106 Z503 106),Z4600,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),Z5788,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R Z7521 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3496⟩,⟨⟨Z928,Z5164,Z928,Z928⟩,⟨(R Z1736 u42 42),Z6212,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,Z7846,Z2628,Z2628⟩,Z3771⟩,⟨⟨(R u29 Z1044 29),Z5437,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z6580,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2878 120),Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),Z5471,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6656,Z1976,Z1976⟩,(R u124 (R u106 Z2975 106) 124)⟩,⟨⟨(R u8 Z261 8),Z4477,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1381,Z5619,Z1381,Z1381⟩,⟨(R u45 Z2300 45),Z6914,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4731,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5992,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z7697,Z2522,Z2522⟩,Z3596⟩,⟨⟨Z981,Z5334,Z981,Z981⟩,⟨(R u103 Z1808 103),Z6368,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2734,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),Z5515,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2045 8),Z6722,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3018⟩,⟨⟨Z300,Z4520,Z300,Z300⟩,⟨Z1414,Z5675,Z1414,Z1414⟩,⟨(R u45 Z2337 45),(R Z7106 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u80 Z712 80),Z5100,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1580 93),(R Z6076 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z7743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩,⟨⟨Z999,Z5367,Z999,Z999⟩,⟨Z1831,Z6440,Z1831,Z1831⟩,(R u120 Z2775 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4381,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5542,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),(R Z6817 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4556,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u124 Z1454 124),Z5745,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2435,Z7312,Z2435,Z2435⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5133,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),Z6152,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R Z7776 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3741⟩,⟨⟨Z1025,Z5419,Z1025,Z1025⟩,⟨Z1856,(R Z6543 u108 108),Z1856,Z1856⟩,(R u120 Z2820 120),Z4143⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4433,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1343,Z5588,Z1343,Z1343⟩,⟨Z2210,(R Z6862 u64 64),Z2210,Z2210⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z522 12),Z4615,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5810,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2499 49),Z7540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3505⟩,⟨⟨Z933,Z5185,Z933,Z933⟩,⟨Z1751,Z6240,Z1751,Z1751⟩,(R (R Z2653 u56 56) u60 60),Z3794⟩,⟨⟨(R u93 Z1077 93),Z5443,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6596,Z1936,Z1936⟩,(R u120 (R Z2889 u88 88) 120),Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4264,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),Z5452,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1946,Z6612,Z1946,Z1946⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4451,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1354,Z5598,Z1354,Z1354⟩,⟨Z2235,(R Z6873 u64 64),Z2235,Z2235⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z557 79),Z4675,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5868,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R Z7556 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨Z957,Z5315,Z957,Z957⟩,⟨(R u106 Z1758 106),Z6264,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u124 (R u120 Z2665 120) 124),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1149 24),Z5480,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2013 103),Z6676,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z2985 124)⟩,⟨⟨Z282,Z4495,Z282,Z282⟩,⟨Z1395,Z5641,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z6992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3259⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5079,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z6012,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),(R Z7722 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩,⟨⟨Z988,Z5342,Z988,Z988⟩,⟨Z1820,Z6392,Z1820,Z1820⟩,(R Z2757 u56 56),Z3850⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5522,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2061 103),Z6740,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u79 Z343 79),Z4534,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1427 12),Z5701,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2358 109),(R Z7151 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3327⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5106,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6104,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2574,(R (R Z7753 u64 64) u108 108),Z2574,Z2574⟩,Z3672⟩,⟨⟨Z1004,Z5377,Z1004,Z1004⟩,⟨Z1836,Z6504,Z1836,Z1836⟩,Z2780,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4404,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5553,Z1304,Z1304⟩,⟨(R (R u106 Z2183 106) u108 108),Z6840,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z459,Z4583,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5759,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7382 u64 64) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩,⟨⟨Z905,Z5147,Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6180,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩,⟨⟨(R Z1036 u88 88),Z5426,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1866 u108 108),Z6560,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2867 120),Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),Z5458,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1963,(R Z6628 u64 64),Z1963,Z1963⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4467,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6882 u64 64),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3183⟩,⟨⟨(R u12 Z573 12),Z4691,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),Z5956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z7596 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩,⟨⟨Z967,Z5321,Z967,Z967⟩,⟨(R Z1788 u39 39),Z6280,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 Z2673 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),Z5501,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6700 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2990⟩,⟨⟨Z293,Z4511,Z293,Z293⟩,⟨Z1407,Z5654,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z7011,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z693 u16 16),Z5088,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,(R Z6028 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R Z7731 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨Z992,Z5351,Z992,Z992⟩,⟨Z1824,Z6412,Z1824,Z1824⟩,Z2768,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4366,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1212 24),Z5531,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 Z2070 120),(R Z6763 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4547,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1441,Z5719,Z1441,Z1441⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7207,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3337⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5114,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6128,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2578 49),(R Z7765 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3719⟩,⟨⟨(R u24 Z1008 24),Z5388,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1843,Z6520,Z1843,Z1843⟩,Z2805,Z4126⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4419,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z5572,Z1323,Z1323⟩,⟨(R u106 Z2187 106),Z6848,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u106 Z492 106),Z4597,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1483 29),Z5778,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2481 80),(R Z7494 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3489⟩,⟨⟨Z921,Z5159,Z921,Z921⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z7825 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩,⟨⟨(R Z1040 u88 88),Z5432,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1870 u108 108),(R Z6573 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u120 Z2872 120),Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨Z1972,(R Z6644 u108 108),Z1972,Z1972⟩,Z2964⟩,⟨⟨(R u65 Z232 65),Z4471,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z5612,Z1368,Z1368⟩,⟨(R u12 Z2260 12),Z6906,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3208⟩,⟨⟨(R u12 Z580 12),Z4706,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),Z5976,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),Z7625,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨Z971,Z5328,Z971,Z971⟩,⟨(R u103 Z1797 103),Z6352,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2713 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5510,Z1193,Z1193⟩,⟨(R (R u103 Z2029 103) u111 111),Z6714,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3012⟩,⟨⟨(R Z297 u72 72),Z4516,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1411,Z5667,Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z7030 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u80 Z708 80),Z5093,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z6060,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R Z7740 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R u24 Z996 24),Z5358,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,(R u120 Z2772 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4372,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z5537,Z1254,Z1254⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6799 u108 108),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u8 Z366 8),Z4551,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u124 Z1448 124),Z5738,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2383 45),(R Z7264 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5122,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6144 u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z7773,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3733⟩,⟨⟨Z1019,Z5410,Z1019,Z1019⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,(R u120 Z2817 120),Z4136⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4426,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1330,Z5580,Z1330,Z1330⟩,⟨Z2198,(R Z6856 u108 108),Z2198,Z2198⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u106 Z504 106),Z4602,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),Z5805,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z7523,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩,⟨⟨Z930,Z5178,Z930,Z930⟩,⟨(R Z1737 u42 42),Z6224,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7848 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3773⟩,⟨⟨(R u29 Z1056 29),Z5438,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6584,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2880 120),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u88 88),Z5472,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2004 103),Z6660,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u8 Z262 8),Z4479,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1383,Z5620,Z1383,Z1383⟩,⟨(R u45 Z2301 45),(R Z6916 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4732,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1529 93),Z5996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),(R Z7704 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨Z983,Z5335,Z983,Z983⟩,⟨(R u103 Z1809 103),Z6372,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2742,Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5516,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2048 8),Z6723,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u8 Z303 8),Z4529,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u12 Z1416 12),Z5678,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2338 45),Z7120,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3305 120)⟩,⟨⟨Z715,Z5101,Z715,Z715⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z7745,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3647⟩,⟨⟨(R u24 Z1000 24),Z5368,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1832,Z6444,Z1832,Z1832⟩,(R u120 Z2776 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5545,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),Z6831,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z414 1),Z4567,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1457 124),Z5746,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2456 u64 64),(R Z7313 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5136,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7781 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨Z1029,Z5420,Z1029,Z1029⟩,⟨Z1857,(R Z6544 u108 108),Z1857,Z1857⟩,(R u120 (R u103 Z2821 103) 120),Z4144⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4435,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1347,Z5589,Z1347,Z1347⟩,⟨Z2211,(R Z6863 u108 108),Z2211,Z2211⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u79 Z550 79),Z4616,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1495 93),Z5816,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2500 49),Z7542,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3506⟩,⟨⟨Z934,Z5186,Z934,Z934⟩,⟨(R u106 Z1752 106),Z6244,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2654 u56 56) u60 60),Z3795⟩,⟨⟨(R u93 Z1082 93),Z5444,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z6600 u64 64),Z1937,Z1937⟩,(R u120 (R Z2890 u88 88) 120),Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24011 ok24011)
