import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 208914994790460) (lf 1153035867104346182) (lf 57349)) (node (lf 48932092846101) (lf 963877533110681628) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002839869819446395028) (lf 7084261378811794538524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206673) (lf 792723703497785352) (lf 15101206673) (lf 15101206673))) (node (node (lf 7305658333200028598407) (lf 3473695) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 1008901984982138926) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288604825) (lf 7895990176750040891422) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384969) (lf 101164599672846) (lf 14564384969) (lf 14564384969))) (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521225897) (lf 6198808649475800924176) (lf 128105521225897) (lf 128105521225897)) (node (lf 1441187619047702584) (lf 8265042159511796252716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 13960085584) (lf 1892515) (lf 1892515))) (node (node (lf 15944596496403) (lf 756694357259911184) (lf 15944596496403) (lf 15944596496403)) (node (lf 855780697969082534) (lf 8265105194513416765456) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 57729259970569) (lf 1062934733338279944) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1153012775078117412) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335435) (lf 3195139) (lf 1335435) (lf 1335435)) (node (lf 972878684850667668) (lf 864780749256523806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957911) (lf 8264916049926136627228) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443482329) (lf 140749300629512) (lf 16443482329) (lf 16443482329))) (node (node (lf 84122371432583) (lf 3522857) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540203047) (lf 864791194952532022) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564861) (lf 8265006123018195828766) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 101165002326036) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772000427) (lf 7379409277394614468624) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620096901296) (lf 864786791067549742) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 135252279214136) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190661) (lf 1008885487811190800) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686313) (lf 8264852997332330070040) (lf 11879686313) (lf 11879686313)) (node (lf 119310502125705) (lf 1441819) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906513073) (lf 1107982276497424422) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 9463472261) (lf 3490059) (lf 9463472261) (lf 9463472261)) (node (lf 846763051944411276) (lf 819747502097350696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 7896026204447548293148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1153040260990173192) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 963875879145439267) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094074925) (lf 7084360464600666636328) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 114359276273686) (lf 6510338135) (lf 6510338135))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 7084324422609508073488) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495621) (lf 7896071253637961613364) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 17181491270) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447049751) (lf 864774695835664408) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 6715398552731947221016) (lf 12282388627) (lf 12282388627)) (node (lf 1925323) (lf 16510050422) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 101166881816632) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 1543626759) (lf 1543626759)) (node (lf 303139) (lf 963864889196724268) (lf 303139) (lf 303139)) (node (lf 31339638497305) (lf 7379454321087469649950) (lf 31339638497305) (lf 31339638497305)) (node (lf 972895731106496662) (lf 135249326424076) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 15944059559947) (lf 3227973) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318121824421) (lf 123156241842252) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430691536) (lf 134151425392676) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 114910844559501) (lf 3187075) (lf 114910844559501) (lf 114910844559501)) (node (lf 8707709976289488437388) (lf 7896017190651223769104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 1008906378532192310) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 134155988795496) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025331) (lf 8264961083723387158552) (lf 134702591025331) (lf 134702591025331)) (node (lf 114362766901390) (lf 82472499068936) (lf 114362766901390) (lf 114362766901390)) (node (lf 16577650871) (lf 8560226100085774745656) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548883) (lf 17249001663) (lf 8707836094666878156880) (lf 548883)) (node (lf 10330573028832560971784) (lf 1008913529384468508) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772796967) (lf 8264852999531353325596) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206673) (lf 1153011673687425032) (lf 15101206673) (lf 15101206673))) (node (node (lf 40133315338247) (lf 3195173) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517413499013) (lf 864790095440904244) (lf 99517413499013) (lf 99517413499013)) (node (lf 833265998702641304) (lf 7379508364282998194206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101272265) (lf 118756785979406) (lf 15101272265) (lf 15101272265))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8560118009301034123428) (lf 6715317483540607893520) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 175926223011896) (lf 6715425586424339398702) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 1441902) (lf 1990819) (lf 1990819))) (node (node (lf 29139004465157) (lf 783715955024183312) (lf 29139004465157) (lf 29139004465157)) (node (lf 855780147877691534) (lf 7379400274593406222360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 57730333745161) (lf 738675560435449868) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 1098975077108449316) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 237595) (lf 900806791725080606) (lf 237595) (lf 237595)) (node (lf 135802505339063) (lf 7379481341585722294300) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449493) (lf 7305793433487435923464) (lf 16443449493) (lf 16443449493))) (node (node (lf 110511187370119) (lf 3440941) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 100060658950198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564851) (lf 963857187447865374) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 127553281785876) (lf 1663131) (lf 1663131))) (node (node (lf 96216999387271) (lf 3195235) (lf 96216999387271) (lf 96216999387271)) (node (lf 1417261) (lf 6346436645261274316816) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 118760409858116) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 10537312389) (lf 10537312389)) (node (lf 12953460905) (lf 7084306412609045069848) (lf 12953460905) (lf 12953460905)) (node (lf 119310502109321) (lf 13153894427) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248690353) (lf 8707691956389057855526) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 8117414155484147122316) (lf 1008898686447255592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 31339772813353) (lf 7896071240443822080028) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 90169349013516) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 7379454317793767399558) (lf 3391803) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 499757) (lf 7379562412976084877352) (lf 499757) (lf 499757)) (node (lf 53332690018385) (lf 140749300744214) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 44531361898505) (lf 3244399) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915728511141) (lf 8264916043329066860560) (lf 103915728511141) (lf 103915728511141)) (node (lf 56630687883271) (lf 8265042163909842763828) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577798375) (lf 13959544912) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 89620398833688) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 59928820162629) (lf 1062939682415673380) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662517) (lf 114361021349968) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 4764917767) (lf 4764917767)) (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 4362543145) (lf 6641602572536254922782) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 972874285931233292) (lf 1777753) (lf 1777753))) (node (node (lf 15944059559941) (lf 3162439) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716705222823) (lf 1008923970718318659) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575607) (lf 810742496027377708) (lf 12953575607) (lf 12953575607)) (node (lf 140752589619408) (lf 101166210285606) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61026049810447) (lf 819734302119346192) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 134156257230956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7896026202252887867526) (lf 819740898585133084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 101164197019656) (lf 1712209) (lf 1712209)) (node (lf 7986913337) (lf 7674737355146901635140) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204357) (lf 2097342) (lf 1204357) (lf 1204357)) (node (lf 119307280507017) (lf 878296495940796446) (lf 119307280507017) (lf 119307280507017)) (node (lf 30239992635415) (lf 756690504405811228) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867))) (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 98966985867316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 499763) (lf 7084369466302363254814) (lf 499763) (lf 499763)) (node (lf 778333) (lf 134149948997646) (lf 778333) (lf 778333))) (node (node (lf 774704907278172292) (lf 3391835) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8560118009301034107016) (lf 7895909104260166680592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 7896017207143898185774) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 107764488110136) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190675) (lf 819744752043212816) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 6346391613663047041048) (lf 11879702701) (lf 11879702701)) (node (lf 114912455614661) (lf 1044920335097200652) (lf 114912455614661) (lf 114912455614661)) (node (lf 201218077835310) (lf 1153022670682914852) (lf 201218077835310) (lf 201218077835310)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1302683) (lf 86866519416862) (lf 1302683) (lf 1302683)) (node (lf 135801968418983) (lf 7084360458003596869660) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443285653) (lf 1153029265873731592) (lf 16443285653) (lf 16443285653))) (node (node (lf 110510650499205) (lf 3457327) (lf 110510650499205) (lf 110510650499205)) (node (lf 100616656707719) (lf 900825483422728227) (lf 100616656707719) (lf 100616656707719)) (node (lf 1466523) (lf 7084324435803647606824) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 17181081620) (lf 794717) (lf 794717))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 59927477723149) (lf 7084306408210998558736) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 135253084520516) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 774708756306296856) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 128107132035209) (lf 14496235547) (lf 128107132035209) (lf 128107132035209)) (node (lf 140753327751344) (lf 9002947947960004640806) (lf 140753327751344) (lf 140753327751344)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558553) (lf 963856087936237596) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511405016791359471638) (lf 107761535320076) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241161) (lf 963880277192015939) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559197) (lf 900812289551695912) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 91270471270436) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1225023080250851336) (lf 3342703) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 130304007577741) (lf 7379481334988652527632) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504384708614) (lf 7379562420672666271798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 127557845188696) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171548823) (lf 1008889885857701912) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 7379508360984463310872) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344237589254090412032012) (lf 1062940781927301158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896951) (lf 118759067861080) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 864786790262095907) (lf 1351717) (lf 1351717)) (node (lf 101717107974313) (lf 774706002426953758) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 7969930265536739541004) (lf 5973401673) (lf 5973401673))) (node (node (lf 42334217707533) (lf 3293511) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160359) (lf 6641512492847125954576) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292335) (lf 819749695282135084) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 11142328850567594852366) (lf 864770298393133072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745223) (lf 963880277192048712) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 2097262) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 900809546141335580) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025301) (lf 963853888912982040) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 118756383326216) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852597337) (lf 7969930296323065118788) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1204359) (lf 17248821441) (lf 1204359) (lf 1204359)) (node (lf 119309428007061) (lf 810737553727979550) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 6641602571436743295004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449555) (lf 891809492369981448) (lf 16443449555) (lf 16443449555))) (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1008905279020367907) (lf 1368103) (lf 1368103)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 778315) (lf 828759097989333006) (lf 778315) (lf 778315))) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 7181033515) (lf 6420178585559972954128) (lf 7181033515) (lf 7181033515)) (node (lf 869299194305118384) (lf 819750794793762862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 127555697705016) (lf 7852630117) (lf 7852630117))) (node (node (lf 12147925139) (lf 89619861962768) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 7084261376612771282968) (lf 12953460911) (lf 12953460911)) (node (lf 119311039013063) (lf 9932333076) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709713) (lf 936845490657034278) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 4630618117) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 1008893184392585246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070428668052) (lf 1153030365385375752) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 92919001391241) (lf 3375413) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 105558217064483) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575925) (lf 7084333443002902364200) (lf 4362575925) (lf 4362575925)) (node (lf 761885) (lf 91269531746326) (lf 761885) (lf 761885))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 90673421238057828838834188) (lf 8264898028930557345808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681079912863791333380) (lf 7896026217641687826484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 127556637229126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830433718279) (lf 810731500307120152) (lf 47830433718279) (lf 47830433718279)) (node (lf 92487031301390908245950482) (lf 7379472332187444281368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560226109437932765320) (lf 1269870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 936849889374634040) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 87421510402190) (lf 864785690951942188) (lf 87421510402190) (lf 87421510402190)) (node (lf 3825655833) (lf 6420223629252828135454) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 127552744914956) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 11476787339) (lf 3522881) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999369) (lf 117653516156963) (lf 57728185999369) (lf 57728185999369)) (node (lf 864795044384964764) (lf 8265105207707556298792) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709890961617) (lf 118758262374436) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 97316511015049) (lf 3408249) (lf 97316511015049) (lf 97316511015049)) (node (lf 8707709976289488486564) (lf 6715425569931664982032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118210990497927) (lf 900819986133090358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274537) (lf 135254426697816) (lf 7047274537) (lf 7047274537))) (node (node (lf 100615985488019) (lf 756694358065217564) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337380) (lf 7084369463003828371480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027415695) (lf 76974940848136) (lf 14027415695) (lf 14027415695)) (node (lf 16577880279) (lf 140753998577782) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 95662612267043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101717107875993) (lf 6715398556030482104350) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287234073) (lf 82472901722126) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716168319113) (lf 684626313297985552) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564847) (lf 864785691555921964) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 17181229094) (lf 1876131) (lf 1876131))) (node (node (lf 14161191059) (lf 684626312694005776) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155303) (lf 7896107262643771342864) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 698134917183275016) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 792724804888477732) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 85767007789084) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702322458773) (lf 6346391615862070296604) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 134149546344456) (lf 15101206729) (lf 15101206729)) (node (lf 1693418338862825528) (lf 8707836088069808390212) (lf 1693418338862825528) (lf 1693418338862825528)))))) (node (node (node (node (node (lf 548869) (lf 208914994659388) (lf 8560262136579375169606) (lf 548869)) (node (lf 48932092846089) (lf 1008892084880695324) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857884217955877012) (lf 7379409283991684235292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712273) (lf 6789140484234552836104) (lf 1712273) (lf 1712273))) (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 1008901980485607470) (lf 125905692598437) (lf 125905692598437)) (node (lf 7084382990303170461848) (lf 8264925058224903012382) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14564384921) (lf 107761669537806) (lf 14564384921) (lf 14564384921))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104984289417) (lf 6346382602065745772560) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441187619047702584) (lf 963864884029259820) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 14496956504) (lf 1990891) (lf 1990891))) (node (node (lf 29139004465171) (lf 774698303698001936) (lf 29139004465171) (lf 29139004465171)) (node (lf 792729753094504590) (lf 6346382606463792283672) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 57730333810761) (lf 85221278859272) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429720636300764741676) (lf 828759099465728036) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 7969822186296669536392) (lf 864777994370547742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832836757) (lf 7969822176946659196936) (lf 14832836757) (lf 14832836757))) (node (node (lf 92918464454791) (lf 3326251) (lf 92918464454791) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 864791188510081078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548467) (lf 900806791993557022) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745452171) (lf 711647911062257680) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 17181376568) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876933) (lf 1008913528579162128) (lf 10268876933) (lf 10268876933)) (node (lf 106114751766673) (lf 6420223625954293252120) (lf 106114751766673) (lf 106114751766673)) (node (lf 128106595147913) (lf 1441947) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248886993) (lf 140749300875302) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 990878240020267148) (lf 864783498371137576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076653868811560468630) (lf 8264961085922410414108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 78074720927756) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 963875884313002048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 118757322850326) (lf 6510338079) (lf 6510338079))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 7379472327789397770256) (lf 95119232770189) (lf 95119232770189)) (node (lf 15369543813) (lf 8265006135112823734324) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 118761215164496) (lf 7449927719) (lf 7449927719))) (node (node (lf 84022336846697872777953286) (lf 900809545872900120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308953267) (lf 7084333434206809341976) (lf 16308953267) (lf 16308953267)) (node (lf 1663115) (lf 2097179) (lf 1663115) (lf 1663115)) (node (lf 958579) (lf 1107986675215024184) (lf 958579) (lf 958579)))) (node (node (node (lf 2617368583) (lf 3211543) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 963864884029186092) (lf 319523) (lf 319523)) (node (lf 3825639465) (lf 756691603917439006) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068054) (lf 17181016076) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 24740152582155) (lf 3260741) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716168335525) (lf 123151745384515) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 123709823844560) (lf 135250937036836) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257833) (lf 135255500439656) (lf 15638257833) (lf 15638257833))) (node (node (lf 6715326495144419672198) (lf 810733699330375708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 7379562404179991855128) (lf 99517816152213) (lf 99517816152213)) (node (lf 13960298638) (lf 90169080578056) (lf 13960298638) (lf 13960298638)) (node (lf 1112522164304265398) (lf 936849884945449016) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2097398) (lf 9003056057440805912656) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 756694358199435294) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 6346436651858344083484) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 792724803009429512) (lf 1728595) (lf 1728595))) (node (node (lf 13745036271621) (lf 3227941) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229502117) (lf 864790088998453300) (lf 125906229502117) (lf 125906229502117)) (node (lf 864792845495894168) (lf 810734799445983262) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 127552879132686) (lf 15101272217) (lf 15101272217))) (node (node (lf 702640716170477700) (lf 3424599) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8560081976655523119240) (lf 7084252365015470014480) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 7084360467899201519662) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 16376004724) (lf 1597603) (lf 1597603))) (node (node (lf 83417800140907063963435012) (lf 810737552788455440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 7895909108658213191704) (lf 97318524526761) (lf 97318524526761)) (node (lf 99135754527527676485877828) (lf 747682759690207244) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 201218077835366) (lf 140749300858916) (lf 201218077835366) (lf 201218077835366)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 253979) (lf 900827138461597726) (lf 253979) (lf 253979)) (node (lf 101717107859607) (lf 783712102170083356) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482309) (lf 7674728314962298044424) (lf 16443482309) (lf 16443482309))) (node (node (lf 110512261111943) (lf 3457325) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564843) (lf 1008893184392658974) (lf 1564843) (lf 1564843)) (node (lf 120960373571738) (lf 129752305074196) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9731956871) (lf 3228003) (lf 9731956871) (lf 9731956871)) (node (lf 59926403964965) (lf 6420223621556246741008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 8265042160611307880494) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 127556503011396) (lf 15638241445) (lf 15638241445))) (node (node (lf 12147990677) (lf 734173610880778264) (lf 12147990677) (lf 12147990677)) (node (lf 11879653521) (lf 7379454317788934766616) (lf 11879653521) (lf 11879653521)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 140753327947984) (lf 828753598283710502) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 1302559) (lf 1008898681950724136) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 8265006121918684200988) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 91268860657676) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7379454317793767399556) (lf 3522875) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 1008911876090257472) (lf 57727112241189) (lf 57727112241189)) (node (lf 499741) (lf 864783492532666408) (lf 499741) (lf 499741)) (node (lf 53332555800657) (lf 7231952421693516349462) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 44531361882121) (lf 3260783) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318390243469) (lf 6641611572038928285712) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504451858498) (lf 963869282075770932) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 83567984533528) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 8264925054926368129048) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388872717) (lf 90170356252708) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547829) (lf 140751448440912) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 810743593928343587) (lf 1368227) (lf 1368227)) (node (lf 4362543129) (lf 6715389548831227346974) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 1098975075497836556) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 24740152582149) (lf 3211591) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318121824393) (lf 5829855753602429288464) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 108862791794726) (lf 843877) (lf 843877))) (node (node (lf 936845489248256140) (lf 3441021) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 61026049777679) (lf 7896026197850478526480) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852103) (lf 963875879145537600) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638012073) (lf 135255768875116) (lf 15638012073) (lf 15638012073))) (node (node (lf 7896026205551489900678) (lf 878301993364799516) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702859493557) (lf 900803493458673688) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 107761266884616) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986815065) (lf 7969885260326791331908) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1335429) (lf 2015422) (lf 1335429) (lf 1335429)) (node (lf 119309428007063) (lf 783715955963707422) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633159703) (lf 7895963154052764991516) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728659) (lf 1153012773199069192) (lf 1728659) (lf 1728659))) (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 98961147322420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499755) (lf 7379517371482252951582) (lf 499755) (lf 499755)) (node (lf 761939) (lf 135249460641806) (lf 761939) (lf 761939))) (node (node (lf 774704907479523460) (lf 3490139) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1400875) (lf 8264843985735028801552) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 8264952088618760306734) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 108863999754296) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 864780748316999696) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783081) (lf 6420178589958019465240) (lf 106114751783081) (lf 106114751783081)) (node (lf 119310502125765) (lf 1062934733606715404) (lf 119310502125765) (lf 119310502125765)) (node (lf 201218077802542) (lf 8560262117887677497380) (lf 201218077802542) (lf 201218077802542)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1269907) (lf 107212987531294) (lf 1269907) (lf 1269907)) (node (lf 135801968418967) (lf 7379508363183486566428) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854691524) (lf 7674737322161552801800) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 92919001325701) (lf 3277107) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 900825489529700416) (lf 127005875314855) (lf 127005875314855)) (node (lf 1400987) (lf 774711499985092648) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 972874286468104212) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068316684945203691532) (lf 7379454313390888255504) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 17181474884) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718291) (lf 774702703288090648) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 128107668906121) (lf 14496784472) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753059315888) (lf 8560262118987189125158) (lf 140753059315888) (lf 140753059315888)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543159) (lf 1008892084881031196) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215052822) (lf 108861046964236) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 80396297311661228071944203) (lf 3440961) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833158153) (lf 963880284506996808) (lf 31338833158153) (lf 31338833158153)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 11812503588) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1225023080250834952) (lf 3482023) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 130304812884133) (lf 783705505100316688) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430052551) (lf 864791189114060854) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 129756868477016) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834823) (lf 1008913529116033048) (lf 100615582834823) (lf 100615582834823)) (node (lf 64325255864357) (lf 810731500911099928) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 101166881374235) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798679) (lf 1108004267401068632) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 13355786375) (lf 13355786375)) (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 101717107974297) (lf 7895981169550786134046) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 1153035863212032012) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 24740957888517) (lf 3342663) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447402121) (lf 6715299469142098378768) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292319) (lf 7896026213243641315372) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 129753513033766) (lf 1925349) (lf 1925349))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 11142328850567594819598) (lf 7896071233846752313360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933166964745) (lf 1008916274136842312) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 135256305746036) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759301653) (lf 900805692213452828) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996881045) (lf 1008889885857775640) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791060552) (lf 127552476479496) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852597305) (lf 8560226106682844512324) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335431) (lf 17248821441) (lf 1335431) (lf 1335431)) (node (lf 119309428007049) (lf 810734798842003486) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104703966975552176150) (lf 7084324429206577840156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352149) (lf 936845488643768328) (lf 14564352149) (lf 14564352149))) (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 1008905283517022260) (lf 30239724216359) (lf 30239724216359)) (node (lf 516123) (lf 7379562407478526738462) (lf 516123) (lf 516123)) (node (lf 778267) (lf 936845489046421518) (lf 778267) (lf 778267))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90068884478223274941366282) (lf 6641539514444890226704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1153027620231151800) (lf 7896026214343152943150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 129754720993336) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657349) (lf 79169938022416) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709681) (lf 972874287676063782) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 2483200005) (lf 2483200005)) (node (lf 10478164998020038606868) (lf 774711505823563816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269451923604) (lf 7969930263337716285448) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 110511187435657) (lf 3391797) (lf 110511187435657) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 105564055633984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575917) (lf 7379481348182792060968) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 11812388886) (lf 1843421) (lf 1843421))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 11068532865973856010252) (lf 6420241635954756255760) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 11953940559313576148996) (lf 8264961099116549947444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 129755660517446) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 819744752580083736) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 7895981166252251250712) (lf 12282405043) (lf 12282405043)) (node (lf 8560262142083443769480) (lf 16375513115) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577880275) (lf 972878686393663544) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1543577607) (lf 1543577607)) (node (lf 104464276209814) (lf 900814494413422636) (lf 104464276209814) (lf 104464276209814)) (node (lf 35737953542185) (lf 6641584558137745408030) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 129751768203276) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 10920940896786378440740) (lf 117658683621452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 127554355527716) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 114910844559503) (lf 3424633) (lf 114910844559503) (lf 114910844559503)) (node (lf 8707655931444491223180) (lf 7084360451406527102992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503909063) (lf 7896107283534492270646) (lf 15503909063) (lf 15503909063)) (node (lf 7047258153) (lf 17181638744) (lf 7047258153) (lf 7047258153))) (node (node (lf 118208171532435) (lf 774708756574732316) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 7379517368183718068248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 78074452492296) (lf 14027382927) (lf 14027382927)) (node (lf 16577880247) (lf 7674728341350577111096) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 95668450983982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288703145) (lf 7084333437505344225310) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288921) (lf 90169483231246) (lf 6510288921) (lf 6510288921))) (node (node (lf 86321394720907) (lf 3391821) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160357) (lf 7895891089861657165840) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564831) (lf 7896071249239915102252) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 12349472824) (lf 1925351) (lf 1925351))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 12013723795) (lf 12013723795)) (node (lf 97318524477583) (lf 8265042144118633463824) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 10402988040) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 6789149506826970382372) (lf 7315742797) (lf 7315742797))) (node (node (lf 48932092846103) (lf 107212853313564) (lf 48932092846103) (lf 48932092846103)) (node (lf 6936804533563976614036) (lf 6420178592157042720796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712329) (lf 135249057988616) (lf 1712329) (lf 1712329)) (node (lf 1693418338862694456) (lf 1153040265016705092) (lf 1693418338862694456) (lf 1693418338862694456)))))) (node (node (node (node (node (lf 90119) (lf 208914457788476) (lf 1153040265150922822) (lf 90119)) (node (lf 10330573028832560988180) (lf 1008895937198424092) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002857885867424645268) (lf 711654508132024348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 7969732104954111623176) (lf 15101206729) (lf 15101206729))) (node (node (lf 13745036271623) (lf 3522847) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 819754099167117364) (lf 99517145063557) (lf 99517145063557)) (node (lf 864792845495992488) (lf 6715425577628246376478) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509721) (lf 108861181181966) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 95118293082253) (lf 3293521) (lf 95118293082253) (lf 95118293082253)) (node (lf 128105521160329) (lf 6420169578360718196752) (lf 128105521160329) (lf 128105521160329)) (node (lf 175926223028284) (lf 1008900880974053420) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 15570698344) (lf 1925283) (lf 1925283))) (node (node (lf 15944596496389) (lf 774708755769425936) (lf 15944596496389) (lf 15944596496389)) (node (lf 855780697969082510) (lf 6641530511643681980440) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 48933703852041) (lf 698140415009931276) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 972874287541846052) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 972878684850667656) (lf 878307491057238046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449541) (lf 8560117987306438590472) (lf 16443449541) (lf 16443449541))) (node (node (lf 110510650499207) (lf 3375405) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811084653856798556166) (lf 878307492667850806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548459) (lf 7896107270340352737310) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 114359142055956) (lf 1728715) (lf 1728715))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 15772016811) (lf 7895918111459421437968) (lf 15772016811) (lf 15772016811)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 108864805060676) (lf 15906709733) (lf 15906709733))) (node (node (lf 12147957909) (lf 734172511369134104) (lf 12147957909) (lf 12147957909)) (node (lf 12953460909) (lf 6641584554839210524696) (lf 12953460909) (lf 12953460909)) (node (lf 119311039013061) (lf 12348489755) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248886961) (lf 7305739406784581795878) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 990895282651873428) (lf 92369916100648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515577) (lf 7379562406379015110684) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 81373255860236) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 963875879145463872) (lf 1384489) (lf 1384489)) (node (lf 499765) (lf 7084369471799921393704) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 127553416003606) (lf 6376054815) (lf 6376054815))) (node (node (lf 9346855575561) (lf 3162479) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125925) (lf 774698305845559312) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026930679425286276) (lf 900818886621462580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 127557308317776) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546404981246148614) (lf 900803493190197272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308920467) (lf 7379481339386699038744) (lf 16308920467) (lf 16308920467)) (node (lf 15772246155) (lf 2097307) (lf 15772246155) (lf 15772246155)) (node (lf 958565) (lf 972885283463430212) (lf 958565) (lf 958565)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 1008900885470511148) (lf 352291) (lf 352291)) (node (lf 3825639449) (lf 8264898036627138740254) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270018969750) (lf 792724803277864972) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 24740957888523) (lf 3293509) (lf 24740957888523) (lf 24740957888523)) (node (lf 92919941079177) (lf 123158389325900) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652184) (lf 17181212708) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 792713258540826760) (lf 3375485) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964805) (lf 900825483691229248) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 17181769832) (lf 15638241481) (lf 15638241481))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322573477) (lf 864774696439644184) (lf 134702322573477) (lf 134702322573477)) (node (lf 13960265870) (lf 91268592222216) (lf 13960265870) (lf 13960265870)) (node (lf 7986913385) (lf 1153035866164822072) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1106053) (lf 17181884606) (lf 1153051260938453072) (lf 1106053)) (node (lf 101715094462613) (lf 774708756708950046) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424767508519) (lf 6420223628153316507676) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151123) (lf 6789149491433807593480) (lf 5839151123) (lf 5839151123))) (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 878307492533633076) (lf 125906229436549) (lf 125906229436549)) (node (lf 864792845361676440) (lf 7896017198347805163550) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564270233) (lf 129751902421006) (lf 14564270233) (lf 14564270233))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8560118005452542083208) (lf 7379400270195359711248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744825) (lf 7379508373079091216430) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 16510222454) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182836929063844724740) (lf 810727102260609040) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 8264843990133075312664) (lf 106114751783085) (lf 106114751783085)) (node (lf 99135164195684672269221896) (lf 882790748511567884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1648378493627318318) (lf 8560118002699601379364) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (node (lf 221195) (lf 86866519154718) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 7895990175650529263644) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 7969876220142187741192) (lf 14832672917) (lf 14832672917))) (node (node (lf 84122371432581) (lf 3506477) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218610196615) (lf 1008906378532118582) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 134150351650836) (lf 1810525) (lf 1810525))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403964941) (lf 6641584550441164013584) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630403) (lf 963865983540887598) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 129755526299716) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147925125) (lf 711652308504789016) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 7895963151853741735960) (lf 12953460881) (lf 12953460881)) (node (lf 128107668971721) (lf 13288824902) (lf 128107668971721) (lf 128107668971721)) (node (lf 140753327947952) (lf 1153022670817132582) (lf 140753327947952) (lf 140753327947952)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 13221601413) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825655861) (lf 900805692481929244) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 11812306956) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 1008913531800387648) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559221) (lf 7896071247040891846696) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1153022669743390742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 130304007577765) (lf 6715398548333900709904) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 1008905279020564532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 963853888912908312) (lf 87421443301511) (lf 87421443301511)) (node (lf 64324987412517) (lf 6715425574329711493144) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162573) (lf 140748495478820) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706416615604) (lf 1044953872617767000) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 3825541145) (lf 7084324430306089467934) (lf 3825541145) (lf 3825541145)) (node (lf 6510288983) (lf 1153022669072302092) (lf 6510288983) (lf 6510288983))) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289447) (lf 6346364587667236257808) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 114360350015526) (lf 876647) (lf 876647))) (node (node (lf 936845489248256136) (lf 3473789) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11142112669538808283150) (lf 8264961079325340647440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874311) (lf 1008911876090331200) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 17181802604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551422750854) (lf 864780749122306076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 7896107267041817853976) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 108860778528776) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986815033) (lf 8560181070686570725444) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1597573) (lf 2105569) (lf 1597573) (lf 1597573)) (node (lf 101715094446217) (lf 783713201077731358) (lf 101715094446217) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 8264898035527627112476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 828759097586679816) (lf 16309215443) (lf 16309215443))) (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 963869287243235380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499739) (lf 819741998700740638) (lf 499739) (lf 499739)) (node (lf 761883) (lf 17181032462) (lf 761883) (lf 761883))) (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 3154485291) (lf 6198817656675055681552) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728433) (lf 7084369475098456277038) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258181) (lf 114361557975096) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626131) (lf 864770297789153296) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702697) (lf 6641539518842936737816) (lf 11879702697) (lf 11879702697)) (node (lf 128106595147973) (lf 85221547294732) (lf 128106595147973) (lf 128106595147973)) (node (lf 1648378493627318318) (lf 828759099599945766) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 1269899) (lf 963857187447791646) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 810733699934355484) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679371776148) (lf 7969885227341442498568) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 110511187370117) (lf 3309875) (lf 110511187370117) (lf 110511187370117)) (node (lf 127004935774343) (lf 900825483422752832) (lf 127004935774343) (lf 127004935774343)) (node (lf 855787295240175770) (lf 8264916056523206393896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761933) (lf 8560172037099036901396) (lf 761933) (lf 761933))) (node (node (lf 10671480971) (lf 3211625) (lf 10671480971) (lf 10671480971)) (node (lf 11068532857727317475340) (lf 756683907336044560) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 11953940561512800755778) (lf 7379517383576880857140) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547813) (lf 114362497499206) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 783715955561054232) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 6715389545532692463640) (lf 3691405331) (lf 3691405331)) (node (lf 8560262142083443769540) (lf 15570526312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153051262549885104) (lf 882806693846089784) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 819749694678155308) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 8265105201110486532124) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748167) (lf 114358605185036) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999397) (lf 1008916274136809539) (lf 57728185999397) (lf 57728185999397)) (node (lf 12685058205) (lf 8265042157312772997160) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 101166076067876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739076749) (lf 7895990169053459496976) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 7896071254737473241142) (lf 15503794375) (lf 15503794375)) (node (lf 1108013067185733798) (lf 14496415832) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 118207768879239) (lf 734173611149213724) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864341) (lf 7896017195049270280216) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939107644646129676) (lf 936856485035114564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 1108013063494090856) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 10134610055) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 900815587817930787) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288719529) (lf 8264916051025648255006) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401625) (lf 8707836057283482812428) (lf 5973401625) (lf 5973401625))) (node (node (lf 42334217805837) (lf 3424585) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716705222821) (lf 7084234350616960499728) (lf 101716705222821) (lf 101716705222821)) (node (lf 1564855) (lf 8264961094718503436332) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 11140972582) (lf 1990885) (lf 1990885))) (node (node (lf 3422740499) (lf 98966985793588) (lf 3422740499) (lf 3422740499)) (node (lf 97318524510375) (lf 8265006115321614434320) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 8265105225299742343240) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 17181868148) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 900827138327379996) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702859460773) (lf 8265105198911463276568) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513254010118275088) (lf 129751499767816) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852466233) (lf 1153035866970128452) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 828746454143238280) (lf 819744752982736926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 774704902915325980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400389) (lf 972874285662797832) (lf 16443400389) (lf 16443400389))) (node (node (lf 79791760605869320014209030) (lf 3375401) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628003282983) (lf 1008905279020490804) (lf 56628003282983) (lf 56628003282983)) (node (lf 417835) (lf 864777994974527518) (lf 417835) (lf 417835)) (node (lf 12765570287955020955674) (lf 82473304375316) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9961448981879765196810) (lf 3440993) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11745468587) (lf 6715326490739862650896) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151792) (lf 8264961095818015064110) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 12348932152) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339658901) (lf 963849490866397200) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 711652309108768792) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912455614601) (lf 11007123492) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248919761) (lf 1044931881714122790) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606860) (lf 783718705078321192) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651925142) (lf 7379517370382741323804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854576788) (lf 8560226073697495678984) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 105558217089088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575901) (lf 8264925063722461151272) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 101165136543766) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745222791) (lf 3178861) (lf 11745222791) (lf 11745222791)) (node (lf 97318390292645) (lf 6641602564839673528336) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940561512599404548) (lf 7379562419573154644020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 134153707094086) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650327059) (lf 819738699561877528) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 16375832692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 1044936280431722552) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 104464276209806) (lf 94568939356204) (lf 104464276209806) (lf 104464276209806)) (node (lf 35737953542169) (lf 6715371534432717832222) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 9396142092) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 117653516156995) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4362592311) (lf 7084333445201925619756) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 129753378816036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 8707709976289488486540) (lf 7379508356586416799760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430036103) (lf 8265042165009354391606) (lf 14430036103) (lf 14430036103)) (node (lf 7047028777) (lf 129757942218856) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615985488007) (lf 878296495806578716) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973740197) (lf 819738700165857304) (lf 101716973740197) (lf 101716973740197)) (node (lf 13624729743) (lf 6789041405042750504968) (lf 13624729743) (lf 13624729743)) (node (lf 16577781975) (lf 1153029269094957112) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 963865983540641827) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 91268994875406) (lf 5973286937) (lf 5973286937))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447385737) (lf 8264825971336519286800) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 13154779204) (lf 1990887) (lf 1990887))) (node (node (lf 7748434236364146507923) (lf 734173610343907344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 963849490866470928) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333745221) (lf 738675560167014408) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 7969741127546529169444) (lf 7315742765) (lf 7315742765))) (node (node (lf 31337759285257) (lf 963859940924637212) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 6641539521041959993372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 17180983304) (lf 14027399313) (lf 14027399313)) (node (lf 1693418338057388088) (lf 7969930297422576746566) (lf 1693418338057388088) (lf 1693418338057388088)))))) (node (node (node (node (node (lf 548871) (lf 1711431637323710524) (lf 8560262142076933308496) (lf 548871)) (node (lf 10330573028832560988168) (lf 1008892084880957468) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1499191) (lf 7895918118056491204636) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 8560027915313891016712) (lf 14027399313) (lf 14027399313))) (node (node (lf 22541129293831) (lf 3178789) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229469349) (lf 819754092724666420) (lf 125906229469349) (lf 125906229469349)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 114358739402766) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 6789194545579406164104) (lf 6641530507245635469328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 175926223028280) (lf 8265105209906579554348) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 15839133804) (lf 1990851) (lf 1990851))) (node (node (lf 29139004497941) (lf 774698305241579536) (lf 29139004497941) (lf 29139004497941)) (node (lf 855780697969049742) (lf 6715317487938654404632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 57729796874249) (lf 10403020812) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 1044931881579905060) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 972878684850651272) (lf 900809546275553310) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091735) (lf 7084333436405832597532) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564237461) (lf 1153022668803866632) (lf 14564237461) (lf 14564237461))) (node (node (lf 92919001325703) (lf 3391789) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 100066497495094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548443) (lf 8265042151815214858270) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 118757188632596) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 8633859947400709554314) (lf 8264852992934283558928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614467) (lf 900815588086579246) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 114362363281476) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 702645109250031640) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 6715371531134182948888) (lf 11879686289) (lf 11879686289)) (node (lf 114912455598217) (lf 12349300792) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638077617) (lf 8560118003799113007142) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 990895282651873420) (lf 963862690173468712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558581) (lf 864776895462899740) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 7231790286609372577804) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 1008911876090232867) (lf 31338833174565) (lf 31338833174565)) (node (lf 4094009373) (lf 8264961092519480180776) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 135249997512726) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 3211631) (lf 44531361898509) (lf 44531361898509)) (node (lf 130303739125901) (lf 7895981161854204739600) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 129756331606096) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301523) (lf 900827138058944536) (lf 87421443301523) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 783709903146827800) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928551710733) (lf 882795697320525860) (lf 59928551710733) (lf 59928551710733)) (node (lf 958517) (lf 972891880533196880) (lf 958517) (lf 958517)))) (node (node (node (lf 2617434119) (lf 3408153) (lf 2617434119) (lf 2617434119)) (node (lf 417827) (lf 1008900880973979692) (lf 417827) (lf 417827)) (node (lf 35737953443865) (lf 6420241643651337650206) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108003719927611542) (lf 828759097855115276) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 42333143932939) (lf 3342661) (lf 42333143932939) (lf 42333143932939)) (node (lf 128104447402149) (lf 1008923975214694486) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652176) (lf 11812519974) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 936828446616682632) (lf 3391869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61026049810471) (lf 7379517363785671557136) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241449) (lf 15838593132) (lf 15638241449) (lf 15638241449))) (node (node (lf 7896026205551489900690) (lf 819744752848519196) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 13557612686) (lf 11812274184) (lf 13557612686) (lf 13557612686)) (node (lf 7986913369) (lf 1153051259327840312) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1138821) (lf 17181884606) (lf 1153049062452035672) (lf 1138821)) (node (lf 101715094462601) (lf 774706001822973982) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424767508503) (lf 7379454319987958022172) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 7969741112153366380552) (lf 1761491) (lf 1761491))) (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 98961147199523) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 9530359822) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 774704907479523466) (lf 3359067) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8560118009301034123400) (lf 702640711807500304) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 810743595539005486) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 2097328) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657363) (lf 819734300642795536) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526737) (lf 6198817661073102192664) (lf 97318524526737) (lf 97318524526737)) (node (lf 99135754527527676485861384) (lf 936833944040112140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648378493627318318) (lf 9002839860469435924516) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 1286299) (lf 89620801486878) (lf 1286299) (lf 1286299)) (node (lf 135802102669463) (lf 8264925057125391384604) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482261) (lf 8560172030501967134728) (lf 16443482261) (lf 16443482261))) (node (node (lf 92918464454789) (lf 3359023) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 1008913531129298998) (lf 127005338443943) (lf 127005338443943)) (node (lf 1466539) (lf 6641602578033813061672) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 135249863294996) (lf 6510321741) (lf 6510321741))) (node (node (lf 10671497359) (lf 3309923) (lf 10671497359) (lf 10671497359)) (node (lf 59926403915789) (lf 6715371526736136437776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663171) (lf 1008901980485681198) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 134153572876356) (lf 15906676933) (lf 15906676933))) (node (node (lf 6641530511650192507012) (lf 756694357796782104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 8264898033328603856920) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311039013001) (lf 13959913552) (lf 119311039013001) (lf 119311039013001)) (node (lf 129757943038128) (lf 8560226090190170095654) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 11074183301) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 810742494416699427) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558569) (lf 8265042150715703230492) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151126) (lf 101164465455116) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 109964249628744) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953559213) (lf 8265006128515753967656) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1153035863883120662) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1225023080250851340) (lf 3309935) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915728511117) (lf 7084333429808762830864) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 17181573200) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985504407) (lf 1008895936929988632) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987412501) (lf 7084360455804573614104) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928551661581) (lf 96768164585510) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1062968271127281752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 106115288719541) (lf 7379472335485979164702) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 7969876222341210996748) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42333143965709) (lf 3260743) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168335497) (lf 6420151563962208682000) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 118758396592166) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936845489248239752) (lf 3506557) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11142328850567594852390) (lf 7379562399781945344016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 16509747310) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 864776894858919964) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 8265042148516679974936) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 114358336749576) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986683961) (lf 1153030369411907652) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1138823) (lf 2105537) (lf 1138823) (lf 1138823)) (node (lf 119307280490633) (lf 810734797835231262) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 6420241642551826022428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 882802293115224072) (lf 14430134419) (lf 14430134419))) (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 778323) (lf 9076545759876487626766) (lf 778323) (lf 778323))) (node (node (lf 17043571204107) (lf 3318163) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154468875) (lf 6346391609265000529936) (lf 3154468875) (lf 3154468875)) (node (lf 141300197695665) (lf 7379517380278345973806) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 118759604551736) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537312403) (lf 900827137522073616) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783057) (lf 6715326495137909162008) (lf 106114751783057) (lf 106114751783057)) (node (lf 110514274869385) (lf 10403037198) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248919785) (lf 882802295128490022) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 7896017197248293535772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854691476) (lf 8560181037701221892104) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 110512261111941) (lf 3326259) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548349) (lf 6641611585233067819048) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 882786898207604756) (lf 6241755165) (lf 6241755165))) (node (node (lf 11745222795) (lf 3228009) (lf 11745222795) (lf 11745222795)) (node (lf 11068532865973856059404) (lf 7895963147455695224848) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 11953832472922519257092) (lf 819754093328646196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369543845) (lf 118760544075846) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 810737553325326360) (lf 47830836387863) (lf 47830836387863)) (node (lf 7717969971) (lf 7084324427007554584600) (lf 7717969971) (lf 7717969971)) (node (lf 7969930299079227113608) (lf 15838961772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852679219) (lf 891813893100847160) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1105927) (lf 3522833) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 864785697394393132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825655849) (lf 6346436652957855711262) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 118756651761676) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13624254603) (lf 3506497) (lf 13624254603) (lf 13624254603)) (node (lf 57727112224777) (lf 1008916280780783688) (lf 57727112224777) (lf 57727112224777)) (node (lf 12684992669) (lf 1008898681950797864) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 114360215797796) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 6936768500368374268044) (lf 8264925050528321617936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 134154915053656) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 118209782161559) (lf 118209782161559)) (node (lf 64324987297813) (lf 8264952076524132401176) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 1062977065811017832) (lf 14027415751) (lf 14027415751)) (node (lf 7986667575) (lf 140753864360052) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 900815593925050414) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288719513) (lf 6641611579735509680158) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 81373390077966) (lf 6510288969) (lf 6510288969))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 7379382255796850196496) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819226783) (lf 7379562415175108132908) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 135251071254566) (lf 1876163) (lf 1876163))) (node (node (lf 10134659219) (lf 734170311808974864) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510351) (lf 900799095412162576) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933703852101) (lf 1008923970718318668) (lf 48933703852101) (lf 48933703852101)) (node (lf 129758144315562) (lf 17181884534) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 31337759301641) (lf 89620667269148) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702859460757) (lf 6198817663272125448220) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791027728) (lf 9127706632) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7047159865) (lf 8560262135479863541828) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 972861642219094152) (lf 819741998096760862) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161584277) (lf 1044931879700856840) (lf 14161584277) (lf 14161584277))) (node (node (lf 79791760605869320014209028) (lf 3457321) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30239724199943) (lf 1008913530995081268) (lf 30239724199943) (lf 30239724199943)) (node (lf 11584834534455200006170) (lf 7896071241543333707806) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 11812372500) (lf 1810643) (lf 1810643))) (node (node (lf 9961448981879765196806) (lf 3473761) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11611234443) (lf 7084261372214724771856) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231119024) (lf 7379562416274619760686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 134152767569976) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537345173) (lf 1008895936393117712) (lf 10537345173) (lf 10537345173)) (node (lf 97318390276241) (lf 7895918115857467949080) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107668906183) (lf 11141341222) (lf 128107668906183) (lf 128107668906183)) (node (lf 17248919729) (lf 96768164216870) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 103914386137229) (lf 810740302842593320) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076626847213796245654) (lf 819740899189112860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 8560262102494514708488) (lf 1761367) (lf 1761367))) (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 107215269232704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532541) (lf 6715425583125804515368) (lf 532541) (lf 532541)) (node (lf 1810589) (lf 108861718052886) (lf 1810589) (lf 1810589))) (node (node (lf 11745353871) (lf 3195245) (lf 11745353871) (lf 11745353871)) (node (lf 97318390292621) (lf 6715389541134645952528) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369576645) (lf 864790089602433076) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 135253218738246) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836371475) (lf 864780748853870616) (lf 47830836371475) (lf 47830836371475)) (node (lf 16308936883) (lf 6641611576436974796824) (lf 16308936883) (lf 16308936883)) (node (lf 1663051) (lf 16509747227) (lf 1663051) (lf 1663051)) (node (lf 1108019665060905138) (lf 1062950678941237304) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 4764803079) (lf 4764803079)) (node (lf 1335331) (lf 107213927055404) (lf 1335331) (lf 1335331)) (node (lf 4362543157) (lf 7084306415907579953182) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270019068102) (lf 134149814779916) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 10920940896786378424328) (lf 123151745384483) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4362592303) (lf 783720898263105580) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 11006754852) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 114908697043081) (lf 3539321) (lf 114908697043081) (lf 114908697043081)) (node (lf 8707709974640019669132) (lf 810727102864588816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 963870381587398710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 15570157672) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171532423) (lf 783715955829489692) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973740181) (lf 7896026202248525037592) (lf 101716973740181) (lf 101716973740181)) (node (lf 13960298694) (lf 81372987424776) (lf 13960298694) (lf 13960298694)) (node (lf 16577781943) (lf 7969930289725995352120) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 963865983540813870) (lf 99517413531813) (lf 99517413531813)) (node (lf 101716973658265) (lf 783713201681711134) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272279) (lf 11812323342) (lf 15101272279) (lf 15101272279))) (node (node (lf 95118293049483) (lf 3178833) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716705222793) (lf 5829873768000938803216) (lf 101716705222793) (lf 101716705222793)) (node (lf 1441187619047702584) (lf 900814488574951468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 13288996934) (lf 1892547) (lf 1892547))) (node (node (lf 1220629) (lf 711647910458277904) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 1008885487811264528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933166948361) (lf 882790748243132424) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 8560036937906308562980) (lf 7315693645) (lf 7315693645))) (node (node (lf 48929945329673) (lf 963856087936163868) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424759956) (lf 6715326497336932417564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843409) (lf 6125057697579801018376) (lf 1843409) (lf 1843409)) (node (lf 1693417238545760312) (lf 8560226107782356140102) (lf 1693417238545760312) (lf 1693417238545760312)))))))
set_option maxRecDepth 524288 in
private def p41444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456c75081fb1d39456e10081f51d7945660bb81aea2af1aec34486e2a2ab1ad407890e90f02454e19b915192da22ae4a988aaa29f17942ef80db0281453639b8296a2971afc121461f8c3e1aaa8a4c0d50211451e3dc87cca28b1ee439987cca287129c250825ca28304d4014513f83b205ec2018486858713cc27b82c2a27b13c421c513b82ee0792123c22f048d44e60788c529277233449d427984c200dc1978278848f1afc123513783560ffa89ac0d5028144ce06a810ca263065c893512f84d644b63a882c2a2571a842ef51298d761b8a465c49f11b6232a461c95d1185449e35f8508a24b0d641b0831f0215429e27b90a6a24708bc123459b81aa042a176c2ed0b354486136831f0051444602f9110a05b40b424081ae881b103415348e9825605b240fc839103e23a42a646118c221efa88fc01b0e1944763a3854d8a4a153288dc3bb0969446625384b306ad445e03690f2a22b258c41d5113912224ca482c91712094446292854d0132443e47489611071443638687bb0d55442e13080370e2e09f2884c45908d63542883c49f119e25cc463496789be1402418c9671062246c3685105897a140a881c96b12b71fec419c83312b514e629185389c8f00dc01f8e468a9714942a5510192c223a287fced31e0a0b2c77350fd84c209e287dc06f018543e630c86aaa1ef0fc431a48438a461c542bc853881f303e4421888aa1eb0f4438b803b04f543ce18e80d90281044e27d8810821f043c0078112a1e317bc0a7504789e6411a868d0d10da143be3f0880ea1db08ac27281b504a143ae26f90d4a1d313243c08804a1cf12fc35886c121b31b4c868c505219f248449188d6a0ff08c412d4fd590323f0e27788109dd71b1411581b7049e223e3278869921621fa42fc5c11022148625587768a3f09a4022873507de0be414a40cb8a42128428f40c981960034064482380de0322410c00b104620823f7c38d20fd1fb64ae88688b373f347de87ef1fa90bb61768fbb0fda3f4a176c7f70fd63f0a044c4f91025021e02d805d00be016402b80871d0a3afc77f8eeb06f609ac8708f3901121d4479f87ed1e260ba421582ba8113438479c826b10be0b0c78984370fda3cfa043c14b00b601640438ec10bb639e2043c14b00ba016402b80871e023a1c776837b0ea64384852885f1e8a10dc78a87ed1e99021e0a58087010a022402e805f00b2015c85490cf0ea6166c42f82ed0bb643844478e8a85db1d4c42f859b06f60bb4447ce890fee3a0242fc26b21a1166e296888e85db09ac3a9837b1d16166c176885f21b14346174842b0581217e86882c0905720ac42f50e58c1e198a871c6570abd4386135874d05da0afa86fc437218d0df606c837d028143763a787b9085e1f8a86dc3c309694366296859b0e96157a86bc3bb0875435625f8504a1a705dc0f450d183ae2eaa867c5db1cf94336295826900a600a2865c60f0d55216e4b1885a928b25844a250c98e6e014c2a248e5922e2392444c9631111431e3dc87e2a12b111c5d2488f8cb216642af482f905e223a06ec23501b90dd61bc8375096921ee84a887aa18b176c1c24837910a1b4c41b8924a187007c0f650b3a16621ea860c2c30ea2204a85fc751058142f613582c2a17705ec0f150b982ee078a813c6bd204d42de18e838b070942d626b8244a16725cc48c50b18352065c01450af8326068c01450ad863a0e12122c6bf048942ae3ee870ca1533c0473f85db1dfd429e118813f04b9429613587530585428e268851c908725544215075a0ea2512850c815102e35b2849c22f2125238e0c688e310bb253442e494192aa250284fc96311bd42763a982c0a13725044aa88e0920f25cc483509990e2246a453c969114d425e81b891aa12b25cc4b2490d92462432485c8331215424e2688246a123237c4b18934a11f1f1c2628802a11b22f44ae896aa1170c741c05089a1121fc43f98f16a1133c643fa8f509ec33c7c7ab87f71ec1421e43b896ea10b037c3bc9078a10702346f35081a06e41ba83fc4cf0a3141be261906ea0fb12bc1c4507b84da09bc25a5079863a0d7283bc1d7043d41d64b088dc8fcf1fa43f38f16a0e73d643fa8f20a0e30b2c771506f8d721f1c401506d89ba4132835c8d110e325a44384855a0ae140241ac83510a941a613f906789a60d5a832c8d1117725a445d50638a5e14c4355506182fe1f0431b505f8776417618e84d30969416e11486b90475416622f87c70a02200482bd03711a1415626a9053833a1422828c4df09ba345a827c29b1dcd41361d98418a0971ae44015049834a089a823c231039e096a822c887112325844485043823239fa820c8cf0a01236641b88d8924f207c49386ee9163254c45848af92e622ba81fc177005140f6118825ca077183c31b5039850a0c3281bc96912cd40d611584e10a0a094c819c8cf206325cc43d48839246220a817c0df06b940b623d902b899a1462814c4d306b1409e26b8246a04b137c811c4bd0452141407688d7047a21de41a8876a04308a4076823d203f053c80ec87112d2213a122c22f033e091280dc7030df608c412d81d1039e1f8a284c22f0489141e284848f0a0d406611486b3097a08ea80bc22b0d86138412846d7817e089a36ac6d70d221b5280ac45109ba141a809c77709661aaa808c5c10bbd) (ReplayFast.packedGroup 6 0x1bc42a251ff9052226229bd09f0a6d47f62e585388dd71bac29c51fba12247928fcd1e50e2a00f449a91f7a13e14ea5f6c66d0cf62fb28fad03104a1479e2e185e2a3cb1c543af51dd8b96210a844d0892239476e3978544a3ab05dc7b051a38f7e1c328bdc6a50bc145de2e18028a2c703ec01451558d7a1354891513f8d7a090a44ac11b112a0a92860c5c30bc14226479889b054941ce7c382cf1ef141b635d86e6a04313ec81e485d90ba002a7b0c1e503d225ce279903c92d31d4c2af49618e96157a4aec1f5234525560bb913e92a7165c8ee42c185d20b023cac0630f29253603a91769263131c810492f89924552496c26b21811f9e3f39072924742247b0492180ee479a48bc04123c9245603691da922714ac8bd491189fa458a11dc22904750936115824c84a708ac129427784c209da13ec26104f909d6130827484f7098413d423d845208f211cc229047114d629185348a6f148c29b453d8a4614f2487c44720d90956115825484a308ac128424f8456093a154c26305510a8e13182a28a9f14942a742a584c60a922a8c5250aa1236e2be91d49143236c450488591b6221243cc8db10f121b646d886c90af236c42b48b3924622ca069c92301a52336491892090d7248c4354841919a210218dc8cd063520b6466882c909723344254829922e20a2478c91711e1211648b884491fb254c47e48f792a623da44fc953113d214e4a9885291eb257447a48bd92ba22f2451c9691145127e4b4849e91f725a447d48b592e622d245fc973117d209e4a6882692072554481481d92c22072377c9310ddd232649786ee916f24b4377469d922a1a7245ac90f0d3922ce489869c9147244434e449f9192127a1dcc8b50771210645b83b8904f22cc1dc431b91460c6a069c84101a5002e413800a904b2094005481d903a002a414c829001520b6416800aa29708bc8a5519580ca46528f9c6bd0dc547c633f9128a2df086c8b7518580d64612220c52d08810b0e13582c2a29b09a48a642798e3a09e288ec06b2239391e01d8e46a1eb0b5487a47ef89d61fba1bec07706f9409e117902682fb08cc0be432784da0c9a15fc26b057d0af613582bc848308bc1204243845e090a124c22f04910a5e1348296852b09a414a429184d20a42149c26905250aee13582ba8abf14b42af43c784de0f1a147c269051d0966118825884af08c412b504b8996412a2a2c52b0a8942fe03d90be92c71d3c4b150ef89ea43ba852c07f2149432629590c8a3df12bc255843aa3db1224266848aa3d7183c32f51e9838e00a28f3c2eb02b203128f2c2ff23c7057406051e1824200a2411c20f05fe208a84ec2ef2139437632e90dc86c301c413582eb06f60afa1adc35b094a0d828efc6a10bc54776023852d0e6615128edc2ff02b203028ecc159028146e62be91b8a3af05648c151d5807a46e28e9c5a10a5a195c22051d18e5e468282fc4f120bd226e466889a883f107c25a51cf82820ebc89a80d90f3e0d7a8e6d1130ebd42fe1358437217d45fe8bf875ea397208447551c984d610b43a882bc858309ac16082bf083e0dd249dc26b1275471e174909ca37741ac27f462d8a4a46ea30fc62d0c3d4716131836b054914ee291853a854f098c15351c385d210ac245481f8e7a207a896c07b04d610dc89651c18e7a153284ec26b213946fe01781ff013546f609b8028a377190c2a751b98a461c5429d509d885642728c6c0d70d5524ee3a8918c907f20fc49d875ea36f05c40fa81c4a36708548d9517580fa45d230dc61b0d55258e296807d0cba157a3cac2630e860dac3b882a723621e5249fc963127d24ae377892b0f1625264aa8948a33f084c8cf51b5842e46ce02180c6a363226c4668950a35f205437348c792e6231c24f51ad89de46ae40b851c84bb196c12e81e6a353134c20146eb8dd615328d3c2170086030a8d2c26b213918f610580c68c7318e434f863c91bf133c1ab474591be258c0358744a31f16ac8c751a3807a05c429d81c511ba21864b08860a187430c0a051a18a5601342a2519f8cb610bc0f3519d86c61e3a1efc3e907be12d204fc263013d466e3b88782a333108c214834e84b7096c89a519782e207128bac74b0a5a167c8ba50e38a5a1d242cf90e2a32b1d042a64435886210d425a492992c624a4377519384d60b028c8c74b0b2a463e394876c8e8b23ac88e440d84c6017404fc7450819027604e8001013d463621682c0a1a7083486951878a46461a8c5c87110f9462619284b4a22b445446f5187806614ea8c2c2630e8e0a9a8c1c21b05fe03228c0c4fb20fd0d3e1a7833f096945fe8808932a2fb1a0c872517b8f721ccc386483d922e20f2220c74f00e6157a21fc43f095211028bcc7270ed943d613090f4a2ef07a40f38011025e030a44ac8951093255442451758cb2157a8b9c011001a078a8b8c00d03c921964a68864a2df0c142d980c8a2db18043714405850a06b4200c405094610028b5c5530cbd427603f909ca2d3067c35f8636a2cf17fc373516589f220420f5c4bf0992339a0f3c1eb0032079a8b1c45b22b53dd67ba91631db60b4c78c516385ae0b6476a4f759be637a416a8de29d633dd477283d71d614586134804b051d457e27086c321a14576230844908b62f628adc46d08d22f3a74ece9d1d4e3c5c0f98ec29d3b)) (q (ReplayFast.packedGroup 6 0x1acc96453b583b6077c01453b38c1e1a0431a53b186460e129d7c4f303c241fa9d6c4f3039e095a9d5c1d104b14ea60e8907ea74f13cc0ee8256a74b1acc9ca53a38d664e5484c86d0a7431acc9ca939fa1321b4a9cec6d5029e215e42b8924a73702440a953998d4a198a249c253067742cc36843358676124c19a5393872a4e4a9cbc68326f94e5626380ed04793ffe7f98e3d0ad23ffa9c9c2ab07054e46095855d0bc94e3e3c487aea71b1ad42e99334a7170674200538989764cda1c3c0b9075605ba1c1c38709560e0a9c3c0df270b067c8a5535189aa4d429c1c13107360e12966c0790abd43a635792cd21d14e0640a9164a6ab1f849aa537f88be114c69a537d833e18d28f7c2ab23de0e029bdc4f50fc54de635e9054a6ef0e141748388a6eb20548b35373915e0db29b8c75105794dbe06f8240a6db1ac4847536b862a24ba9b4c4ef0a314d9e0c793658c2e05f29b1c4d104894c0635e84d10a1213bc40c93010a354d8641987f8a6bf133423e851aa6bb01dc15d535ba34a17929acc96312d210ea9abc60123e14d560eb843ca6a7170c06e5351833a09029a7c73105254b6e0bf92daa69b1aec8d7534ba206412a9a4c6ad22454d1e3988290a68b0a6c1b6508da11a0f629a1c6bd22cd4d0635d92b8a67f1344893533d85560e0299dc4d10a354ce64b185e4a66f0c5419b53358f021ad440353338d6a43a2998c60302d94cbe280849707b14cb630181310bc54cae05c847f044d4ca696388d0a61b170c9865327834a0872992c2b722794c8e41488c8a6431f6c3ef931f8f0e1e14386531d8f82412a98dc45b12cd24062748900a5ff1f1c97f531984fe0ef41fd5317874a46b2976c4d7020a09040c7819b255e1a8405080b900524484976815901b94c3e081930ea62b0c741c78131262713e41c2531184fe0fea987c0fd00514c3609280dca6171f5c487530990aa200a983c2b108714c162809303a0ae2012980c2190dc94bfe1d992e9898a4ba297ec4e50d8a07043eb825508324bee461887ea5f31ccc2a252f7a14a179297ac4f9070201dc1c252f385923e72978c8d912bd4bbe81b8802a5db0414120835d06ae066c975c73105294ba61ed88bd12d6200a973c4cb0d721de440252e5833a0ffa971c27f07f94b863078660a5bf180c0b752dd8ab61c3296dc7c107fd4b6614d8416a5af041412052d582fe1422969c4a907fd4b4634286e2a59f06941ff516d8d761a2c8b652cd92de233436652cb8cda1b52964c18704754b1e81b908ea58b100c961c4af06b1147627788190a394b060d58508a57f1af483952bd837610621e6c3cd06714ace95985d0a5771a2c35d86e4a57319fc37252b7825a0e1295ac74d05794ace47e8874a5631cd414845d392da23f42e952af820a448a956c05123b540ae274846f20554aae027828ea5530aac1bf52a78e560a42849c6bd21254a9635e9122a1e303c408c825321e24a8e4298880a5431cac904c045052546fe2d19208a07f01d481f409d8e8e0a92043c09b010e02728dcc02f237e44548dc529f80960a4a94ec50f09694a6e1e88274a533158429d523b8e4648ea94bc73700a6493a94ac2bf20be464a949c04f0e6a0fe414a52919212192a947c8d10a054a3639e857500621c5c940528b864e12d2944c03301354a1e17a83ef05294a16016873b02964a0641f8098a4a3175c32ac6550d5545fe39d917e85cf0b9c92852758e5249d23c9c5dd0d551e461e992808ddb1e443768792a5071c8c29c52818e4209ea8fec72323f944463a0802d0296444293fc3bb087949f603f82c0a4f71d2c2cf876ca4f349dc16086f1052a0a4c1ee833d06ea12d421282baa4ef0d241f3828ea4eb16542a252738ea60afa938c33d0969443e02c9195221e025a937c071018d43ee10890faa4db14e4848875ea4d700f41e8827aa4d318fc2a8526780ce102c15352658e6a0a52931c4d320f1498639585a30e961db292fc1cb02f949760e49120a4b701bc10780c6a4b31cac1495257807e1c8c29d83d111ce20bc13d5255807e1c8c8fb5219a4321d7a929c61302f949463a6872b249f464c15f829520be0a4a926c7370529492e02385a70189492639b8292a48f0d2c149524580de083c06051cb8a4a472c3165243808a0a3a920c07105d6030291fc0730b46031291ec0470b56031291dc03f0a7548e639f82d1054948de41d88391112224413d90fd054a0a9c26083cb062a138c24f88c1083148d602e82d1237d47860bb91e1227548ce01481d9028148c6155813f03cd48be8fd91dc8c37188c30d462d80d218b286fc75121bd240623b85188dd700e42e586ea91ff1b44451891a8dd717d448088ff213e4404375522d87760fea915c751057d48a631883fc823f0c94386411d8d4a178a002c11f000a0472913c3eb0a261232912c1c900512eb63368baca44713b481e48438b92210a905d20b0be9488627a84b4a43f21c480c4421884207a290ec3f10c65478e02091e2838722d44374117822e070a90dc67b0cda2bea8bfd17f0a9948664999217a202447290ac19902f9477601c91dca427484c65281b51ab5484e0dd81b7192548468488534904b209408d520f808e1512906c7490ed941ce2688508909341cc7c1482590922092905c90311c148260398960a40f011c902c7290a89480e2578442a403) (q (ReplayFast.packedGroup 6 0xc741ac50f189ce43c2976d42f25d94a162c392848dd7158c375527985c649e2943c56d250d208e0318822a7931cfca0453b9845e4ee29dfc4bf277d080e02e82029b0700dc6c151b98afa46e293ec75324f945fe2b6917ea45f15e49175397872250b29a7c721269d304602f8c10a6ab13d49aa52e58c1e4e5a971c6c527914b2626a92e4a537130c9644087805a021a946c4d325c548d62c49234a3fb00ec94d4bed85ae4a32210c03723f905ee0bd8420877319dc5f6422d84ce0ee2069c22d01a521061338840904f099c413431b84ca0c6aa21c38b2885511626393c4a573132c95c5283807e4a0a04ec06b01394f1e39a93c6a66b132499a52af89ae4aba960c6bf2581437e32d90dea4ef0bd493b5059897e416214bc731052d49260299248a5430bf495052078b56481a4b4c07f12d14536029914ca88713e4a1653c58d6e4f12a20c6b70a0641ac9e2543f8d66130c33d86d121324edaa1ed0c923a20d5aa1dc5092246035485854398352092296dc4cb0d7221c481b823b25b6412aa1bc2ab227950d625d84fea81f1adca07543389ee04fc12b5431a85a1c341df905ca85f04149a8542d855e422aa15c8171f854ce627d812f10264ce412c54298d821acc368542788d6141a447c88f04a1509625584a1073e0d62a11c5e30d421b82a10c4d504892176067803510b9507e36281b704a1506e097903ca55313c4954541989f6203aa0bc1cf09e610e29a4c4af094609fc1ac52c389a64b0c1fe52b98d7208f2373c4ef269235a427c8d1f09f6326c5b7811909b6505c95c8d670d8a094c44088532832506c373941d8bd2053aa0dc4ef269220546b4541989de2dbca0b84a128314ae627793491ad2205495c541981be448c62280ef1ac94ae6a0b84ef26924ae46b4541789de4d2435d8d68a82b01dc8975407a80e178aa09c07922694d262778b6f281a13ec2778c9b09b613e468f8b6f02321b0c129903112324d2462286b30da54d2627d84ef1936136c27c8d1f16de046436182531102214c0a780df2062246425093490da5504641b8252a81f03bc11e540d8bde3592a03d13500f2177aa02c49d09ba13fc204836ca7e301c417580c4a7d7011417b8d7e852f012c1aa8296883b0b8c49d441b883a125c20d42c3858641fa1a9c73106a60a4a9e7c67d0cf64f2e33a8d74a69f0f5c13d528780d645fa935c2f507fd47de01f91f6a39b4734152523980ea07b288fcdab1b6615946d64d9b836a366a83ac06b20e9444e01f872321f9422600e911ea0eb1d1c8444dd78e4649aa6e8c7e10ccd36360258d8c9b9350146db4d9180ee36426e3c65f03d936563f084429b27075c1104d91846a08c41bd81409b1f082c0604d8d8e620d541494d898e92463a6c2c1591b4536066cf82cb1b6935fe1a6934e9afb1cd49434d7993be03b452644a78966129c11782350216043c0258358982315a42a64b2998222ca252fc7430af20b2c9174895846608d49f5482386d61d0c44a43319b4636bc19887a51b890cc6a03837b07360e441b18115280a1eac9f4852d00f2363419888231b6a367c6db822f0b9a30442e68233045e08d439f82cb14be27dc60e802901d635e252fc5cd01da03a452f8d799afe35f43b8884320ea1e3a608ccb301da3042411cd791b2636546c58d91279e1dc43a187111b121e3c16589511292226c49b82a50ebe019c2b088231b090cc6a028445066235e46c98d8b1b224f3c6c482cb166a26049f88d8e866308bc59483311b0237446eb93cf05963722198c2310b9a2d145b88b230662138428188cf2062094c361881516fd3636a028dc7029636326e3cd931b2a362c9e58d910e86017491c9113281136366c69405045e2ca4a0685cd1b8d50366e882d11bad476611a823100da47646d154079b46501c11a823127d201e40a08143074e05646d794051b6e50342e68d86a81b35ec6c68dc79b8e08cc11a8d871b3e36aca0590cd1b39502e19782c91965502638882d10ebd501e35492730bbd50166d1879f1b89500e1658ed6a8031ae42658804a7ff40cc281527380fe49ca9fec5870e2e0b5c94253fb91562352888c56f2221217642e818ca7f31be40144dcb9b9636aa9fbc52d0bbd4f3e02293cea7eb1cec8fc53f38b461db29f8c233046a14ac0238028961b2ddc58680f516852ca65808b3501ea2ca29f7c3ed0c754fae134804500513636119823527d643346c653ed88fe0c1a6c6c02d006636329e9d3d311194fae018802d1b112cee07a8b3a812b20ec04a528d80be4a329f4c6a90bbd153e02f854ea7cf17f40b753e585120d5a101c2cd0406026a9f1c6fb0f11226644c88f10aa14f862ca89609b07360c13c53df808e010c31a53dd8c4a100a9edd04504f1372e6d685671b69371e38d857b241614e26c1c88d107a021a6bfcd83008a372a6becd7f00a6011c6be4d7f9afe01146e353d991e2253a9ebc6c30925465e31f840700b607c48cb53d58cae10f29e9c8e50a794f4629685e6a79f08cc11a829304d21bdc0144dd589c2140a52fc233046a297452f80289b1f363c2e685c91b19363e6c785cf1ba94f362cb859506154f2e3d487a51b1e161c6c853c9836e093a94bc75300fe4a5a9e3c3ef05214f1607a823ca7870aac23c830ea7831cbc3968632a77f1ac498253bd8a064eee46188d2a7731afc06d86aaa76f) (ReplayFast.packedGroup 6 0x1f4449554cb89ce17ec5648acd10be202c40887ab0f9e13d43b287611aae1c3414d87d91ade1b140e0825325f6106aa5bc5fb07422b24566823109f652dc08954b1853639f2a57d0c3083a2b3426985fb0f621ebc3b2876b0ec252c427d94aea187134c22284bf21861de4a65834d0f3e0e8440884a909b613d4a6e84fea9bf069424554dd91a240dc25f848b034a100c3e08800a9b739ec74582d70596376ca498e7ca9971e1c3c28779088a17ec9fb94cb0bc61794352855529b63c3c26d84a9097e202428188d1206e200440287c10d6a1efc570870ca9b7368c269907b263e0efc25a834729ab393478081471cfd532ea658f0f022a1e1c3c28779097e11143cb94d509b6140c46788d1206240dca598804a9ab17ec9fb8da309a6204c83d94d504fe50c4a6b80ab29b301dc18554d7a1e644d483454d5822a12fc22294d30a0e233c4689031206e201434886b51a5e32ac26f8252a9a7422c09e893aa99717ec9fb84fb0226204c3cb903d09a61de46d1907b026a04ec09f84bf09a6111483f842f225a532c23f827f061602dc01489550f822004a68c971299f236428354cd89ba3472a65c48b1e02084c0e3820f0052379c2de804d2993052c72654c78fe22002a5dc4f92159522e06a9068a4f70efc25a50c3a9160e84a5d90c30f4a204427a848b0f4a204427a841d0742202c8e487610eca17ec2b094c70bc6179435286a10b2a154c93d90c70c65531e40884ab09a6531c1af940701aa44d4350800d20a6042aa63c34b1df23db47a78f711cc61d0c2e687710f16530e2f99483920a253a8d1c6b515c1430e22285fb0f56141c4688871119e40c4a5d93f70742107426994c3095212ac26d880909ea122c86185e30bca1a9435085c10aa615548d1835f01be4ae48298c551812520c61751a384d20fbc14591a2a187122c269868d2186473c03685570b75430e1f683ef218553160e0824ca187430c054914f0b2e18e2861c21f0b7601d42a990c2a98717ec3d594bb27ee0e8420e84d310260cc42f185e50d5217042aa907b293652f438687db077e1ee424594c1834a100aa5ec53f0f961ce2198c8130bf60e842698331239e01b42ab90110b7216ec34694bca97f1bd437887e2a97b122c3ed87df0a7e4222198c3a106960cc4a4d54bb8bf64fdc1d084d3046213ec089907b296f526c40987a5296d52e640186ad049152de269907f207a10bc03a81350916083410981c7041e16f42dd802921ba0134a5ad44d080552ce34886b504a632aaa54c34b0481442e1948e8f1d163a1c7468d970ee21c44a4d8e7b05ae05342e6910b0f0652864a0888aa917107426994a129161d5c3b2876b0ec21e8c9fb94a9296352bc25484ab10120d641ae826907de501c35285c1234552be40991c9295b15847848f011e0e3b9c3b887430f16253c4788905223a17cc77f85c90b2a3bf2a55c4b520f60c8438654a989f652a440953f78a5e4fdaa54d1c90f9e111428388d310663c2483f8f071dce1dc421782630e86122c3c581ef041a083c3fc89471d3e379c3e287c310b624a4017800903195236269948ca94f01ec49654a599ae503c60a54a385160d6aa50c5fb0f61527e9ff90eca93b0a2486680c10b71107626984f907220c7484592f506b210744095403928a1e2a805ccbd175e331c63284df27fe51ba7d8cfb12806402aa4dc4d307ba49c2a4cc01f03d1525e0368258a92b379c773949380e20aeaa48c0d9064d523e144835aa91b0d64a44c3dd0969521e27d88129fc706ac1244a9987ba0d7a214cd4308522a64a3b4fe1928a1bb254cc779097e353435a880512e2236454c90eb1a252a6627c83912116521c283477f8fb61c32214cd43085251dc6a68d43097e522468990eb11a240dc46987ed11aa227c42988710d6a503c402880318721dec3bf87c3216a2f5c2358f2315321d5c3d2876b0f463ee47e08cc30b9a02340a6836b05b92a6654e8a9929161ea41d08cc3011a3f842e6814d022a04642f28c8f0aa613ec12b8d4f036219d41034fe19fc23f8c3ac892aa91717ec3d75489a8ee13e425f8391063a4bd484594870a0e23444388d4d063a0e441c28a9b153e503c61c84d728771afca1d548788d2114c69d82ab1985521615580bf061d512e3c0944aa9070464a3c442988521de46a18445097e141c4689037100a1ad46a6548189ba2152a3fc8d90a0551f6217907ea8f705fc3e086388853350c214947799da51b46a6504584f64114153537d8d1a4df2a39c76b072a1eba214cd4d1a8612fca398d1321d6234481b887115362a7c35a940f100630e43e0822f09ae42d4246848728ee1dac3ef87db084610a425a83210e1a0a0c29f8738a8f31b141295477890e51d627a8812a8e70e4418e84f907024bd4a39893b011151ce18e8391088a0aac1718d3b06b2137426b8d4d0a0630e44688871281d51c608a903ca8df04640da824ca8db12fc999892f12e2126446c8504a8d713cc25a546991564e22a33c3a104fe4d241fd546583620882a31c46b0a05491e0259246a8c31354960545f838251763628250a8b7134c13f83a12692100aa2cc1a50c71515e35c9394a8ab492414980450b79514e2f487aea8a3119c283544f87764a32a26c4af06bd512e0788336a85b0e84a16544989aa1422a23c5fb0f6550b605f827f0621502626983910516)))) (q (q (ReplayFast.packedGroup 6 0x374c7ca8367118d559e35f9062aacb09fc3869089004614b4a4e556386be1e7c1ab4da5917e41fc78e8da51dd206c4463841906ce3472aafc4d30f0e0a2c1af4a69897e29a482395330bf654ecaaf850511a240dcab09549218654f2ab0c4f527ee204c1dd84d5033a4b2483d83fb0f821cd4401877f0d5a1704a038248aabf13d42fd93f729f353e4409555da5b621f2aadc4d309ea0eec117819d096a0fec1a18240aab301ec15f537389be43ac18a9373119d552625f8ce321d623448618d04aa7b543c62990251a5d29a627a83bb097e29a42fd881327ee1f3c3f0953b2a725522a9dc2350d52177c2f18557028129a627a83bb0462521c3e787e10bf64fdca9c8a6920fe06c4a9d8ce3177a341c61090eb08d619d446888d31e2a21c43f692b90296081a534d53b14d154e627a94f98776134c83d84b521a60c843bf94e38eca0a2ca5e54c78d724092534cce3177a341c87592f12a7906560ca81a70051129e25f94ed085213e45348089094e5564aaa94e10a0a2344a63955721865532a63d4e1097e02243e784f92aaa1414469883311a240dc46788bf2062538ca368cab1ac2114c35f868d033a13542fd94c6a9c7067426a94e1097e1414469883311a240dc46788bf206217ec67a8c7508a61a3435f94c7a9f2531c1ca95390f821f2c40194550d220fec129811529c554e60ce95392715531e7dd87af1f7a1de4a6344a78bf60d8c25f85612a8a429ca708f1d1e2a140c37688d1129e40dc48285f30d6a20143bc84a728c2430a253c3912812129aaacc4f9097e521ca3095552aae51b4aac84dd0a0a2344438945718a55566a368d60aaaf33d4229928eaaab0e4418e908b0ea253d4a16c76b2859554e1df87e2aa9b043c6b08c5308a603b4727554588d6114c5f0548588a6331a534d4ed085254dc2fd80892a9a5214534946d2a8a5502a61d4c30dd95546835850494d3553c04487e1097e31d468384e10d8a141446788d1206240dc12981150bc61a943508a68aa9f073ca19554d81121f843e79537077612fc8539549aa765522aa5d0330a09552663a8d07177a551e270846b27fe507aa42c76b072a5212aa2c3bb045e1354964819d07f61cd457294eeaa871f2c3bf5541a21611a43e8553ba8da35dc5f9846b0cea141c46888d310e220cca2b87fb2a76314aa9fc7650efd54f623586750ff654ee3e09136aa73492431c513789aa44daa9bc3bb09f20e446d1905caa6b40cc12954f388d211ac5d74a69897e29a434681a50c6e1f043e5880329e6543aa99c4df09c2320aa98c1a5080154be3e5870caa5b11ac5e5552ba25a24b4a94c07704b1549e13f8309062202ac4965525925a01dc81e552399c651b4697552183760812a8fc0df2571547614d844f1f29546e2298c98939f28dc573941f139d546625784a50966047aa8bc4af094a0ff2099c1330051545614380bf0621544e0c88028a7a314bc9e847bf877e1efaa88c3fd07fe013c149486b90d6235aa87c6b50d72314aa86c4f9290e42de18e813f286642dc85f8388aa1717043bb44a7863a134c845838524c60d6413580d500ee129c13f8289249e417437f9509877a00a2a7dc4d320ba41ec1df870ca9db10a419894ed19fa53eca83cd2526d635b2a80c36d08220932a7dd50129f60e546678cfd088a35b427c878101e236dc9999505125e25944b68c4b0626126424e88bf10a622ac26a84b5066a0eec6ab80890f9e105ca7182c9022a0532a80ccfd2a021de4a81950589921ae4a2b90871009540ea308c4aaa0333f46b684f909921ad43c08db7100a25bc43b93c5189613542fd94730f5e1d844978313223653d2a7fc73b245d539625f94e10a06233c4689031206e201434886b929ca310aa7ec7c108051dfe3ef877ea9f71e7c8b24835906a235aa76c429066253b2a7cc7570ffa1fe433487c10c7218dc2ca94f78d4a177aa7ac38129a60e12a79c4d5045e0eeca7754f18e9e1f8aa77c4f90fbe1f6c08f54ed888a518488554eb9e8a3b5c1658eeca9d339f473d82cb1d15539e02685bc823f41ec08f84b4a9cb2e348768c08a9c70ec4257841705320e22a70c4e109ba3262a66c4df29994a3e25f8cf51a0a1374861928ea9bb01dc49d54d380ee464aa5bd1230a12012489954afa8ae4b068358506a21712fc28388d110e2430c62994571a09430e81b88712666503c61047d1996a51b466b4331a1862b3456483311ada1f441a8879f07220e846928ccf21a6202c6ab91c90536122c436ce4b26a203bc62547d19ada1ad43c387850ef22b2456684d31b461f44650886d1a4a139c08c90d31aae3a5c23f8be928de21f481b880509964b046254e979d2e39fa869c4f52642204a74bcccf1a4a355c9ae904e90db13e4a5d80892862534a3e8c7d10f2e13ec40990a710d924ae869840290db34943e78ac9159a134c222907f207a06c403a842f225a04d46ab904f199e11fc13f8be90616020c05b93b5005235bc4aa86750f82081c3fd886d12bd1f462fd916510221ecc69284f50ed61d846ab82bd209e333a198d0c309a6111420e8d25295e0e8466785fb296e3284273811929961e9419885e30bca1aa42a9927d1ade1b14129888110a6442c27a88091aae0a6c3eb8e9686631e941d08ccf083a34945658ac7066213d44048d5705364d7477a8ef11dee3bcc3b8873b0eb6) (q (ReplayFast.packedGroup 6 0x54e60e086c52a6f13fca95d03304a154a645f88af0536113caa6550798ca1d6c66c54a998121d6c62a538ba26e0464604431782860f240549053299a12fc28288cf11a240c443883171a3a320c0d2877304a206c40e08d31226e1a0c30786bf044619848b4895392a618d23b9c8d1206e1a443628805100634c43b987c11ba71a0c3079168862f533425f850511a240dc43887cf062e3f0408c8c9919561ad4a07880318121f046e94317a99a12fc28288d5113e234481b88cf20621f3c18b819d2966201440187790f824e2ca2d8271290a374c6638d5d05bf02443ae82de9ba74b241d888cf117e105c14c819d119e134c25f92c927160ec4a548dd2862f533425f850511a240dc43888cf20621f3ca8383172a4f1a4435c82531811541ea0a87511cfe0e8415e505389f6521ca9584d3299a12fc28288d111aa40dc429903d022a0c64829950f0ee62012829d4cd097e141446a885311a240dc43887cf09a60c64a878317900a0c5caa44319a0fe4d44829896301be507489543178ef212fc28288cf117e22bca7c849d01d2114cab683a11ba503a618b8319093a09943bc88d1206e21c446788bf065212fc35c904b04764ae4a0787c10e3205fc074945b0f06521449e841925b2105c0338171149620724a1c6b910091dce468903710e2134c1948c2f20964ae4a0794cb0f8a038418dc7730636250c3c154f9897e141446788af09a60db414d94cb182a0694a3354cb91a2233c11492db0762231aa61c49d06ce105a97ec4e704a546f696d8c4a9f5704f48de4fa984660ef482e4da78d72132c253823a940709fc1764133827204ca214c289034210021dbc0a929da10a42b083b717d2369c67e8fa506c617eca308c4b2a0a280c3bc846d28e6333a7d2d50719f93a6674c935d1f29369e5668da709ea54dc7d285fb2a7653e27d2cacd046254e4a434da797d2355c7d284f907220c7497a84592a1a32840da8da71d7a42ec82e4fa597d234947d28ca102323ea4482876b074209fca6b830900e20c42482cd251aae333c9ae845512093ea65f48d5708b23a027d2cd571a4a2fa47d28ccf08aa0a6c2fd90b71dd13e9627d876b0742549a563c3bb045e13540ce92c907f61cd4a77808892530a1401443b781520edc67e89290851280e62595051e3a3c543c094c29253518462595050f0235b21dbc0a929da10a4269942d076e0eec27a953726aa556c6928d6f1896204c3ef92db10fa17cc650875b8232139ca3c45f3a82e073ca9482be876f02a4a7684290be650b466783b7140632822f9c4f92aaa02221dbcd57285a333c22b85fb1a4a046414d90b71f2a0edc3d2879b29950edea168ccf08ae3eac2fd8fa70e761d6c1db87711f521e7c40884a90be50ede5658ac70ac21e2c4a3894f125223c41db92fd1ade152c2a98fa4a16f4d7497b4a699d024d747744a039aae115c27d9487216e54ac692890585363ba2253d087209502a6a768429094e29a4805953d0152280c482551b81da515c9c494b9915621d2501cfc1299a12fc2829557033a280a7e0c4531a3a046464c4a03919e40c4a4280bf299a1a3411181b1049a546a482cefb0d1a069436b83ae815310a4a7684a714d2402ca169485094e10a4a76900b14d202a479145f389a61ecc3d5834d05db06941fd40a9897e50b4a6684ff11a240dc43883292a7a17ec2b0893f01521e5c3d287611f7e3f047dc82bd0ee23e543a1878b129e23c4482911d0be63edc2e485951f6902a60ce84bf299a13fc468903709a617eca9d868d0152280c40982ed09520ffc1fd87c1069652e2501c55310121d3caa9956a8153453c05485ba927f3bec78e879f0f4a3c6c78c87110ee21cec3c58947127e1e0c35a940f1006280c50387c3125154f6a9e84fb290e54ac3e78231299a12fca1694850a0a233cab893511df636941d8834eaae3533425f942d0a0a234443888cf117e22bca4294870f9e529489b954905364b6420d849d03620db408a8258aaaf533425f850511a221c4aab84532adf515c621553da99a12fc28288d12842430ca9e9556a90b11a4a42556d9886305414d954da5b212741b655499886503c6b05137985e503c697500b894e10a4a768a690ac244dc2fd95451e2a3c74aa48efb0f3e1e9478d8f190ee21c4439d878b128e252449f893720161d7c16283aea0173c6438894cd097e140c77d88d1206e0ca41d0900b0f061ad42e685c91006393c78887c10696248c2d48f74aa9355147915137894e10a4a768a69299a12fc27d94870f9e54acaa28503119e234489b8da51dd20ec4a4e90c32a9a5522a4ed4cd097e140c46884d325b6310c617829b182a0e8477d5137a90e17ec27d823109aa5274ab684b52ade1d3c2a991370fc555be80885e5026a0c9aab6d54509f6533425f8503119e521ca9587cf07623692a4ed4cd097e551428188cf09f608c4a4e956b89aa12d477d833d03560feaa4ec4fb0462135483d8113290e17ec9fb84af077a55ac1d0879f0f4a55b42aa85e5027604d4014949d020e0d7aab6c3bd077e12bc2fd93f70fc6154c80885e50e1a04ec09a955f020e00a2ab5c3b109f608c483d88bf2a8a521ca9587cf299a55b43ee8dd32ad555b61df84af0bf64fdc3f1931f0aa60d64808828b0e194a3ea9e928ea26f1ee489b556b979634c495e8d1caad31f044014dd39f82) (ReplayFast.packedGroup 6 0x13cca4ed07f085e204a6d2c231015253ccab884d306520f246d28efb1e4652743cf84f3096a0d3c19e8f231daa3c6c72787a50e3a00dc78c8f1d04fa1cec3b894daa93b02a4aa29501293a3ba2ab8c50721d654b26d2c8cf01520ec425483bb299a5514a809487097e1f3c6d2556fa81e4e5468247e789521f9aab6c4d3289a0feaab5c27f07420d6a6c9c4731b2555860e38366aabb20bc4a8555b864a542a9cdc5ed273553dea7b8660a7f712ac4095389a7f64e22aabc5530b6d5556aa8940eaaa71b1481a5507aa0e32f2aa6c0ed1c99552614283faaa4f0a14200551b89f20e043a89486aa0313eca9247e7877a1f9aa6dd403110d5296a6d92b51cf951c63e7880aa26f06841fd510b897a503a054d42101511046026863481a332f408c8c6481530344222910b01a211fc05480e9863a0e4497a84f92a020222054c143079202a406884bf088a11cca66847f09fe23440d288d5113e40dc43884d32a36104425480e92a1e44dcaa494a510060a6c3e0840304e2553408c8e951cfe39f43d492f681d3104425484d32a3612fc2228473299a11fc27f88d1034a235444f9037119e40c40a1811526ba549c40187c1080609c4144954d049a094c0d886c52aa619a410d80e90f9e202ca3884130d06358aa38cee71bca1ea41a58eed0296392a074c4bf299a13fc46780e928e1554ea9180c5043d55366418c99194e319414d875d05b51046a8d84bf088a11cca66847f09fe234443888cf102620443e791c9226e5524a52904f053654a43d48eed0822051c95c40e9897e533427f88d3106603a4aa08cc681d312fca6684ff11a620cc07495418eba1ff2074c8d1206e12fca6688cf2062549c4028cbd182a319407491e8aa4701b403a821eaa371114239847f09f640f425f94cd09fe234408a951b2a4554f6109907eaa4721c425f9548aa37521c3e784bf09fe234443888cf2a3654a489b551b897e5292a80c93b211551c6a668d5d1a5654a466a40d1a8c203428d8c5530bc90c5e0ea85590cc90a8e2f291a50711034618b83c9028602a4a3880d1077613c4a1b81d303ae4d641558407072a0b141b18eff1e123b9c03586ed23620a8aa65d3b10051417e0d283bd0ee5034618b947101a212fc82f887510e221e445588d112e2141424c84dd188633d40d2904b01da1f04a63c333296709c4200505f872a417c82954a989ba5542a38c0d12a8150762348506a71709bca8452c98572422a82fc4531df5417684392b8955f40dc43886b92572201406f877924c50346a308143079202a418b839109f2422c13582991f520c74a5d84d306c6034427084dd140632645578231290e04cc82e875105120efc98f83589407368c82f40d1897e141406888d111aa313c81b889f034a280c60a809108d21d7416e528f864212d28f4c22b206222bca8088c6a28312a425083fe906b20d40a8431b839a47a2068c6b909a60ca446894cb10e240dc95c940f2096201406887190635435603680c49407134c1d0827f2a791f9e1b3903c8be752a4617441198120464617431989a612d41fd828922410c5e18b8319208e1f9c1dd9355208e1044a99819d09aa08bc25f81430a0a1afc46888d5049240dc42980df283a5582208d533097e1414468841110e2430a208c8cf11a240c4438914086330c5c1dd9355097e134c18c95332ab610442f98c2f25b6234428245f3897e04642828c0925b62342208d53309a60eec2088c83185e34c4362955d04a51046a9984d3097e141446788d120624b6ca54431989a60eeca4387df140617ca18bc143079202a418b831908221f9ea91811918ea51b465547d1823231d46048cab0f02546a208c143079202a418b94cd097e10443e88cf50a0a347418a88d1114e512c6b047d1a99a12fc28287d1033a0c6446a885309aa050c35f824901be053c2f48813280e12a42e183fb009604323e8c7d1299a43523e8c8d1206e1f4467193331a5d1f46a6687cf119e54a446a8853033a135418c81430d7e092406f814f029a17a404194070b861f44086800d050a0134897914f25ca25841864411862e104468e8cf5298e310a208c143079202a418b8319299a12fc2088505097e233c468903110e240dca938fc104a61b1440984a90942200c96d87e70d063152208c41119c634ac61786b9126217b46974411a99a12fc2088504a2833f04a54875b28ae341a208d4cd097e233c468903110e23f04115824d08a622fc3e78e811e3a5054a618ee90822231a7e0cc7528ae302218cc4fb28e2533425f850511aa214c4688871290e13ec18c8fc120a5430e6719457185d414eab78cf49f8313eca4394cd097e141446a88531f820c6626a83189f83533425f850511a2430c229928e8ee7071c92943678276450218bc31702860f24054905309a6533425f83671f8213fc468881310e240dc25492db27164b243e088030d6a34bc08c8caa86cf050c1e480a920a6533425f94b3119e40c41b38c830ee6094a1b3c143097e0f240549053062e52cc4679031299a0d9c64c875b049a358c0d8917ca96753342824367a99a12fc46788d1206240dc1b394b310061f04aa64367919e40c44689037299a12fca938367100a200c1d0827f0ef21f04961554da59253e6254881286cf5214a668a691df63c74405879f06ce53e2a9ec3fb08024d243e087791001))) (q (ReplayFast.packedGroup 6 0x2cc05f8d6910da3284a6b81191d0a3a4c7458e81081e15c473c82111d110afe18c84d30a3234945668143199e3bec6d187b9077612d43db843d0ea20afc03b93a7120b39fc08c8ca08f6f3bec3dc83bb00f60afc3a68f0505aa0b647698de7051249743db47b985320af4a4a874d05b23c1218cc4d30a3234945648acd063209fc1838309120a355c1dd843b08724a341fd874904ee01bc3dc8727008600a43868235251d24162698519120a2fa422c8efa9b230104061490589a61464692831904fe0c1c0a180b3014e21b4445cca129ae410a436cac9159a558218cc4d30a322b340a18ccf209e3bec6d18ee71aae0b341dd84391bce01bc3db81c906310d06482834105d249cc8e480e909a60f240a1886d1a4a333c44583bb08e610ac5f4808d1b2237ec6f68d7b1bc2192425a8d6f275e32841be81191bb536460a1958291170ba46678d250532050c15d935d00f6095c65081191b22526ca52486d85d2472428b880c868303a4482886d08e211bc667847317d202341dd84d306520f24ac48de51af60d3ca4d84b51bb2378c1a08037059637d46f9871d0f4e09f46f78df7111617343b889410f055626482886d08de11c40a184730792560e1db80c890db0e84ac1890501d20e946928d570536367ca4d8ed110da379416b8ef12b0f1e9477c486d891634946ab829b0286083c83f8ca102325294036913510da35b2ac2c1191cf9560e48280e9199e145c40855818ea201dc15f557f80da0314abec00f028155e68b9806f0181407695c901d02995596ab282d3059a3b42ab2cde5058e378aa72d4e5059e0b346f954e59de20b646f251778e1a18bc8314905874a2412870c367077a12d2482c3a101d2134c1e481431a4a333c8708ca1023224148bb94e5077655e46c88143076e35a40489564aaf30eec5668071057e1d4421e81c91b220c62a72cd25023237766678d5729264d740a184571bba46f604883b71ad145de07483a121c224146928ca10232139c66791771aae0eec21c81b103a60724126887d1102214c8de83bb01d22b341e48143076e35a40488d7b063146f61dd80e909a6020c0a680df26a246f28bbc0e90742333c692829b29c924166928ca10232333c269814317d2023448282991b2245dc1dd95792acb55946ed5177999e355c22a8a68920b2fa42698905077610e43db8ddb1af612d403a831f02811ede269806f0f6e0302482cccf1a4a355c48294b0a1c30e848709177077649c60e79271282d45dea92957c9f030d9c12b85e3039a45da709cfad1c260b4c7c0557d81d20e8469290e101d2355c667829b15922b3477c87a52afa0a24ab0d07f2ac240f2abecee91de255ee16a8ed0a643037c82e50e181d20e846678143264254941dd90e124e310f43a882bf00ee095a870c3bb2af208c426981dd21c249c47ba557989a649043dbc2890f6d4c8607483a1046234940748ccf17d202345648acd09a60f240a183b71ad20324abc8d57077610ec990928f096a0d3c3f0877f067a545cab68629279e1d743938e3eaaf30a6c22a8e0c9b2336446cb557780ee01ec73c5575811e35a2ab9c06f03d155c622c8be8aacb0df425a431989a612d418c81a122413a6622b8e98aa0f00440f454fd80e2464aa72c4571dd150c6a0487852861536e1888309225f01c4897530783ba4c1a074c4fd01d150263c39408a95b06d420c548d928a24f29bbd069269312bc1fd4fe38d7e3f8a8bdc4f5139d404e35a85cd100936ce8bd86609b4b4dc485282bb00f61992074d46101d13606046808f19a9255626e84510a0525362458f229297416c825817f29f9225e1b6849d08291ede02183fa883b10742338451198d10765f0844f175d05d6046809117dd03a60ba87b702860e446d18391063a13e420e80e9272e4ddc3c3878520d253ec00a859a8f6f05d4054839114061a9eaa28efa84ef0ef40bb83fa846712bc2014175828602a42699571119e2344457903702ea09fc1d08f0f04661a9c222847104ee12ac3db835884ef11c422283a11e12368c13f8ed3058a0ca41e481430f6e5234783831f0ee2225c38e87c104ee222c4a087830d6a24fe25f8802912f55aca2d804902151ede3bc94e48d4f3becaa283bb09ea36049464233874209fc76982c509a60ca41e484fb20fe40f403a823308e2549477394871e121d0c35390dd07e23bfc74f806b007609d44439101242e15442b0863f129a431c3b1830a8d4f3b4c78589550e4207a413b863f110e440432e8eff00d615422f9c3a104fe12bc9a490690f2e166c020830a846713ec81e811520fe01d46d18efb2a8a54b41dd84df096a0fec189836d05320c1c18480430f461e5ca5680c282eb02a4ab888d1206e21c446790310286134c19483c929e63694a99893f0916101c1dd84f50466368c6d0907b096a3c244098313063e1f848e4842f0be61a9c7738ebb097a1d0c03388c702ea1edc413889712960aa43c5836b0ee239fc7838141003a4c82119c8cf2062234443880a9091608cc6c0c7c10d4e273e3f088128d4f234481b88cf2062412c2f94233902202a424583bb2a66134c3cf87a90f4a08cca4d840302fe204c3f085f3097a416a119c1430d4e1a8c11986a91b7a36d480988130fc21f6c8e487df2a0e273c3f88d811b663674347828b2ac924fe79184bf127d36960548da50916) (q (ReplayFast.packedGroup 6 0x37e2aa4d59301a25522acec0d12b2644e4726559b9be637941658de2ab33392c72c8dd905a25632ac9d46101a2050c0874d81828653b40bac1751b022ebaac6ce4b1cb237647248e551cb600c438b827b0b0e2224abac935279155267319139a2725634610552da0fe01bc8975389a71252e289cc0ed2271219e43380c2a57b1f5c95e552789aa069caa454c78aa6453aa5cc4bb0a09525e81888af049a0db40d8946b853210e2991c7ed04094b762f185e50b824b72572cae115ca00a294fd307253e0fea983c3fb0e6a0ffa951c4f308754a2e264833722a2201a861c4f3260d40961dd946a85435184150500ba0624b8a497c711250d0cd6078878106692296951814c854303441508c2f18420c5449747d18342549a150c6b90542229481282a1114a13f405480d10fa2402a452c4fd0152034425e83c919c6430c076887510e2214c4688bcb09fa050c45283b7204234ac08a808f02992296a99952d09fd0a86114949701a20f24a63928b1a4a33f426580ed062a515c4529593297212841508115023240f465042a190ea214c0a1814d076e55d214fc2a1053e4c8aa59c07503c52296263886f114a08e4a598332a973131c1fe83ff04e205fca5c559783320d9aa5cd4b9047152ce0bf94b2ab2b01b406054c7a92e0344ac88d2519fa1324a2b80ed062a21d445594c6ab270ec41dd88c709c6355aac8c4ef26bf205c9af54c7834a531aac7d0570a0955d6aba8be8a01703441e4814319fa2ef48058d01011e4074ac6c0ef1a09562e4b185de8fa3045408c90210fa23282ac4d057209555be2e49282a92f1f0406894972ade308418a957718a555be35c956eaaff023c680556f81a2132c3e0956ea92b13b4a4a557789924cd48a8944a925f24bc629556fa09625bc43b956eaa4b0eec9aa54f387524da2253c4a728ad52e6a5c8332a92f1f0406894969d330a6c74c54c385aa3e72a52c879294952c6076901ca92f30bc25390c2a517133427794969c23524425a4e0d81b617049454dff9c1a37fc16a8e1094d3539478c8a6905a237a2a4bc8170a35525640b8810a5e753946f48ee905a23c624adc95b11a5223e362888e9f0f0c741c583589ef344d4006859a8be717cc7c392f31c3d17ce2f982d105ae3de2a45c5530cc110768538ca081d310740748ccea8634a1c7894f8b85963ba274bc1d32649388625783e506b13806a798ccf08da2fa26eece211f460b247c54aaf89a60f74a4545f39c020b2c70540e988ae11b45f040d181a213e407443738996503a074c0d109b603a41e4814309de13ec27a8d251942355c557844529da35a41b9847f17d251bc0da8e9686e7050c06884ef07922abca7680e91a4a13ec650811909ea355c66785f305360dcc0648de526ba376a1b9c0e901a213bc69284f51aae0a6c1e485f302862abca768d69088a13ec650811909b61d7416e889d206222bc45f824d0eb60dcc1b681b11ade530c3e7917c955f03a406884ef1a4a13ec650811909ea355c25484d307922abc6ee827f07f606945f481b52aee42e473cc4591d792abe07480d109de349427d8ca1023213d46ab84a909a6050ca18827f07f606945f481b5074209fc2698307155e241473c543181d203442778d2509ea355c667829b079217cc27d8ca10232050c1db8de52afe39f28dec4cb20b546ae2aa85e4a1074c7c6f0d50b0e192abe03694d694070a6c77c4331823252c2068d08301a2280c84180d1063a0cc407491ab15922b346f08aaea35703448459083872203422f9c14323790cc6068838d066211bc23d85f3063a2aba6f0c31d09a609fc1ac8da328612abe044875129e9252e2b38e328be703441c6908b01a10d062658aae86631fbc06842bf877610e2068c0e90792050c1a082bf088a0cc40688d251296328427390830be5252e15f8331129611c4a80494ba392521a068c29908fa11ec237949305764d7403d95251bc2525473f80d1023202345d04331857e111407483c9028646ac69283311942139c4a5908388fe11c45f48d57036a51bc43f94ed0fda35a4827c08f0cfa081a74bc87f011e19f43f6820692970cc407491ab057e0d042f9cd25199e328408c84d302863a5c6d18e7f077611cc25a8be9222e420a198c0e923560d0415f8d250be60f240a183311ad202441628143209e41fc6f38d57039e03222f9c0e92356333c2f9811290cf01bca4b45f381d246ac15f847f17d2050c1e483311ad219f4047844517d241fc81e81b1040e219c438903728c209fc2698c4b0be6132c4a555838ab24b82a52c971100d522e1a284b49bc332f468e8bcb190602340da8de0a6ef41fc03a903ca51b03048978043048149767738e7f06d63c228d5c34109a646aa897c0410181241613b806f03c5222e3b1870c90db1d2440947b9a1e644d41ae474d8536115c7ca43198aa6177a15fc0e906820afc269874d06320ac428c8d250286222c13f84d307760fec94680e90a324ebc6b7904717d218a43dbc6751e051d3615f827f0632134c28c8d250f6e0c443a690bd00ee01ec12b89048f6f134c28c8d57057e09fc18c8d2515922b340a180710f6e2fa43dc8ca129ae04640da8e7904ee078a3dcd07f10da09fc26982772ae61ee481e486d84fe134c021804126ed1ee69da912129151ede18c8071225e0afc17990a509a614646ab8d250286) (ReplayFast.packedGroup 6 0x2a96b2984e5154928ce361824e942328cc9998a10accf138c9eb9665963e32749b58c6cacc7114c635469b919e1a6c46356618be217bc693565f8bf60c64a7885deacbb17bc078939ca5b3138c96c4cc98cee3322b2dc66d166d59663368c72999b19b464f4493998a333462f86c509ca124ab2bc603020a05bab2ac06d00524fdc30185fb0185594e36184e1092559461de9252ac9f233436a564d8cf61ff2b25c7570f5d2bce235964b08a62bcab25c453176a2f749b58bc0ac931e049df458d8cf2023c2f8858c906b20d428356478cda19dc669564599f64ccc6b556438d82192aa4cc01729314e363c084c9271909de13f8276ac830744ab087070dfe1f8ab1fcbb717862bd49b58be4ac7b34545b28d5326d633bab1dd18b273558e609793ac882b139c1158414a0d7511483594b8ac6f13cca0d5635825e4082b19c4e7283d57aead9908ea5d74204460404f86ba013c975546b84aa06c4a354943899621c481b92b91286037caf5512782fe449a8d6c7c723594abe35f92aeac6313b4a0d4415a06222fc463824d06ca1052218c43106e9203e277880e8e6b1cd43e652e58d7e4b92b0fd5ef2c3e1c32abec06d2afa030a91cc019247152ce00c94b2ac5f5184243562da0f60d9ab15c10703360902b14c4871e45589e2178486a77b13749de492b885e4ed43f390c7125558967268de7028a39faab9d26b2ae5588e02280c0ac431a1ca454019803e00640a0561fa112008c0a0561d88fe0a140598306ac371ef41e3561987664bee27292faac2f09cc66756158576524c03d821cac2708a41158c08ac234ea4b07c4a1048956f60e495bcac1b415c4b354398d7e135c0839438ac1713b483f560984e63b92b03c4b907b5581646794b8ac0712e425d8cecac0312fc40255ff809a44caafec6bf219557ee4e78d90a21b1d3c88641538bda054aafcc3150982127aa56c6b5211d4eee1d9844b2959201e2628806882f0ecc26e93f12776105aafbc68d0dad570626195c0aaa7117c79154ed8232554a82dd4ed20b557d6108907ea77b111c9de55f385060c22af8c187035e3a7aaf7c02100360502a35c49d076251ac1b655ed88961062af5c77906b5548633a9520aa0f138c1d988cb2a0d57a63bf8812abcf111c9f855cbabce572c6a155e788be11346ab55e5878610eaaf1c3b307b157860778e4eabbf1ae4aeb55dd803e00440855433836250caaedc4bd0a09576699490eaaaab12f4aaa50658766111c83255d788ba46ec94d55d5850202cc18855d384d209ac18455d18082042a94fc6b9253d573e3f08088ab9b06dc102432d865a231aae5c4531a75572643b9394a3ff0f2c199409d80d647fc04e55c7902e4592ae2c4e12971570e40b80caa6474c8c43955c1a1022344adfc45f0a05540e2659502ab7b0f04a1b55bb89c21412adcc1d70fc245f2ad6c3570e6256b2adbc35900961cac14a55ad808a0a52ab8c72b06b5551643c950792e241ba94fd29f20dd540e438903720b60f5482553bda77a243aa76c3d720955296a1990bf2b59517e46893f189ba140a842c4cb0d7221c481b9084a797010c0d7539b89ca517a992c6f10f99421695c908510094936029924ca5f70704362841925f60942832c4ff20ca0f6294fc96f10ee4a6a935c011003203028d6c6b925d144de35c84cb294a4ae2829c0210026042a7c5cf8b1e313f06025804907f536060a48de6959b49ac2014ac7939e541c086433789760cda4e7c017001a0432353c023002a04221dbc285226d0a8602093f081530a8485380a882eb1a9cadb40e989aa3f02068d151008a0fea054d053054203a427883c9028602a4239847129da36040648de71bfa1ea43d289cf1bde37cc3478df10b064f2c5f740a9a0a60a8407484f107760f240a180a9076e03441559437072a10ec1c095a3264a1f84252832503ca44ec01393070efd03460a180c91c0205d2054d053054203a427883bb01522b3456480d1055650dc1ca843b070207243ed87df094a0c94aa4870d03424c1a068c0a902860f241db8d6905422b340688cfd199e2b1c62580ed28ae21d4429939b1ad9414e07482a1073240aa7e0c19d253e4d42074d461235a03a422280d11f8233d46ab95b920a53f0607491ad2a06111406883c9028653b4aa2957119423f04adcd4e12aff41aca1a5571ab761394a1a88d111a621c43f69457171a313c0da904eaa8b33f45de8c751a0255fc25f94e1036a19f4281886b040d540e05495baa35b13341508399235903a6a8195b90792050c1db946101d11a9eaa2957081d30a8407483950d4e56eeadd8c4a81d3050c07480c902eb05d46f45503ab7202a4a8195bb8542034467e945710f225c48b29333214156e626682a109f20e6428c55b7aa8a355aadac1b1049d56ce349864e90030cac40055b18e561c9c20055af8996416c42e92b89b67154c6d9557faafe2ef2ad6c13f07054d6e9ad8382ab571c0c37d87e2ab530a3420055a78ea21f8aad2c32326a5568e136826b07014c9615b932500ea0e0aaa4cfab2a9156862e090ca9ccf3efc7c1832f1ccd45461fd930705250ce68a88338ab3b0abc1c1559383ba0764014554987064ec415b8028a273012402584008fcb1f9478242a1a8c20a840a180d1285656741d782c505ea0bfc18082e92b260f24aa487a90f3e44e4ac6559f8fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x53ac468972910e208f2b9cc4bf22be31745fb8c6318ae316426f9440ae6f412c622573589ea5b74239807d057d5cce01484a902f95cc6063804102d55cbeb6e90a4a7db58749f68110ae1f5c3c188572d84d60c1ab95c11102dd54a663f8c9509be54a2b94cc030bd63012513ca270bd628bab93d0b72e4b48aca3a57219ea237c4b7582d11ddd4a162458a692e3d36e676a832f1e3536d66db8db91b5e36d46cf8d7b1b0e1c4402e82d125094fe613487312a121e22962d72108e6380c26982bf08021e240e481a127f144e626992c48e4f1c9c39586f92b6244e4a89816eae47004c0885721877613d4b8c8e0cae3f122cb788f172d223172b8ec7d90fba4c7aa84c4d3068a0a24a84571b98ba4efab8cc4f520f6434ab8bc2d118c1544e0219513018d5c5678096691dfa15ec6f352c3a2f6122a89cd13925860442b83c4450a0559a67838f091dfe3b9c3b887432e0e447262ed66908d2114c62e56899e0e3c0477e85c92d115c4e7a18f291dde3cdc72b806b0dd5579627a87db2bc95c460d08054ae1f0c2cb86c471125924de7838f051e121c4439d87710f16252449b86770ebd5c2e7838f051cfe3c2477f873b0ee20194b8385508cab175c6d18654ae133c1c7828e7f1e123bfc39d877100ca15c43c593d92381489691291a4aabb134cab5827f1f0e3de27e8ce691fa23f3c7c28fcd006e1cec3b8871d065e1e2caae827cae0f4f643c557059d023c540a38e4eae0712fcb80d15f16322c8c57f8b172de7137c835567dacfa5b44b798e54adff17aca7556fd8bde53aab7dcf7d1012195ca7856f589a6408440b83c92ac612ac409874f0cae474c10c96f52a2e3dd458a87c116625be6270958eadef087c2054cbb9d123d0c7aa8eef1c0a0dac59a8cba84331294257821908e6431c2014cb39ea63d0c72b8ed91ea23c5c2e6832f05aa32cab7ad5992cfa051cb79c1451bdd208e7448f431eaa395c76c8f511dde051c06782cb10455b460a381491bb15a2e0398045018942ce8598250acfb3a1c721814b1bb55226852830aa44b45ec4b4423389a61e5c3a582330ed9360673f8d811e01473e08794d524e63ecc92e919121fe2caa19dc6c3067609427d9c10f29aa393492e8f012cfa3bf27d3c0f101da30127c9c7c112b53e3602290d49eff0f9ca444f7d87764882761c20f02f9102e064848b1eea5bc47a88f431d863bbc6f88f170b0e102c0fb8bda9c4b473c26983ae9c1f327458f8c0101de5a2a703c21f07da0892701c269077611cc3bf8439051a48926ffd6d116650b4e1698e071c060b2c16b8dfe9c0f0b4c16c82cf1bfd380e70182d11ef50b4e7038e0f058e0b4c6ff4e0f9f4e0b247124e079f1a3dfc1668e06966b17c42f58b349c0b3e4c70282cb05ae383a702ce0505a23df27c9cf931c7e0b247d956f18cf619dc5d550e18462134c83d833d05124382b70ced91cae3ca47a896e11e855bbe32d907e80a3134c026805129695bb611884fb20f60eeca3e87df12260ff2b75ce571ea23d0c7aa8eef1ea637c4388805d25095ba613482e124660afa5a9cb7116a65b9e26f958eadcb3d447948e57245e3d0ab71cf451e2a1fcc7a556e19eaa297c77756df80f220243a796d30fb2157ab6ed17b09ea157c3ef8812adb712bc2528402a99305040078f9d85265b6270fcf012992379a705ce1f1f2a3e7416c8e0a9c3f5b6c70f82cf1c295b6e16882cd1f795b667738f011dfa43fc7268f050e7e48bab6bc4d310121f743ec907b263e5b4cb66828b1ef20d6a3f2cf0d0fca3c2ab6acee71e023c2477f92871e095b4e38695a32c3d08ce393912506b60d640248232ad9f0ef4b6756d1ad163342b67c19102f952c60e886870cc1337e61594b119bd5b3618e94092b46420ab65c55f229d5b2603a8077057d5b1e7858efb0fe63c12a9fc4f52b46204c9fb87af2ab654fab62cb510bd62d4ab61c7af0b6a1cbc3c456c1858e3b4ab5fc11914e55af6ac78a20ad7725f42f78a2eacf35974b29967912b55ae631a863724ea1ccc9c756b78d6224fab5ac67716a15ace33b8b42ad6312a4a7856af8c1e432c2eb8660ad1b5a343589690ad5b43241f78638ad571a94aff8634a9e3204c93d94f092b7256c28356a989aa08bcb53d07b2a13542425a567398da59cc63d56a5a4ba3c1465c875d1a3d5a868d283832d4249747838cdd0f023482b38c50721d65a7cb3856a38d8622d2b33d6912ccd5a8628396792d3f12fc8af569d9cfe3c2492e8ee71df61bb4031874312a2226c152844f05515a6e03a806d04455a663e0958f897e563c49f56978eba1ffab4ac27f2ad641a43cb84ab125a0c2ab49c6d5123e249442988d92d225a4cb4a5691ad224f5ab4acb1f18be326c0488150ad27594c28390eb2ce14fb613f93ecad23594cb47c4e709ca3452b46d6892d162c6458e8e9916295a2e2f7939cad1331fc64a8e9918c55a1eaf7874f00f243cc3dc927b263d5a163c0928aad072c5c2f78c70ad0340dc9995667ac7a599c63d567f8d861384a08567d8b962d4ab3cc4692cf159ee33b8c9aacf3318c58a946d18ad5976b3c93d709ca2d94677965d1aa559e66368b1f2cba3272b3bcc630bde2c52b3ad65f0bba16eab39cb1f26d6327234dc4df09760c54a5c869b21a159c662c844f18f159be270966da7fe094ab35c4e727ad59a662f84571921) (ReplayFast.packedGroup 6 0x43cacc97211652596ca7595110b9a3bcc7ae82cb1db954463368b7c96532ca4a75814b2b3553066688dff027a381c09b808909f24fdc3d795a31b4653041be8751217e53d41dd95110bbe404435286a127821dfaa88d3f70bba48942de85410c3e53269298028a98337fc09e8e070f5e13e484583810eea5304a63c5df0d4a1a849e08788a983205c6688dff027a381c3d784f921160e043ba94a501124fdc86e96dd12c6102e20581a52ded52962de947d8a7e1e2286ec73128aa5b7a703c08909f24fdc40b87a50f2e21b4ad1955b1c0e464c8bd877f2a7e43e44b085de9c0f556c27c95a310da4fdc8458381095e129470390dd0bbe43e43b6870d1f02502e3e494c0a1f31a8435287cb0e5218ca86ed3f709f221b4ad1955b2116381c1c084a5095e022487c81a52092087c86e8402a1f313e41c0886d1f025b743b6848b0f96545a7c0c4f907021294257908b2ab6568c43693f70eca54fc386848b0f925442703c72b24b2492438681ad0f9218e26ffcdff19a23f44af793f7102e51847bc8e0700da4354060914f02825c9c2aa81a50b2e036431c87cb0f92420c1d794c89c0f3344a308f791bfe57bc40b8f81102612a425084ab095a13d485b940b0f3e0ebcb9095632abe381c08a848b14d243e4b78540b9f02204c27a90b7095a12ac25084a919a251847bc8dff102e45fc3d78fd12bde1cc4149940b1c0f06948248e072a465ab4a639238a81704542458a69273a43e62dd85dd21f14e76b788f02a1f34fdc2de85550c3e420c3e483fe9f033344a308f791bfe006440b88092b0243e43cf83af1b6a5c847c08e2500ea01e42dd92e107720694a914f8189a6560408a949b067a41247c0927b14d259d4b7850f99bfe202466894611ef243e48bfcf011da63c147738f091c9a55cc6f350f98f5e368c7e893f7022a1cc41a982932e322abcb43834514d241242dd943d2de25b926ffccd11bfe3f4403690d50b46453a6ffccd128c23de43cb87a51fa237fc40984a1095613d41ae90b724b238127e8c00f001a05026ffc7970f4a3344a3088172b021d247bc8e050e561db46ff8e07034a412403a842f2e7e453a6ffc7491ef23814395876d0ac257bc6ff96690f733de408a854700f25d0c26987b89f0345ecb6481e5057d37fe6ff848a9c0b0d6c7808ed31dce3c1c7268de70b9a502a6ffd3f70e560fb41f7877f0c7246448084cd189f640f4a438e050f5252943d1879d0bf617a427d82310bb617647c0861b181604ec91581150d8e41fc32d868f042610048648efd21523c142b396689817188487c4b29965203bc0788c0a981f37fc6078cd101de2cca7c0d4871c0a1ea4a52813b0f461e742fd84fb102e3e0486a924b019206b48bf4f81a90e529409d922b0bf613ec1e48f8121924d2c9d49047297e46847e885f3126d4d2e78190ff2de13e06a4394a5027648ac27d8f81034a45fe9d490470c721f04ba88f029f03521c27d8f032de2382ca3e848a9c0b13ec81e93f709f63e0470290d50192011c8bf85df2bea58b28bfcf8121c12d4e2f585f116a53816363881728c23e04a96813b027e5c9c08a94870f9e13ec87085df20221a94350907f273a4324ba384d32dda381431386250cb61004a9e868e9c0b45fc9d481a5044e18dc22287c11c0a4d2c59a8f351e8a15c47a1517f891629a4b788f511be23d0c7aa8f371db2017c38b917ea73b41fc2ef86a10d4a404409f811527ee1b1cb1686690cb61a3c0d29047042618eca5f87c10f92565c3f187012ac20a24169971101be4e72b16c6a10d4a08c431a8633035a06641fb962ca6975d3c9a58c0e9c0b3814ba8c6772e9f1ac4ba4866d1acd5d26828958eae8f0ebcacb872f0f5d4e763588dff166a1b549ce891b2e2e2cc2acbc3af271d4386a4384fb21c155ce02e93fcaa5b4fdca4384fb10da1db437c87cb0e5243842ef86a50d4218ec0d69596a1c3258c83f4f81827604fcb9393f7290e13ec40b90e12e8e55cc895952d20be4ea482380b51f025b6638487010fc554b606081ad0a824ecca965573827604fc9fb85dd0aa6165ca96905f208e02d47c087092cbd54b683f9623018254b4ab981ad077651f41fd84d3075e5b62ba3d0e1027604fcb9385a32e8d5d160d28634a1c313ec83f813b026a521c40b974521c216e42dd86250a7e150434686810c4e5d3424581e908020ef4ba4574da8fa07648668400a1c35d149fb948709f61774870868d208e16f4b2f85410e125582870c5530bba5d1427d946120fe04eca43881721c2597ca5f848b03d20efc3e4801103321004ba4c3ff09a60a4a870d4870e9e151c09d813f2e4e4fdc27d8231102e0eeca3e87db2e921e7c1d790e1297a52aaba4c11527ee1ebcba4974b89a65c62ba4c10f2152382c6f38f051dce3c247268b2900ba4ff42e58ed324923bf2ba2c13b027e5c9c3d287972e8a5d1e2b087a50f2e59a2ba2c4fb20fe158409d8115290e151c2ee85532322167cba2965f0f9218e40d2819903d15d1627d947d1e0e42a46f38f031dce3bf477d871b0066172429a9115a22a080aa55c4d329555d0e78390a91bce39347738efb0b9a0b3459457418f9218dab9fc5532322431c31c4b898cf62e22b72cf512dca1cec7aa5717a06e24fa7e6c7d90cc53876b488fcd1f363f1c70e85872e2d5cf62508812ae7712fcb9c850722be)) (q (ReplayFast.packedGroup 6 0x69410f86370c6a1f2c3e485450022004c96e81ec86ef17948d585bd0aa6155c29f8541021659f41bb921b1d123d547a18df11cae3d44b90805927fa493c76c4377834a412410f863708e607b43e480250e190d4e2f185c10d521a8435285e527a21ebc9e0878929765d2c939835306ee122c979939c86ef134c0d2821f0c6a258c9fd943c86a717943d785c3235616f42a985570a82042ca6a835324363c0a1a9c6a10d4a069410f863703da1f24012931e868b178c35086a50bca1e943cb874b232243e431a86330eda06b41fc83f70aae449470391ce827b205c6688115081619a41a2879f0f4a1ea49fb835309f2022409e955b07220dec3e783772b02474c2ef86a50d421ac439491d71f1a032420082110f820afcb3c4729ab021f3c334868d0b52588c060863b297a004c3e0877f2cf10dde1a2835306f60ddc1c8879f2ab604dc09e808909f20d8c3d493f70f4a102c3348115102e5184668872927d21ac47028b2925e6303c59a8f351e8a15d46f74b29821e1ac433486c7079237fc7bf965d2b32594c5948b1516465bfc5904e05821e19a41e485610b721a3431292490c4e14fc2a0959920ea1004b538b2923da1dfcb5d965313251ca608a85dd0e9e195c2af868d0cae151c3e793f70cd21ac40878db518165bec70292f32dc659dc39496530bde332a702c10f07920f9c8f69599297a2ca4712872912f90d4e1a287a90f4a1e7c2058669022a205ca308cd12bde2eb41a98e05229e1ac47bc90a919664374b49969114d259da86ec4f52d9132ce35886690d8e11146ff96932d22122c70786831966414426f85eb18fd42a680893f70cd216e4346853f1c4a5a442458c5d14d23c547898de91e3a44447274e2589ea57a2702c3af09a60d4c5d68669022a177403c94071c4a43cc6da828b2a165bec30d8c0b1efa204c25484db0c220ffcb0f84450aaa156c659c6b12d265a44b948e0f097a141c86888d10d8221c4592837319510d16205866919a2518440b83450bd217ec3ce87a30bb61764659813d1c0a56047c680c91b46086c7c0cc0b080138163348cb3027a022408a86c707c653743a890bf232645ec993868e9bff45ec239868e99671b5449288d9123621c448c9031022a3f4486a8aaf1c1e3c146f390a90a0e15d416c8c0e955f1b0c129848f09c2139c6908c27281e2d3a1f1cf051bce42a42ba9668868b102c668881727ee0d14036958106a613e404481372b46502c8e990111b464fe41f194dd0ea2464caa1840087c7422c1c08789095e1294a60435380da3f448a785a121a90d169fb840b28c21b1c1a284f9011204f409b95a306a61ebc6d183e329ba1d448c9917b155e40443bf93f90f961cbc20085b9034a1a3a557cda30bba1ee660596c68e531b0cb2986d115ea2dcc48c81b7120e194a1f1cda3026e04f49fb908b07021dd49fc810f22fd0d4e27c95a3027a02249fb88170f2e21b4871955b0bbe1a94350835329ba464c8bd953f0efe1a3c0d295b086a713e443695a327ee0e041a9876d22f21ca4395863b2a2e06940d681992a92122a1a9c68d1f010d169fb840b022a205ca308cd10d8e3f445d687b90f5e32cc808914f1ef237fc8bf80750e620d4c149834510261d5425490890f9218421a2c3451b462024b6b8aaf096a1a3c1f1821c9bff40443d78da327ee19a42dc868d2e8e5d2c2458a692d1a3c047848de722223bfa659c7b91b462eb46688fd10816177403c8c0b280e050406c917f0f5e368c1a996fb0fc91ee65d6840b19a2518440b87970f712eb603b97268f733f443dc8f791c0a1cac92c84d306ba12ac409920d0ac259a23dcc0790e96167cb6596dd0d06122c3dc440b99a2102c2fd87a90f3a1e8c2ed8cb309f2022409e95a32ab62eb4925958121aa3e3431c80151e061f2c3e4870d0fba1d4487f9646975b32cc0448bad29ba42fc82492e107723c0a659cfd121aa2eb403b972526b92eb67818f051bce1624b34440b822a205ca308cd127ee37fc1b184f9011204f409b840b2b022eb43cf87a507220ddc1bd955b21ba177c9f486a50d425aacab086350c6e011c3e087cb21aa0304b538561096e0fac1108cb3036241d436486cb298e1dfc48987dd2292596cb3b85ef2df2332a8a4cf8b28aa31727c5cf8b1da941d679a8eed29d641d286ed58127ee1d3c86e914921aa110400980470fb254bc31c51498e9e1774ac093f7022a15842cb94bd0c721f043e4965f0e1a0eec009914901825b8423983fb044212dc0d894c729d63a9476b8f2724ae3c52a63c6b10d925aeca2ac24f25de21f286ed68b28aa1bd4a9e4bad9bfe04f420595810112205c668940b0f2e4374a6e8751217e464c1108e9d22f6588c7818efb175a3c1416a8ed2a1bb13e4044908b070212bc2528775298e4fdc86e94c10f1156060d281ad0181502e27c95a3026e04f404493f70f5e556c436940b29ba464ca9f877f2a2656c2a05c4f90f5e21b4aad95a3026e04f49fb908b07024a8425784a52b021d947c0940b2da556063b6951329831f2c201440b9bfe04dc09e8089102e51841e48e0729821e7c1c8837b2ab6102c2ef85bb0d4a1a8408797212ac2566459495738cee2c32ab0d2492a2318d41fc863288174fdc1e4874f2a225b744b1855f0fb2102ca9ec26924921c343e5828d2a5b18e4a91c199005154462de85532492) (q (ReplayFast.packedGroup 6 0x17ac55d42198d625c8410c85548be70cf409e812b2dba0ddc3018131175a04bc08a88170f5e1d840aa8d8d0f5e1de43588937209211143588e1d21fe17cc25f8cc88ec304f430183770f5e0cf409596dd02622eb4092812f022a4fdc40b86b10ec2134c49d8953126e558c0d280ad095e09b401483fb0c263b0a4a9c13d102e180c19e837702565b743d793f7024a1d840988bad069e17d42ad8f032c8e3c1477382cf1df524ee96f813c8ec304c45d68125025604bc08a93f70d6218ac2af860f02de1d844898937015a00a4a898728926f43fcb8f49138df21c143c447618e6248222f9c5f319924c0c2834729877a497a315c6f127c50dde19e813d0c06049409593f728c21e943cb83770bbe1a9435090f907e61db4380886d094212ac1ac862b02de104608881ad082118ae90395130c691556ac78ccc86ef1d2c8c8876d0df21f2c31c81ad2a450cf609e860302622eb4092812b025e4fdc19e85df20221a9435483770b76056405d815501621ebcb61974b0c221c043aa80290fba0ef40cc81e702f90dde09e86030ac204c45d681430f4a1e5c2aa920706ed15563b0813d0c060cf42ef90f90f2e1e9435086a52022049409593f728c216dc2a0816f0222134c2aa8359095609b489088130332168e48986368aab1a843528269219a0d0c84181992e810cf609e860302622eb4092812b27ee155419e8159017605540588d850b46165c3d786111f3a1be43e5952c8c23205c269974b091617d4ab184af224206641fd45f584d218443e4931e867b15542a985dd027a0494095860327ee518440b85f50b7a14fc2a0833d0f3e368c30f861d02de363408884d30c470d1c20184a92d4d18463cf8da304d2542498f84a91012184219ec60302620494095812f0f5e0e9c0ab82930bba2eb408a93f7079236d4b9095990c3e187420084450c4611cc10f81ed067a06c41de86110432100c3e78ccd2cb212dc28388cf11a240dc3158c6301ea2fda315d4eb202654a2311c48b077613d431188128c3b18ac30e87928c47111421794c90c4610c4323c67b137d188eb2c8a2f01ea27522fac13d0286180c0988bad0ac21e943cb919106ed10c6361840b897e59ba1bbcf011e123c1c7738efd0ee21d0c2e4878b290617d219ec7e303da204c01284ab1bc10866519887d206240dc46782190cda591210cc4bf2b7504f640b8cd1027a1ac410c85e90bf61ea43ce87a3067a03241bb866904221b5448c840b0bce16fc323440b8192086c0d285d72d16368c7c043778bf603240d283770bce1a9435086370c6a1f2c90743778bf64894b458376867b17ec2f486b1067a19a42058623034a1ca410e89370862022485f838288631b5449288d92c2a10c249bc4f5102642fc1c1969d2d491ca631185e70b7e19a436a89190d62084c323465587de18ea323d70b1b423aec77f86c10c8e22d2311c6c70c431a3c31f970a881717a433486d5124a23642fd922508165cd4218c3832ce25a92205c5e90cd21b5449288d90bf61b1c347917b0caa195c24596a10c42188c40984d325a50cf619e97091e050fe63ee808887e74324a88433d8bf6489419e9049069e0dde87f8353926e3c0a1a7c3ed2d590cf67818f051bce3b9c16896f0843304f42f185e50d4a1a8410c80732b0208cc8e985a110260324b4582a38952128410d83fa8467254c31b4219827a179440b946119a21b1c1518233067a48941a9834f09f202241c883890e9e195c25784a50abe1a3c00681a52e6a4544a5f829304310d3e40b946119a204f41518233067a0d4c2f292250cd2178c2e186b1075e134c1bb81a50d065cd41a7821d25e601f40f6840b0022042cb3e434fa8c2205c668813d0d6217942f186a50d42170c1518233067a48941a9879f075e134c1bb83f32e6a1aa41a78cb287e7069431d90c92dea0144085434f8426205c1d7879f0f820fbc1f096f5069e20241f98f491e8e3bb47a694eb1d82104c3ca43f396a65d2437343778bca489433485e30b861b1c347917b0cae122c40992f30952102cb3e8fc102150d4e2f292250bc61a8435287af07061de41bb81a52e6a36041a990ff219218ec1f792f286ef1ebc2f286c70d1e45ec2ae855b09160ddc8648625255a100219ed461102e334409e82a3046619a42f185c10d521a8435285e50d624f448d5868d0b26155c1bb879f067a09ac9399193011210c43bf87cb297a0fcc31d433d8bca155c2a985e30b86170435486a10d4a4f4419e83af021e13e404483892cfa12bc252840b25e6122ca7787cb27de52f219ec4d307f24bcc19e840b2cfa042c19f96b11f81102e58a8b31160212f48af433d89a60eec27a8f7d057e0d3c19e913b2ad90fe6269848b09ea204c83d949b297a1dfa1bbc5e30b86170435485e527a21ebc1bb826b24e6464c27c8089070a0eec3bf93f9127612943e583fc86ef1ebc3bc85e30b861aa49e883831f66134cba5848b25e60d4ca6a905302164c7c1df8fc086a72cac5978b151662139c1a2c453277d08ce2f287a50e96167c3b692250e560e0c11991ce854704f42f185c30b821aa435086a50bca4f4440b946119a20d141a9879f06ee489420596dd07f2412497996f12e421ca4087833f09f20a8a394c3af069632ea205c5e5001a01f42ae810b2cfa5c8490d81a5043d0fe62f186a10d4a17949e896dd0916) (ReplayFast.packedGroup 6 0x183ca59866325c2202403c814101b21b5cb87834f869e0c3a36bc7970ece542cb6f4647a7ee13eca438135027641fc4b185df20223c0cb16859b8772076c3ec87dd04321be42a1802884331514009870c83db02c40f6847f034a1b5a0f6d46101621dac3d7821903da191c05b91170b35191e13f85bd061615041be859b8b3641a20f6d46101621dac3d7821927ee0b1408789130c5607b403680b70c8e3eac1de8613033205f43a590112d851d2e27c85530b2e48c40f38639070211c4af287cb2a31191e8a78597054517d633d963e85473c147268f011e1253fc77e41ed81621dac3d78da3294a16f42dd87030b821dd430e81ed09f202241c082ab2cbd07b62dd807903da4294238892283db07b440487e48433368c9fb82c509f6521c09f8135027641fc896821909a609fc83d830b061202dc495874f1e0a3b4c38b96d4843344b427d891303da02dc9da92332b5652fc3c441ed9b465294b87830f027b1dd47bf40b1a8c2205c363813d0c064fdc05885e30bca1a9435085c304321e7c3d2839b074e49cc15186690bea4ce432381a50d065cd40f6807323a6084405689370abd07b6939816701be0444008800d009a012c0f6863b043a1f0422286b12e76254c36186d11236247481b88332e6e1ffc3ae8ccb266a32c2323c6030bc6170c2f2868f22f64e4432b848b102612a4250864702ce46d406846479f8204422fac6030bc6170c2e086a10d4a17949fb91ab0b42164c0b38111002606b4025863b297a10463e4870c85470e9c1cd86030bc6170c35086a50bca0a8c208816700e608cc0d281ad018d124e33b8d668547178c35086a52ac217042e183270bca49cc35486b12356155c2a994bd2c6a0a8c2cb82330c661f043e483f107ee45dc05d91e3104644ec39394f109b6563c32342a38b7a059c2a08110843304f430180b10bc6170c35086a50bca4fdc3638219092617d43d7816d02d601cc8e98d8d2e6246d415188128beb1d2c8c8876d22f21be431d81a5035a066434793910051124e2d0816c843304f430180b10bc61a8435285e5043248941f984930f5e17d40d2934a8beb08cc31a91d102d1124e3a590f90ed9086609e80b10c06178c2e185c10d521a8435285e527ee46ac2ab855304321ebc9e08789252a17d40b680bb0b2e08cc31990ff0f9245dc7818a470cea26ba10cd1bf02d902c609e860328c2205c08a812f026204ac0928bad043202c43d283a702ae056458a8a690d0606943588669165208749798b2b166a5ce42494b35834a4fdc1dd84f52dba10ec0e490110052380caf4854300a92cae505965314852ca635886690d8e11146ff969112a529a635886690d8e1a3c8bd848b2d2229a4b9c8c5e962b19a434686810d622c044a994e5171e11ac62f4b018d864f5cb2984e70da2348c5e1900b1231254e358893b0da21b046408c9f068e137c9df493b9236249443888d90a0e1d5664e837798da5114600434798e61e0465440b1827a180c1bb87af1b4602c410c866902622eb4092812b025e04549fb88170d8e1ac44a9893b034a1a0c1a38155015a086c8ed875516010d1e10c8817022a04f409781310cd20ddc35886c70c0604ac0928bad01621ebc6d1895312761a0c0b786030f5e36346d190ff068d2c06315855f0bbe404435286a10f1228ce3e5863a92a74fdc8bd83bb09ea5d2c6ff96dd08761a3c48985df20221dfc3e592c48eab134c3b087552692558a3aac2692a1217d440487548ec317742af8c0b0e9e53e41ff47278776184627a843886ef02c410c8669027a180c0988bad024a04ac097811527ee518440b86c70f2e1ac43b08377240e46d430880ad04221a0c10d89610e4e177c906876d0d4a24de40987012e651d86334860302622eb4092812b025e04549fb86c70d6205bc1bb8761020624ec34189610bbe1a943508937034a134c109865506b212bc0be91208cab432432a493b891624deb488c5d1df51d86358866902220134308868312c25c52308c48b2d225a221bbc60327ee0eec27a8dff08761c9c90640b1843204f4092812b025e180c9fb868d0d020ddc0aa80b11b0a16a42d085b30bbe40443d786a50d420f84ba5861103ce1a6e38085f3805215561de921487c3244c3c480290f96066431d4377827a04bc40b82190d0219a43018131175a0494095811502de0ddc3d78d8d1b4643fc35883478ef2037c30193f707c2134cba58103068e5a4424996a718ba136c9df43e187c2125c2aa96530b3f139c65c455598ae317c34d8c5887c34f5c62b8c5f271231621bbc13d0432180c2b08131175a1e5c2cf9668867b0eec27a88130fb61dfca559722843304f43018131175a04ac0978115102e0cf41bb82190bbe1a9435086a90d6215543cf83a702ae05642f99285034a087c82486350c6e1f2c1f583e10a8a383400888091b8d17ce8bd85f307725c822f9c4732091155609e86030432177c358833d0d4a1a841f986a920220ddc0988bad025e04549fb88170f5e4f043c4974b0aaa24dc0d280ad23b618d22aac7af0d620fcc08a881702de24dc8e8974484330ddc19e813d0c0604c45d6812b025e045440b96dd0be61e7c1d3815702b24fdc3589285034a087c82481b112c611141a788130952128425584db0806542c3e087cb0f9208642ad870d2d7a1b0c1299031119e246428386d31566)))) (q (q (ReplayFast.packedGroup 6 0x1348b9863b0cce1f2c3e490aa895b183c2ee86590cae155440984a9094212b430d8c0b080609a449443e38c064fdc092812b026202f43b587af02de368c1f185b9126e1894313854109a609fc31147618952100a1f1cda30bba302c10c8111067b09fc151d74b291108661428405061611c485241ed827a180c9fb8125025604c405882c528c207b410c80b902aa02bc15184d304fe55acab1879723b612ac13696e510265c741dc42a3a8c204f409780b1026204ac0928219017202bc0aa81ed0c064fdc0a182a30bbe404435286a1067a1ebc8ed83e0867b177c35086a505e6481cb898635077206648bd81e325c10a8ea30813d016204c40958125043202bc0aa81ed0c060b1419e87af23b60a8a19ec13d026204ac40b9461016204bc09281ed2dba045410c80b9015e361435886030f2e0bf4182920712c2183c3b086630aaa2024b2a907b07c612dc0bf8f01144e1b0cb48833d047621bc818825309c2139455043e3824a1554b2a81550c063a741f18f271caa3d1c2e789c88ec3258cb9e890487c7155474e9655138617ac4e44219a8c202c40f6860327ee08641f1816f02061d842ef86a50d421ee43d7834f23b609ac31a8199261d1ee613f84d30f2e1d9c1ac85452242066431a476184fe134c30193f72e5e0d3c3cb896106b250943079121102619742aa4219a7ee11fc0d287610bbe404435286a107e618dc31a83110f961f243b182188ec311fc53481a52e5e58741a7802912c21d46309872887c7518405881ed0c0605bc06f8111035a0a1402686390f821f2c3e483e30f2e1e241a7972f20210f8e00993f70f5e1d5c3b1870d0b8240443bb972f09563c0c1838813088a1f3c19e92b926c221ca19ec677171107b630193f7017a1dac2de85bb0f5e1504b958da304fe5d2c85293cc827b07b40589461102e04f419e85e90f3a1e8c2ed85d907c611fc6d187b88c8f191c58b43e38cd21d4436a891b206e557435881150d8e1a3c8bd860f0ec228ccabe83e29467183c27c80892b46556c32d87d90fba368c2aa870d18163eac508c2870a861ce23b0ca11154a4f5a1f1c1152966199ca0a83e28ea31b1c27d9487027e04ec3f287ff08fe0c3c161c751225a0b0a19ec13d03da02c436393f7067a01b48d387e5146611fc34182110166368c3b085df229e1a9427c95a30aaa3eaa3b0c06d08825cf43b04a3380da469c9fb868f018655f4307804709f202248e987d90fba177c80896d30d4228ca3f2c4fb290e57d43ff433d827a07b405894610d8e0cf4594868f08fe069410e87e501aa042c7bc93ed0fa2437c04447e583da1b1c09e8b290d1e5184058833d034a11fc10e80750fca134c13f94d7063a558a3f2c0b103da1b1c09e8b290d1e21b440b9461067a069423f821d00ea29a49fb8669022a1f9427c80891f56258c30995bd0bbe4044a5f86a10f12151431d87af0f922c523f2c7e52dba453a594c6c728c202c40f6813d067a4fdc594810f20a63de4aae8787063a510c04487d921052ca68bd86c7102e518405881ed027a0cf4334811516521f9413f956b29ae1e5ca6c4b298c1e4fdc27c80892b46195c32d87d9162a1f7480885550f5e5b4c7d5872f12552c563cb87630ece556cb6947e58d621f94b33433da7ee08c427d9487027e04d43ff847f0d06417c53483672c3a1f44436950112d21d443e59011067929a6134972c90db11fc49586250fa11ffeb77868e827b07b40589461102e17ec3b593f70f5e04f43ff806d016e16a42d085df2022453c35286a10b8613e4ad18fab1f520f823ffc5fb0ed61ebc6d193f70ffe09fc3c28787061601dca6b84f9272e53ea3ffcda327ee1a043468669022a043c48987ff011224dc436919f24620c3a49bd01128fa16e2436c5dd0b26186c49596511f551ffe08786b1160259cc3f2c4bf1c9a3c046f3814b2e0104f62fd80b10ed61ebca3081ed27ee0b1427d9487027e04d409d907f225a04f42d495d1054504f66d1970f061e04f49fc4775a1921002323caff288a2c8a2fac0ef17f10ef697083b883db02c40f6879d0f460b141a9437d902e17d21a7c34f061507b60f693f7016251841be84d304fe1dd4ab5956322321e5cba584ab063a0ef4409847f29b50ef6058837d04fe134ca3081ed0eea558c323911707791dd69fb80d5021606b402686390f921b5c7bc84f9272e5b3236bd3f709f6521c83f962d2b150ef6058837d04fe134cab1831d0dad0df6a3080b103da043c1be847f034a4124b4d822101661d2c1de82e505e610043d787cb0f124044b97896301110ef69fb877509f20224ad18fab0702258c1de8613094a177c1fd86a107e51dd6162914f12c6204c25484a107f60bf486482a28e9713eca4393a9208e5b64b20437da8c2043c05881ed27ee0b14323837d00da030cabe81ad008e13e431c87cb0f921d2c1c082ef05e60aac3d796e522e61de474e87750cee2bda3bac677171254145dc474b89f20c94a8c878910da1eba1bec1ed28c202c4087864727ee0b1436b84f901121d2c1be82af0eea1f643f287fe925706b414280548fff043c7828e4d1e02379c2c3814b16191f963cb87672a165b4a3bac96907723cdc6f88f431eaa444472b474b89f20e0478183b90fb21f74a8c8767050e0c2a36bc1ed0c8e1b5c03b972f229d1b5e0f680b10c8e4fdc78183b922f6) (q (ReplayFast.packedGroup 6 0x4f4409e84d3297609fc0f691250f2e0a8a0f6c27f001a004c0d696dd2e5e5a54185804d0ec61d9c208863a827b205ca3080b1003203642f185c30d4a17949e8810f027a13e404483832b46258c03f89690aaa00a43ec892b0a864b7209ec0190bc6170c2e086a10d4a17949e880b1027a1ebc3c487cb050e1cbc10c830b00fe0f8209ec6c7102e518400c85e50bc61a94810810f29aa02c406c85c30d624f4409e866922ea1a3c2aa917b0cae157440984a90942136c0bd802912fa26444bb81b5067505ee0d6828527ba24aa09ec0b10ece1d8c3cb9461003217942f186a50d42408408794d50b824f441f9813d2d7249d4781863307720df4b5983f122f62bcc733413d801a004cb6e89610e1a45cc7e640d98bca4084358855301b20e841ca810f2cfa486cb81963f2ce62d3c5b981b709ce0cea06cc5e50aae1dac2f185c30b821aa435086a527a21ebc06c94bb0679036608794a503da164c1f04019816204f41ca83ab0f521e7c363801902f601b48ec82f705fe0ef40d280b308021f2c3e484310282453c06c80db2dba542c605961f0442156c91c443189f60f8e3a5907e877b01b4061957d008e1f9436b417b803202c409e83ab28c20e8408787a9072a1e943cf881702f60ef423f81a5043a412403a886d0e96453a1dec6c7021e177c2e186a520221ac408a82c507920f8c0a0807500ee0ef4334868f22f6199cb4896670fba1f64b818af3211224ec3e582870daa56340a5861c877b0ef4b7543e3a7ee1b1c27d9487027641fc3ff912d2dd6166c36b427784d209ac186417b803204f40588395075601e4b6e90e102f611fc0d2821d20921a0c91c417b8d8e5184058813d07561ea400c839500f25cbc2ee83a1021e1e943cf8db502f61a3c30d8c0b0cae204c25484a1159905ee03c80192dba02c409e83ab072a205ca3087a921c252cc3cf814101b2542cb9783a1021e1e9408a82c507925bac1dc837d0c1e156c3318af30fb2141cb0f88cf11a21f2c143903110e25634557864704ee3e9c6f78c6f011e2e4200cc0b1027a0eaca3083a10f524fdc1ca87a50f3e0b1440b856107c605ec041806d016e49048ec82f705fe00642ef9011229e170ca4884fb20fe5a9c25b87d10fce12b42d4843115e658fc22c963c8863045491984310c52222c4a98f4b0fe63d12445c88b1325254e2f78953203a27da4a9c5ef126f2974482c0ed13ed10c64828431132624be2f78aba886310c4445c46b12ed1f9e1be8af324661fd431147d19e323c6c78e8ee91e2a24bc78946238d6224fcac7896f09be21dc4ef8a7b278a2932256cf431eaa3bbc7a98f51125e3cda00cc13d016205ec17f82f7075651841d0810f072a476405b83e3248201b42b087a90f4a0b142d085530b2e5b941be84ad003207943938af31e323c747278f1529fe3c42256c10f2dca486c04184fb026a10c40cc965520f60fdc49144318d62045420089050f8217bcb738cde82f7205ca3080b1027a0eac1f185610742043c35887a927ee0e543d2879f022a0b140f6817b202216e42dd94910c4a189c29f86690d022c0421895ef1c1e254c7128af28863177c2e186a927ee13eca43813b20fe5a9c896974d096e10c46f78f451dda3d1c79a921712664f22218c61d0862397472c8e4b1ca612b472f461d9bee37946f98ded1bf212b638992868863052c31185cd1ece444479d43e388fe0694afb417b8aa617742b080b1027a0eaca3083a1021e1ac41ca87a90f4a0454162881702f654ec1f186690b26186c580888b120a383cb418fa72e050f8e09e879f01620e541d5807902f6050406c950b0f5254ecaf794610aa60e8408793f70f4a045416283c90b7a14fc30e8e25214a5bac1be921b15e6248c21882f52cb23e9cac6417b902e5184058813d0756154c03c85dd0742043c0f685610d621ea49fb83950f4a1e7c162823109f6521c83f912d07c619a42c9861b181612b444589050fce0c34238817b0fa11f9e09a826905ea5ba43f387d18fa212dc56649059e923d1479393f51d49222e72e8e591c8a4fd472847d18296188c2e685cb1e59188e5be8b6916e21b0426e90d0895b37dc6f28ddf1be637ac3a191f887c702c409e83950756518427d907f290e44b411885530bba15841d0810f0f521e943cf82c5079216f4b75861d0c3e486c49182f52b1a09dc6f78ea51dae07fc6c18f4684ef052cacf8df283db1504495413d827a180c9fb8125025604c408a80b128c2205c36386b103da19a41f1827701720554057868f22f6183c25696910bbe40442df86a10c461ebc8ed83e109a609fcab184ab1209188ea30812f016202e405781550c064fdc09287970ec61d9c903956b0c4618ec0cc9655141a28bc51389d501ea3952311c7c10f921c345068a2f144e275407a938c84ef5184058813d03da0f8c30193f7024a04ac098862308fe1a0c53489370bbe404435287d1005215540b7811109a609da3e8c47f14d20a143e883110f961f244454937ae5e258418746238d8e205ca3080b1027a07b41f186690d62180c9fb8125025604c40978143022a1a3c8bd816f2d22037c25685df20221a84311811109a609fc49487790f2e0c2cb87826b09524c3c0cc84030f8224dc6f78f451e6a2fb476b4937a26e5ca2494c27f09a6183c1ac9425120b4484409865b0aa9188e3078013035a) (ReplayFast.packedGroup 6 0x44ca6f0c52d221900b6016814b013114e62e785389bbf160494442e580e2011417280c49b8f134412047838ee20cbc3c14db58e7e47326c6d59b05ae0b447684d8589c212e41d984ff082a233a085c0b90215337e27086c321b1334622993f0999318e4970863d80de010c31e4cbb9976332471c4ccd9c260b341638e0899933fbc2bf9004997732ec72085691ff532ee2b285731c6132e65208a43088e28fa659ced51dd20b246f44cb1aaa2406262cc4a10946258c4b48438989b1aec3194c2989a2091a607c6a50d4218ca5f6d3d30f212e3e33d86d4971306d4272833a96a71aec33f903a966b134c13f94b49533134c2578a9896571ae4366909720952ca68de918b04a12c5694d918b283d2c362fc86e296030eec23992ce95ef440c49f4acd959a140a579c6770da92b36b2788d6955f1d8c3d74aa5897256fa53bc6c10cda1b42519c6bf26f9284627294c4938711e4ade42a182ba0a823b9c1930ee52576358950e92a700ec9a7493b89864eda496c1372b4924ae01d9236925301a48e5489580ea4782445c52312b901f603e935890db17ac36a4775897a1dd2411c3a725bd1ffe1d393308fcf38b42bc8e3e8fcb19ec5c847d18992200a263c4c704790d0e1a191388f934ccc60d47b9a88a33ba3bad1bb04791d460c887508e97385c7cb82cd1f691ca608c966a8daf421c99946a989c2507a34dd2db257212bc817465589c24412311d3331681188608c92fc8c3b42cc36945f38c6e18d43e591a08b471c341909082855b38b41568e3e8b371a9435087750c75164e35286a10c6d155685383ae8a43173c77e44ad8daa10a686785068827173c72a42af84d20aba208c68d0b751016864863887e313547f143e18cee0f821f7c6130aa90f8633d8af68773024c103437d811e081a1a9cde71e0a0b44773434f8b023fc2144c231204903662698289085203641fd42b5897a08f2151c2a31fee15a480142af84da0d62156c5671c690a8e2ba85811fd50a1633b8c4c84bb19dc614423383ae0afa0f6d333162d065670d82cd1f3105ee2f785f10cf62faa09ed03329710146029805081b3134c71040bd898e5102058c4d527160ffc1fe8269032900663639461016200649e880d90c060eac2f185e50d4a1a842e1813d0172028c05e80af2dba05ac088931504fe42940bd87af061247440f6868f0cb21554014925d1e0229ec2f58a7683db4874119417b87561e5c3dc892912c104f6301810b875605b206cc01927a202c436380d902161ea42f185e500e604f40bd80b304b905ee2f280730186004c0d6804703d904f600c810b0f52178c2e086a90d421a94a3080b10742043c2f280d905d60bdc1ca87a50f3e46ac05f94bd0b2e168441182330c660df43e087c922ee12fc311410b81b200649e880b128c2042c09e847f034a02cc053817b0bce179435286a10b861e8cae980290aaa084431a86370f9615120bdc0b101b204f405380b3034a11fca30801902164f44162825d0bc61e743d195d302f60c2444a835323a6302c8a0881284bb069435286a10b8608cc34182110d36157a09ed4610162006406c810b27a21b1c810813d04ba179c2f286a50d421aa42e0879d050a030c03786211e065abc1dc4285802606b402386350c761a3c3e587c922f61c348b987dd0ccd0976058801901b25184085813d0d8e408403996dd018645cc00981ad008a011c0f6879d04ba13e41c28383095e129417783fa84bb0b148528e7f06a63c247838ee71d76474c3ca84131e1907b69e885e30d4a1a84119863b0d1e1f2c3e492dc827b4f443d187630ece0c142f185e50b8201cc061801308221012085c2c50bf61dac05f80b70bc617942e185970b42154c08594d524365b9206cc0190d624f44058881701b217ec3d487a3027a11fc0d28a69061e0c44142828704fe43240bd85e70d4a1a842e085c30c6a18ec33487c10f921c3415782b50566540449684db0546563cb39417b834a4f4403f89692e5e183c39484f9299504f606c87a30f3a1ea42fd801901625184363813d0bce07b40bd84d3297609fc1ac9125062212ac006970c82f702c400c80d90bf61ea43d186c70f3a04f42f381ed04d6170c2e086a90d421a94a3093d1021e0d3c27c808927260e1415782ad095e12940bd80290332155412e85a30c6905ee0d6892b02f6168a1a7c019016203642fd87a90f461b1c3ce813d0bce07b43528621069d0ef625f8dd4869f3c0c1dc92e1067b44b432f42a384d600a4496855509b608660d8833a83db1a84352830f06160fb432a413d8bf64f442eb813d04d601fc4b4972f0ea6183c27c808927620e144b187d90aaa546401487cb142104f6187834f06161a3c134828707de183c32b855b0f7e204c290870c81b3518400c86b10162205c2f185e50b86408406c847f034a087482481b10cb219a4346917512d2258c81c830f0112204c08583a109b659f419d97032ce5036640b9461003217942f186a50d4240842e193d101620b1406c813d0f3e1e941d08395021e59f40f682a3043201fcb9742a38d621b1c334868f2e0619642ae89930be5086608783c907e65bacab9958c83db043cb3e85e30d4a17949e882c507921b1c0068013050a24acb9785432b1a2c3433b88230d1e189432b87bf25b904f640b94610162006406c85e30b821aa435086a50bca))) (q (ReplayFast.packedGroup 6 0x374200ac3d513521c2c2968027002a14bc29580230bce4fdc04f9655189a17a44bd82f31f02274a00ec01d013f180c9fb401d938e14b400e852f0046179c626942b156e2afc04f86af0cd228240a08a2522ca1b0c00c86cd151a2a7e963891a941350ac6268ab7013e19a455f86af138e044c00c8a8d211e593c4b749318d6624c24fac4e7162927760c38204892f117c3e384bf211e4ba44b8849728fd274e0478ded1bd6159c6f949a38f9a1f1c78548e387aa28243ccc22f2acd1c7e82b8dd48e0f04141f846dd899a1b7237fc4fb275115a62b48df28def12fc98446df9fea173c73946dd877611bc1ff46dba1321b52353cdfd05923be22b9d565196515ae17e82948acb4ccc4ee42f387aa27d2151c2310d55027e04f85730ad615941798f8105450bce04f85730ae21594179852b0f463caa2b9c52b0aca14b47924565813e15942be85770a5a3e0479c42f3813e14b42958f410aca3cca156c6bd0dc90a8e296852b05463fb42c18fe8854715c42b58ff2813f0a8c29585730dba027c15683030db5027e2b982a30dbe0c1417983030dba0b147dd8f9b00d61a9c44388912202461404f84071fa63e6c3a3806b0dfe1c1c93487e28d4f14ac2b982a30dbe0c0c7e282fd1f0a1bdc7e783051f760b142b0801d002a444c6eb827906523acc734815f0186067c35346df8dbe3d4237bc6df0f321e7480746df8dba159c2958f288dbb14b479b45738a5a15cc79b46db9f8e158c7e245738ac21bfc37b876d0ae51b6626793168ae714ac7a885671e510ab61568ff10ace401a156c56d0ac63fda151c52b0a5a0ab436c82a30f4632ea151c2a30ae616242bf8fec855b1b6436e87a30db60ab236ec52b0a5a32ea36dc52d0a561b6c2b285711c5d1b6675286d8855b14b429582ac8db738a42be8e368db314b429586d91c5a38d42b18e3a8db314b429586d90ade15ec7f546d98a5a14ac7f885691ff9187636184e50c39191635d93748c0b18148ab43d58a5a14ac36f83d50e3e191488f8dad0ac61b62322c8e30e3e14bc29886dd0c8a1b6c35546458a5a3de47c086448dbb14bc29886dd0d55238e38f852d1e823d4c2b286d91eb51c7e567852d0a563ccc7928dab0ad62a7c79443d58dbe1584296852b1eaa3e0438f8f251e4e3cac2ba85711bd63ca41ea86d5123640dc82588e304361fcc78848e38a56007400a88e301850f5638f852b0a5a3c9436f8f551f023cac2ba8deb1e4e0f544d188e382c63bf21eac71f0a5614b479286df1eaa3e0479585711e5215d46f582370792238c751818707aa274c10d8f1091c7009c00a8217035d0f561e486f70e0e14ac1ea87cd1e5d1c7e36f8f551f02158400e8c0b0ad215942b38f451ea237cc7208f190e3e037c0af92b9234e21c443c8ea9123625c436a904b07aa268a38fc6df1816159c7aa8f810ac23d142b28f510ad237cc7208f191eca009c00e80150046396401c8f351b96469c87d80c31d523b140f781710e3e246c36a8ae48e3f540c471871e9b971b7c7aa8f811816159c2b48df31b963d1238fd03720961c7c29e4f358b9e1e747ae4e41803a005410d80c31b97058c7824c0b8dbe3d547c085610a5a007400a8f351e7216042be8ded1e6e302c789821b0186058c77f4c0b8dbe14b47aa8f811e7215f479b852b1b9614bc605852d1eaa3e047208f389f033e047a78f978f4e3c3a7c0c7a30f4a3c027bcc5770ac63cda7aac6df1eaa3d4c29687a51ef2158c77f4f798a563bf27aac52d0a563d54792856d1e553d562b185791e713d4e296852b1e66158c7a04ea59d4a14b42958f52929716044a54f539ea638a42b58e2a9ea715dc2b28e329d4b15fc7524ec38776134c98846d78dae5112760cad706e5127e1328267093d36be1c892628db31b646d78a9f1e9d3afe1cf827f06b51b7e36f8c4d8a5a14bc2fd85de95af03bc9594acf959e3b0c29586dd1b56418a569c17f23792b3e2958f26953f1b6c83149a3934602a454f4a2b8b9a3cb24e3c5e927ed265e2658871206e404c95c46df989a2b5c76089970dbe17bc56746df989a2b5c36f86b90a5a3afc36a86d30d861b045158ad325c2074433d89c69d7f1b7c295891b10e240dc75f4ec1989a2b5c36f86b90a5614c4760891b1eaa1b4c2f48f791ea618ca7bcc52d22553d5636196351455313636f852b0a621aec6268f538c6a3d2e3e0817f1b4d3136295853118993cf6304934c8dbf19a4296852f0bbe2b3c79e8ad70db31b7c6e286d89e7b17a426586d5123621c4a078603132d1b6636c90629e771de406f8eefa0ba5002761c52b1e653b0681b88710a563afe825947b23793a96296852b0b0a15cc7f44e898082539a733c79906b5107e212841e9c7f01640a4858701311c6e38b875e8a731c6c29c46459c7e3d447a1856d1e6d19063208ebf0c8a3cfa320c6430c823b1a720c7f31e7938fe71f8f450ae23cd271fc5830ad63ce23a2c5630e8a55ba71cc4cb10aa5002718c5a1236938960ae930c9b1f01bc6c74e21a33a49ca70ec59d02c65a2a375c065028e1baa70dc065238114e601c85389c2f017c01781fd013510360b180c8859b0b342064e13a34a4f544b441f780b607dc6ef4beb97d61e045dc4e0f8066210a706c83b1c13427c703c7150b02461a702d10917b6114c5f14e03a6fe35442268d3c9bff012c1a58df982ae) (q (ReplayFast.packedGroup 6 0x9de27984f12bde13a41358013003609a473d8e7d065e3a3473f83af1d761e8413b8e8b1d0e3a3c061871714be4a1c74185971d0904f6222826b270e27c439380ed04d609bca0b89d504d206c40eb89fd0d8a04f41764ebb89e257bc3cd8e8c827b03b426689ed09c204f412849f18b624e1c8bb80ed04d2278475d80bf13e2467410581d7042227f43388ed907a23a9a8cec445201b09ac13786109d771114135826f0c2216c49c3917701da09a41358445061a29a4137941713aa06c40eb89fd0d8a3aec197900d22ff1e6c6fa500d82961e6c3d387a520193aee07689d50286006c13480211bc6051473d824f028240c41c988cf2b8a27b22d8c0df028609ac009801b04d20b142d89565233e24126bdc4e909a241ea2d8c143080e3aec2d8826b04d235ec76a8f8b065e1e6c78d4d7b81da03c406f8d7b270a27da6bdc0f1058a050c009801b018245fc8d084e90a2227240468d7b20f516c616281430026006c77f919d141a16c465980c1136202346bd91cb22fe46828e5c4e92377144483d51a1858a1232659c14304d609b4239847714a20ebc52b84f109c212e427f88cf20620e2408a82530d86459440a8a648b630b1406f814304d6004c00d8269196616c48cfd38501814676162814304d6004c00d826f04d245bc6599417018145be2798231058a050c83d85110aa93bfe0a184071d773bec033c26b1dce09a4769826b21fe0b14009801b0592379c922916f018a030491f923d1d763c0c2b082151dfe3bf403386431d3e1c8c4454905920a276c0778a5c920b03c4482493784d609a4b608ee68b630b140a1826b0026006c1348f8b196648f40628f110b623c542e58936a2ff467416281430026006c060917f1bf94676135826901060234ab28cb308e626c407889c8a2ff09ac1348de70f4a566a8bbca3b01da27628bac0210036004c136900b0286042413582691c9e3924725847108e603046ec82c9147652bc4ec5173876657b28b8c7dd101542b627890aca1af0aac86b516381522dea8a7c0a9167104ce1c295a30265452699191bca09b070422687d709ca4132882c017001a44128a0c1a516a544e635b80ef0ee944967908f170fd63c62890c4e12a96188288fc1b70cde0cea88cc12f04b1445e35784e122231e04859510d8bde1abc66f510983620932882c31b024e096287cc6af0cf643ce36890dfad02246a42bc85702a1122633786d087bf0f7c24450cd89a21af495290cd0a11437681e93771fa5434e3ee87d90e19433e3379428a19b582c82f9222a17f1b0c31050b3897e4c0c28250b1863a03fc09b9352901f206440750af96a62344855c17f10e246f2854c77920510826104886b0a0542268189016a10f12e4aef4015a07a005483f508388d612fc298506190e240dc8de9061100541d63e3845f15ed418e2159492a0bf03540248014a0bb40f42509122a0934b049ca503f891a3bea81dcf4d1d2605246fd503992ca25bc81888772b5e094a2e0c5c10bc540be7be87e2802b005481f40b1802a02c2812c0152955168e00a85a2a03b00549c5500f802a5a9a805c0152d51402600a9512a0070054ac9431b802a0c6a7fec0152bd13fee00a95489ff3005496e4fab802a3eaa1b3c01506cd04ce00a8132823f005408f4ff1802a54623bfc0150efd3fbe00a94ee9fc700548694fd3802a50ea7e7c015263d3f3600a93b49f8f00548574fc5802a42c27e0c015261d3ef600a92ec912b005444a4fbb802a4482386c0150e1900a600a80289bf30d446fc4fb38e7e1c6a7cec39b07053e6e02385970a893e1617092969c3b0bdc70e456b808a15aa7c0c07105d646d27bcd22b087a0aea7aac7111b693d4e38b8db49e6b451431a4f2f80de05dc8f881e89e530bac9374db586d6018c6da4f2782ba460a762d68111a13ace908875e9d5347948fb89349d4b0bfc2064ea382be364273ac4a10a1139ce12c865d0bc939c627084bd0d6639beaa8823c9cd311742984e418c1e19fc3194e35849218d431b8e2d809a4be2714c4af094a0fea6e8c0150202458a5d2cdd11752117c5d24dd188ca11ac66045218a4239326e5c01122e136b66d68dcb1ce217247374dcb8b9a173c7f84dada01239d42e58ff89b57116c2834cbb8d6612f48684c4d897a334255fc31d157d302e09693ac962b233c6ea45658d621592572d21f12352b3e25c845d0a052afe27b92b6956f13d44084a8d822a497236dc67b0db528966d184b494133bdc7b7836b1d25274e08283568d4f1a9c77248499092274c16394c2940304c41c149fb8cf61b42480c4d11201238e33693d6802b191400a88e293d715b42c38e2893cb13cc83f49d39f2a0b2c7de49c78bde3d3a36dc6db1275131e43884c69353172c2e48e5a92f7045406f81688a3b133c28e44139e4e104c7a34799817605b2385c4d10a31179e27095da8acb12fc86845318d5240cc6ea452d8d6614b2297c6b1097e337a296c4bd19bd14ae2ba8e2a802b1e6400a43d588be1f1c3e78af685e7433c28140238032204200ac3d50029007626f8504802b005400e80231402027c48d8925206e236435884bf211e24fc66889e50f8227ac58084d30aca27ea011c015003a008c4f5852b097e1ac466888d1206e0bca011c52d0a62008a179d08f127e27943e0868328b1027e3588a76804f114c283402383ae) (ReplayFast.packedGroup 6 0x9a47708f1f1b7a09ac136826f09e6505c25a823f1d5a0f44544846b136d047e075809d0286004c010840708e211e4086811e8c5f13d483d44418f8e294208fc6f90e121f3472f83cb0882047c0458e4d05fe3762220c26b1c9609a472482c507ae3914726830105fe39646ec873f0fe2017404782a71cae224c31392551ca10f2e3e389b6823f09ac72582691c920b14726830105fe39646ec87170e7e017482240eb813a050c1358013003609a401080eb1476047c22283cb021239247258eff059245bc6ec8a0d196603021e5c143013a03ac08f84451476004c136801b0042101c09e806722de0ebc50684f11966402c8d0411f8c5e28ea075c09d04da09bc3c8811f1b0e03ac52184e9096a13341e540eb813a03ac08f8e4f0f22050c135826f09fa39341d784f1087611044ec94570d7221c448d87e1148e29dc7318937902a2922220c01304da006c010900b147e11749c289ae823f1e4407581430e021be4135801304da006c384826f04d20084084822f126e3b5477d813d075e13c408f843b201608fc51f8ea107ae110249bc14300260084084822f0f2203ac38086f904da006c384826f04d204f452189371da6298456d89ab09e2047c805823f147e0f4474f4adb802609b400d802109e6073c80589af08ba28fa4d5ca3d028626aa530c14304d609bc21c913d09e628f44d5d5ef2086282a49bc0130042042409e8a43075e08bc49b84d508be28fa49bc4f120f51e46075809d028618be1c485b08bcf24dc77d45b184d609a47248e4b058e393a075c09d028609ac009801b04d2101c1c98e491c9603ac03382cb059239646ec923f247a1e9c3cd8e531ca239543a28e5a81d703ac51e84f1013a11142d8846f22ea290a2d8c09d07260f2e51f86f90e121f343e38e5e8727050c1c4c0130042043209ec22f1af503ae04e8143002609b4137802106c603ac084822f027a13a426884b484eb1f1c51f413d8286004c010809d06c603ac084822f062a1114136826f080e0ebc0338da1148612ec26f9435119e231c91082691da608fc26a8e9f079628fa075cd871c9a472c1d7409d8b6209d4078809d1489038e26f9058813b027413a80f114f604f404e827501e2050c13480eb20420e4c1c480df01c639fc17f8db4872740847408389823228ba075c4f504d203ac6dc8efb04ef1e7c40840eb89ea006c010949d0281038e73d832f1d190276278827501e204f42d8826b04da573c1c48381022a02741c98a44813b02243e790a701da03c406f809d01c603ac13b938513a909de20586c515b503ae9c289ec81c7429c4d58adb137e1b1425d9034813b429c1b180eb01c603c4135825f003600940f781e515b609dc97181b710fe3ae44858675036e1b1477585290c1a02743294277a14e28ba13ac13d0b6228ec13a847108f211d452889b114ae12e413b90a7141a2c5481886a92b9e298213bc13d0b6228ec13a847514ae13d42388a51097211e44d88a4d09be13fc4679031293a2934506811925c645ec5304275827a050c13b8a4d04ea13cc50695ef02323a0213ac26b027a3ba41348ed50b6228ec37c826f080e10ec21c8275110e22244488935230a3c4c4b185610ed63ecc78c4275806e09d487e83c90e4211068a38f1e84ef16c42208a3a827b16c409e8a3b04ee1106278826b04da0e541c04277827a1114135826f04ee283411893af09e6505c21d89b108d6295c741870104da1c24266902e84ef04f4526814304960464af78441136209dc4d88d9700260094274907b09a213344ed81af14a2061c73b4441827a293408c8143049657bc2f385b11476111406f862f1b6e09a473d826b1cfa39fc3d0879b1d0e59f47478e8b017e110438b92871d0918be135826f0c5d179e222826b04de179c317c4f50875179e09e844504d609bc3179417141a07bc2d88a3b01be09a46db8a610d8a1e442b080bf060e13d421c81b11b060e4c52b84e108be0944528903126a2233c2f389da9b0728340a18269149a57bc08c8e8d1cf6360c6ed4791827a1114135826f0c5e505c5068db714c21b142d881430f223aac52695ef2b093aae1358d9f088a09bca0b8a0d14761c0437c870909e250dc08f8f53036212dc6cec4e12a9609423c8c01b0e02111409e862f1b6e157c135826f282e16c413684071dba13c43c88a5b822a0e223c8c44504de16c409e8a3b080e09ac317941700361c046db855f1dba50dc0d88a5b141a298436287cf049e21fc818890b119e1e448c286710ca51e46278889311123d4c6ce803704f2444c8fe87911e5a3aac3188f689ea728ec135826d14ae0e4c1c04d9d84d23674278907b096e56ea76eca0d028609a452695ef02323a347428e7b27b646126dbc26f26a918be09e89b1088a037c13782691b6e119452884cd07f60ff4317817f0f82448c6d389da9d0711945284db7936209de2358a56827b111409e8277122609b413782691b6e3a0c25a4ed79e0e3aee1978ed29b6f36741978db69d0703b407889f7139213542688a9108ba2aea6dac7a12cf927c66d1907a84ef03c42d8814304ee051c0a28a4504d6004c00d826913e23b4c7688de31dae0c0c06187a11db6158476e8f551dbd27c6197826b0026006c13489f1018629a48bf830c93e309ac2b0876b2ba627c47798f5d0e2e36d47b349f18f423bb47a28f531e91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d024d2c2bf134a12fc6de954713a936f62218db9902a044a4f0c609235d110e15f89a508d62814358844313fa276e2148a7688870afc50289a508d612fc135826f13b6279c65984f50fc2275422184e1036239124edc2bf134a28146dc89e10cf61ac480a8b8911a2275481b86db09a6276a6dcc6b1211e375c4b889d511b232cc80a89e69b3b09ac13484a6857f394c37f8e53057e279c22986f90e1227546ce87cd13c21f1c1d98dd7140a2d4c0bf8db925d136767298dbd057e279c13481a508021f046ce8a051b72391a729c2bf13ce114c6de87010e121f8c4fe87d71e4136f615f89e7097e1c043848dbd13fa1f8c66888cf20624e6ca4389d49b7b0afc4f3845309ba12fc6de81b103a2275472986912a6d394e25f82bf13ce13742298dbd036207444ea8e45140a0834723c4bf19a223445a990372ad1391636195369b7b0afc7228a050d6236f44f38d9d0f82069434186f925c218e47cd821e9b3b12fc6ce96b69c8b36e415f89e708a613746de91410f821bda6dec2bf13ce12fc4f0908f1b3b25c446c8cd0857f1be43848d9d13fa075c6de89d509c20afc3e689e108be1f1c6eb8a050dee1a1435692e11c8208fc96842bf84d609bc1348473057e12841764dd78d621c7e25f845f0e3e423a6decd9d275e27f26cecd9d208e27526cecd9d08e627843e38445097e37544689037100636e635a89f69b6f425c53b4d9d8d8a12fc80681b11b39276e4ed933313ed2fb67878bed088a09a46db8ed30a0e234443890371b724ae4a00832f003229926dcc019140936de40a8f0e97db3c3c134840117da189c77d8f0b0fea3c0a5f6d5d30f461e5c13482c51da63bec7858f071dfa3c0438e803f0b922fb26daced71cb6366e75d8e4c86570cac4634d958ed6511a6c6d5890a05360e33a87d70ff51b6e11886da9af712f458a4cb389e609ac13781e11b292c5636186b30a061dd446788d701be40c446682530da604542f4816895cf40dc9b64adb89c2137450e4a918d8619ec534c6b10da129865738a950d621f1c49f4a5ba37a27c60bf8b5293630dac7cc48a584d609b427b88a492c71ac4ac746db89f641ea2d9c65b0d1d144e28192f10ff9032e27780ca89031f1c50c41e38f8e2a4208fc689023d032e37c87090196258cae181e313e21334268851309021f34530801304d2008436d8a5b0212057c2d987790f691b6e53087790026006c1e587810b661ed42f489b1018618045708a910db627da4d8c5a70b5e18e22d9c7010df20c143b6918f0b6618e2240c9632b8627c426884cd14c2144c0f180cb0e021be4135870904d2086c24087cd136209d431c918f21fd26c637c87090f9a1de4380801304d2008452d810902be02ec3b687b483c7570c136801b004a09bc534847d205613344d88a53096a08c450681e31b3529a6ae1826d04de289437c87090a261f342208fd694c3004c0128215035d296e735832f1f11258e78780cb04da09bc512851312c609a4135857292c7144c5348a3b0f022912452c12d06fd032e6d180cb20f521362bc926c8197213406548939c2a0b247ca484d84d209ac87f8f070f2e3c3a065c4cd0df21c240658791934628fa065c4d1099a1be400980250e12032c289902d109a1f343c840cbaba6032c3cb8f06909b13442668013004a144c816884d14a23bbc13489131dad213637c87090f9a09a4758479184d23ac44f0472384da09bc2678a248e431f1c54d46118f8e262a2fcc26b0036009413781e5254607a224cc96d12e222ac46c83370932140229dc4d70219129e6c6959b1de20b2476d43f784d609a47728ef905963e5c7b24393817229a2181c94328bd0b3626e84df14dd08fe37c80130b221512101c44908b62a8208fc5f90dc103ae26195d6816309ac3c8409d8286004c00d8021013a03ac08f823f0f82080c16680b10212393c72683030fe63962166c26b023e09bc27a8439059a080c04180eb013a050c009801b14a20e4c9d79417018626dc1fb84a714da053442988d50ed6574c1d48a890976137ca3144a7823e0b3427a809d0406020c52890a707250fde00d8025022a3d821c9c26b04de10e40d8843b04da28641c98a5b114a093c36287e115290e4e50c826f14da224c18a84e7029a525c42642cd847e047c04e8143002609a4010810d1c920f4c7274203823e09ac137861104d203ac135811f061a08fc162809d0036101c1c98e491c96393c6ec872107a600c413d8887111a224441e9185059a394c73090e312c6395c2b08202847f13d411f811f01d60b1404e814304d6004c13782690042101c21d843914c204247248e4b1c9e0fdc31486251c8a394472387231bae221c446889111ca461429d8e530ac2258a1fbc09d0286004c010823f14c204246c3826d01d6047c137826b087212d47278e4b04d2392472b83f71c8a080425382270fee39641818e4c894f269425389b087ef0fdc31891591ca2082c01f87231bb215fc88a918694c309ac08f879184de10ec37c801304da006c010900b228d08fe0108013023e006c0a1809d1cbe0424058813d1e3e1e4411f84f12bde3a44449845f2d7e2882449ca19023229b211fc7910042004c00d80b1027a09a47708f1f1b7a09ac136826f087212d40d8823f1d5a0f445288a8914321384a5c958f119e1a448fa47918042004c00d80b1027a) (ReplayFast.packedGroup 6 0x334e7ac8e211dc603142b88f3f1e1a23247b187f71e420bfc2d388ef10ca23ac42d8f770a2e3abc01d804724b63b1c320866502e201a40fa91b71ace334c0c682cb082d169e4648f630e7a011c786862d1d8e496c92285a702b2165e7a68e1b1d2515c67ac88c91ec6011c2cb87f125f23dca062c0471e1a23247b185610ae2160c79f8f4d00e6058c7cb80c49c4323247b18f591f2a147c65cc7f11ee5240e8878f6e91933c343d28f76911b189475789531ee5218631287f31ee5213691d8f308bef2234472923a87cb1cec162857923ca24d484f8715109a4a0c0198ee31bf60bde17b8f0c84c70b142fb82631ee64f1c95883f507ca3c84068884385b237ea131c73b0e2a148c3e188c904c6388477b45f7a5264aac7b983ed0fe63c8229ac5c90e7615e438a85350ee2500c46e403d9ede3c8417582d51dc601149f58f6b0b3a16a42d78f311e9a17243f98f73252649941fa83e51d5e034401e83291086426c65c459d8fee3d6208bc071008a49e201fcf310e2a148c7ac82c50eae15846e087f70fe23ddc7908f730a3e3b8c130803f05963bdc7f88e931fae167484e91a524fa3d347638407244e01840f782151d5e48ec445817111ba2384473866d105a218448181170bed3f5e3ab8fd69fe30d843a98fd78f5216d27d9c7a91eed3e5e17f8f958fee3c827c4d05f1d5d3d7e1c890789ebb1ac43e39103211d3d5635d876d161b1a245864f53802200340f447838b9a1c7413c94a10f053cb649d9099219d3bfe22f82f29dbb12f446788d1206221c480b81f50475105e25c84169d7312e476e4e7f89e23ae2734c4b91cd114f601e853c83ef0b640fb4cb98e22466a4a5c5791295080e1018cb88ed31da473f4ef58d8643c208fc6bb023d363e0218d8e9c3715b470d472b89563fc22b5c72b0ad50a7e131829e9d330b1474c4eeb89c647a276fc4912809105e22384169dbb13748324ed78986416a75cd5a31ff52b1ea4c8ac681b3068406c4eb189724ef2756c4f51ff93aae22c92bc9d2b1164a904e858992512a73fc47f2a29397627293ba876f11fc1db4e598c1e1a04a4542f385e61b422cfc4e10b3d395e250941a9ca71e5c28695d29377262453d8a6f13762a0450986b50bde1872722c26d04de13bc25a4e41888a51fa4e9c6b904da09a495c929b01be419c54449a588fe26920adc4d713a5055e1358ef904d23b941b58f0f1d2a0e9c1d5815902ae056c6fe8e631e9e0b2402e93fd14763d94197879b1ed9369e4f68a8900260094af889be937726ec4da4d9f8d6e1dd2391c723019532ce22383b32c0d14b68388ef6828f12f427086c30a5a14140a3953495b713e425a43cb84d609b41e54ad38f4a3a5254ac26b04d239247258e431cb239741b582cb14792986275838d0e45296e25e8cb094a73aac2834a37803202a24f3c9e701da294a50cc4c3281d080e1018a89089e2a124ddca13036a29ba4bacaa109c629ca42ec50b1d011a1625c910c8cd712f428288cf11a240c4438823d0d221acc51b8a810c42267a240c26b04d23bd476f82cb1ebd10a612c8701003600940b385e5085207a405d855e8853004c00d81d10aa6031a205c4cb0d6232c41eb958e87d708cc54443e984d609b41378d9f253a3be21e5c4f907010c0e73f8e53099a295a12fc47d134908fe33594288467083454d84430d6612f427e86f90e1209a43e6823304be3aac542823f09ba31343ba88d111ae32c481b88cd02fe29dc53086db09b20c0c1e583e9136e19ec36a901303c50fa637c81d10d06088c31c8f9b25c10f2e1d0848484bf110c1068a9b0466097c1e58cb3152a19b42149428879709ac137844508d6505c1e5425f8886083454d82330d661204270823f088a1fd410c900c847f083454d84430466120436184e10d6625d425e825f1c8a1dd4658915f081605c433d806110b908ce3598975097a097c6d396b712ca25bc4b89031119a236453b8cd1152a2a146598a1909c21b0c5488253202e01840b89038841b3a1433f820d1d0a110c11f82330d0a09ac13783eb1ca60fa413489bb14a61b5c55349bb897a13749f88e571b190fae1f5843b88d6114c4dd43eb84d609bc72983e989421f8421d4233841a3a1437c8013004a1c24119823f1cfe110a11fc20d1d0a1be400980250e1208cc74283e90f9e1aec30791eb225208fc87b8e4087d3083474286f900260094384823308863a1452d84db07d60fa46e0907a94b7111425e85031b1a23443e08a5a93e31f044f843eb841a3a1422186f9002600943848233088a12f413782690fc20fa436d8adb0a06363446887c110e22b4c20143e987d20fac5a94685841a3a1437c8013004a1c24119c7cd035e2d4a106ce85088608cc222820d08e61a148a087c11d0712f46c6468589b64ea456d420d8df21c243e686850d7639045a9820d25c208fc894423388863a141198e829d57117c2298a849d073aac9c08e829d571be438487cd097a42bc2824a5b90e2296a119c26b1d0a2694250823327522b6c22182691d231ae425e85051cae563a742c8150e021c24405937b102128be53d8a2f02322662741c4e109ba137c509904714dd39fe2698e529cef09bc13491a89cd711c486b4e578f82234485584009ca709bc1348e4787fa3d2c1fd49fd89ba55fca2b49a584de09a41764443934a27f42218dbd902a)) (q (ReplayFast.packedGroup 6 0xfc6fd80531e6223247b18e0d007e37ec01e808711923d8c0298f31008a16642ed85530aae3d6474980592372377c75781ef03f24754763404580a63cc401f8dfb11923d8c79f805f23823824475403f9e1a00f40298f3111923d8c38a803f1ed63ecc7a685c902f23aca01fcf6f00a63cc49f58ee3007a23247b187150e763aa201ec03d1ed6011401f8dfa808b011477b82c511923d8c6e082d905ae3c3479081c51dc500fe01e8f6b008a3bdc04382c511923d8c0298f3100e201fc77182d51e1a3c8401f85a10b5e086c79f8f4d122e398421086eb11ba3a4c880837b2382418c0348ec680ff00f4152404591923d8c16882cb1bf60a54771403d9e1a0b1404380531e6223247b18715007a3bdc16882cb059e37ec7718f21007e011410d85a10b5e245479f8f4d1d26172470d86eb11d6398484f834b22c214f41f68eae807b021c0298f3111923d8c01e8ee305ae37ec01f85af1ede14d47a6403d810e00f40298f3111923d8c38a8dc100fe3dbc39d8771022e49e46fd804b1cc214e42e788dd11c2239488089451282466c1948263031500f64648f631e4200f4421407f858a23247b180531e62370400b800d00ee01c403f8e931bf63cfc16c8f2103fe0d2c73080cd0a7107fe93b828f05260f7437886f306ea0af4193841e838b1cc41a68d7f0522003c00683e707ba0b041ba86fb064e107c15d414580a63cc44648f631bf201248fc8eae810f021c6fd80531e6223247b18e09010e37ec4648f6300a63cc447589471e1a051416282d905a20b5c3ac8f211dee3b8c0c58dc124e649f41b1834907ce3dbc9a3878f0ee23daa02dc05d00b63bdc8e38ec68317304479f4179919209f47b14145926a014c79888c91ec61c5413e875e810f3c344648f63010e3bdc17581451eb21fdc790881301121094a494145810e3bdc0a28f3f02f23b8c1758071236a3abc0e2818b1e4107160438ef705d6051410d91d7081a17920bcc2e5008a014c79882a11242058c7308e930dd63d320a2cf0d010e3bdc4b4863f0ea601c413580531e6223247b1871505d60a841b091a524e63a4c203892d00723d640a28eaf11b6239c4178179008a3b8c87a8f21213a3b1c030888a82f301c41358f290052075c1e09364828b010c31e802902f2198a01cc2a105d649cc496837906c64694203875306c23a4c4b4863f00e209ac4648f631f0219647578ec702e2018401c8f211c2607cc1e081c50052218c022888921ea3b8a01cc2a11cc2033c0298f310072148c6e0811723063b8c0a182611049021e4648f63028a3b8c02281ff058a0b3c790851f1ee60bdc79f8073018e086c04342f780a63cc40a28ee311923d8c0ff8f0d27d63dac17b8e610a72237488082c5008a0b3c790925b1d8e1cfc3168f592306475c0b1859685ef051477188c91ec607fc1678f210a3e3dcc7868f27010d07fe0a28ee303fe0a967b58295a7d63c320ffc1451dc623247b1873f00a63cc438a875f126a427c29c8e6103fe3cfc17b968b02ba3c320ffc0531e6223247b1873f0e2a48620a2c8c91ec61cfc0298f310596051449a91e4831723247b180531e6217dc87a4145a13e014c42640cd91ba44048ca8f6e818b1724905956e80a7014c4648f6280f7170c30f405380a618c47b9807b010f1fc47ac407b8c4e014e01d80531e4223244308f6280a723247b1827d00763c344648f631d5e37040438ef705d203346fd80c5005e3b8c02987371f0a49e49238f3f00ee01ec73085751d263b1c0a281f1120503160438ef703fe23247b1803b1e1a0ba40668dfb05ae3abc062818b10c507fe78680871dee0ba401d80cd1bf623247b182d71d5e1c6c49a818b9112062a066c0470b52086c93740c58ac20ba42ba8f3f238e46944b491971d8d021e0438ee311923d8c16580c50e2e3abc0668f7312a6222449a875e819b189401d40c5810e3b8c01d8f0d11923d8c0668dfb008e0bfc06240cd91923d8c165829900ba15d42c38f3f1e9a0334446803a8317254c3128f72819b221c44882a50bb62822043c0870ac24322062c5610436031c20680731e9a15b479f4087807623247b1808705a237ec2d490c8810f3c34029873705ea0a4c6e082952936142c9238e611afa3dcc01d88c91ec63abc0438dfb0b520e9c8c140878e26031441f8086818b07bc0f8848b084e3b1a01dcf0d11923d8c7ac818b1e4203344648f631e1a062c790827d1eb200ec6fd8eaf005e36fc38b82d7018a3bdc02e9235125620ec41c81b11112224410f827b054e0f2420384870a2e3dda062c8c91ec600ec6fd82d70e2e3c340628f3f03163c8413e8eaf1eb207fc2c4802f238e0ba4763821f175649cc02d859106f640ec940427d8e763dba0c5c8c90b3a3d8a062ceaf1eb200ec6fd88c91ec6162402f80c51e420b6440f8e16818b23247b18eaf1eb200ec6fd8f0d018a033677180531afa32e2062c44500be1cf42a381ff0b1200bc6df871705ae026c41d88391eee2224880851704f6153c31683c90c8224ac77b82e90856121201dcf591e1a23247b18eaf008e38847718717018a15c479f873d0fee3c847bb82ff0b4e145c47588ef11e6216c44488651136334c01d8ec7041e470c2458ef7080e0b2c8c2403b807609840b8806903ea190c8db8929080e0334245848501760f2413e818b0652039411b81091cc1) (q (ReplayFast.packedGroup 6 0x1f04119817f1ced09f612f83a103c609a4772826b1df2004c00d86a707ee0b2c7a78f650f3648fc91e8f6d1e821d1479940cd84d23b941358ef91b8a12fc35880130036135c83d84db0a0a42cc46a877910a6033406f827d0d4e0fdc164829101823d3c0a685ef022a2a9c9d68a2e84fb2914886827c852309ac77c829b07ee271c53d425f83c6097c8b283ae84fb044c505425f80fe02740f1826900763b941358ef90026008412f84430212398c4f384dd081608cc14884451d21097e1ca807f013a078c134803b1dca09ac77c8dc31b8a12fc358825f04fa0a44222829514da2a1426f831521d610248834295802609b400d826f04d2008426a900f07fa136cb4c4291858a141c79188d705fe0c044668dfd1eca00c439f871704f6222449a871b0be22bca13ed46114a1097e1ca807f013a078c134803b1dca1ac412f8275a652141a12fc44707a65b9c537403b83c600ec03f8ac904be2994054809d15362aac26e8447076650d4468827514920e545408dc32bf109d6134960884bf00ec56481e300fe0e841c88a8109be02a454d84bf1492116c27f88d1206e21c41358013003609a477286a71dae030485a844283c700ec03f826b0026006c13487a503c62b2425f825f07420e445248a8109be141425388d1018221c485a8ae1281e281212fc03b03c601fc3cf8ac9097e2b2453286f90e1202a404e8a9b0e421f345298aab1d720ecc6dd8f69119e137419541e380fe097c13a809d0d62006452988d1206e5adcb0084410f02078a13ac07f0d621ea43d287050e021be4135801300361c2413483a10722006413a84a7018210c4b0f94e92dfa28ba13aca3d04ea5b9a12fc7a90f4a01fc12f83a114861be4135870904d200643e68a890f8e24bc7d8425f8d6201fc37c870904d2295c00c87cd15121f1c847896f10ee4e944f6826314e6097c7704263a6d62aea12fc01304da006c010839509f2290c80582731511085e2698f7c807700ec10681ff8d7a4dd201dc03b00fe1aec0ff8b0d137e004c00d80c31566023c33e8df083ff1aec4df807f0e02004c00d86890cfe030c559855f011e37b48b385ff0f4a37bc2b68df2807707fc9bc820d007627b4265904b12de21dc10689ed00fe503c55d403b8f821c0438482692a6206948a0868b08e618e45618aa10fc61f5c01d41ff83fe083434581f78d7a1b9435e81f683ff01fc37c87090f9a2a243e38217033e07fa10bc9ed20a62aec0778e5e83ff1af400980210a1214ec89f41f78f521b8a0e2c22f09a239120c5d1bb0b6104f66cb907a80ff01fc1d483a51302261409e818b131609cc4c586f90e1209a43e6861108c63e3a0c5c13d00fe0ea44c0826b0026006c13484cd03161e9412f80c105a5062e03f84cd027a0ea44c083991312146c274899105360fa209ec07f074a004c010813d021226141d4898107322624135850b0a22145c0c58273131611bc4c8829b20f637241978d8a831709a46e6907a827b01fc11784d1027a142c83d413d80fe0e944c283a913020e644c49461131609cc0c5813d1321062e1358269053611247bd409b87124d4203fc07f13120e441ca8981130a264c234850711a240dc04d414589aa269203fc99309be0d8c25f850511a221c481b8145075e01fc22191bd209605fc3e08e770c2101fe03f897d02f3135c36d41458742137c25f850511a240dc4c2809ba666266203fc013004201fc04d810d0e121be438283630e02092cb0f826b04d20e844c0814515a653a20a2c07f0742260426b826b028a0dacac3826b0026006c1348178828b26041358013003609a40a28179894e091406041458f4a3dc208bc26b1de63a341b58f668137137c4cc86b50136261406687792165026e88b8781133e455404d40cd84da09a426b835e813741644c540878d6242ca03fc24b09be0d8c221820d0d72267c297866b216617344cc4069894e1e94353405d9326267c4be897700b712fc35880598cf6457a029c26b04d2224c7c1404585063e1a01fcfc7217100f62a18c0e80734dc440540339e021e947a7402d82e2018440e401180a63cc44648f63005a15842b385790b0215f479f8f4d1bf63d640088f0d00723874296401191923d8c0298f31005a16046fd85791e9a159c79f80111dc63874786401180663c84016856100a63cc44648f630ace3cfc0bc857d1eb216046fd80110422085c7638eaf21ea221c44892671dee00e4786401180663c84016856100a63cc44648f630af23d342b38f3f02f216046fd80730afa3d64786803902c63bdc8d380c31d5e004487a88871122499c76386590bb63d82019c8c91ec6014c798802d0b0237ec2bc8f4d0afa3d642b0821b1d4a3c32016c0531e6223247b1803f1bf63c340228f4d005a20ec84f8e0f1ed61e7c7bb402d80b23c844648053007e021c02285b91e9a3c347988dfb006600f47b187151c7e07dc7498ec7005a017477b826b0ea60decaac82e11ede3b8c39d83e50b961d7c730893520be222487a8eae805b23240438053007e01142dc85bd1bf601647908f311ec607dc7638659006600f47a68e3f1d26026c01681ef03fa39842fc8f8880b323240438053007e01142dc8f4d1e1a3cc46fd8033007a3d8c0bc805b00b224d449c909f107a383c8ee80991ed639840a2903a80b3232402981791e6200f48f28f62808b) (ReplayFast.packedGroup 6 0x121c21d8efa8267026c0128037022e00ec37c801304da006c384802109f6402c12f405d82663c2a01bc0250136051402e803701f31af44f04037807609b401282690136051402e815b0e0a1be43c481450136009408b803b04da09a402e815b04d600dc2f480f90406083413740f994ae29942978a0c806f051404d802500763c1c7808037027a078a01bc03b1e0e09a4769809b004a051402e8143046e3934101803704f2173407c413d822e00ec136826900ba056c37c801301be0a441e5876b144e15143618efd04c6172427084bf139204f4152426f82be0c2a106c7a305d5080e01d82691b69078e01d826d04d201740ad87050df24e3a02ec1ff045e00ec135805d09ae18bc1e589bb2bde497202ec11700760f2caf7826b00ba027492e89ba828b026c012803b0e021be438481450f9a09149c28dd3216a12841c4839308f21f8c40941338f8e2a2208bc03b0196133c1578f0f1ca61c8a012c03b0596045c101809b0266078c0098025041a06bc1f584bd007609a47698e9f07a20f5c6c6420d897a00ec134850511a2250c25e850511a240dc01d931d17d9080e0f189bf13da00ec13682690406274c43c8971280242a46d341e383c608344f6809b04d209bc06f92b910f225c4837904b07d61f0423f953084df00ec134829508fe0c0c1c98d9b2a0a264a12fc9a31511080e38286f90026008452b811104061e241508e5a83c7078c04d825f13da2b2451086c304de11fc14aca8900761be438489a284df2b2401d826b04d20c1c1c980bf13262acc2f8867727421b5452b89431235097e0f18133013600ec135826904be0c241c982bf1da63c3c3d1879707963c247808f070f0619aa12fc2bf097a11fc222850311a240dc83783ea83c71c0438486ff208e1f8ca4341c58bfe44a2099c09b0266078c01d80cb038a0b344ba41e38076032c04e81e313260f2c53984e72c6a28820f1c03b03c60f2c14a41e389be1b6c82381c5136a11ac01d80cb09b211c477d41c580760f2a099c1330076136c38086f90e1209bc6d1902513460faa099c03b09b61c8a04dc03b05ee290c04d89d90656137c1e58a3c81370bdc521825f1302026c26d84dd038a0b5a04dc2f71486026c51d81e305a9026e17b8a43097e1414467803b1b420aec009826d004a0ca404d88c7062a28f427b81328137097c4c0809d148200ec13582f71dce0ecc2048a3f1df6026c245425f85ee290c15d803b04da09a44528a3d09be0cbc4ec815b1476097ca5c432f85ee290c15d803b114a28f426f832b846e0bdc521803b04d21ae410682d5149228eca5c8ed3010e234419784c6864f006408942f780760aec276872285d700ec78742c1a1de122a15dca0b007609b413482c114921ac41758a4301960aec26780df06b21de477789d914c204144d5898085d7138416a8a3b222e291216bc09d14810b5625f803b04d242cc282877911a20abc4a184d713b10b0601d82c114860b2e36c80ca8583282c16089af097e083427e86f90e12551c52391f12682518433f87a30f9a123449142c1841a00ec37c870926f21e4215dc03b04da09a446f80ca854b19ec86842a18f022aea148ca650f022b8213ed0ed20664052119c9a91ca1059e7368fe50b9a3f9a0abc6b92165045e22189ec8163104c4d48a2a80d333347d68f910592389a01dc03b04d609a411980690162057435340b182ae00ec301816700d202c40ab803b0c060eac38086f90bca4fcc3d540b180760e9c489406980d208cc0ab803b0c060eb41d383ab073609ac134879f0f4a477c08e85e504fa057454a848129d653a4058820305220a54150811706d61734768832f14b90a86526906b14f50a5626f84e114250a4601d839b13ee277c2e681168407295c4f680f5157502c637c826b003609a489182431f36128426a8e31052218cc91380b104050a46135826f04d2082c10a84390407080c7c5427d8f4a3674119426394e6295c55d831509921e048a9933280d300ecb1b823302ae180c1d5806902ba10a2119c03b07560e9c51d823304bf234481b9333148908ce01d83ab075a290c1d38a3b09760e6c00e8a3c82af00ec1d5839b04be08cc51e81571ee1097e12f803b025e04541d683a707560e6c1198a3b1416167ca5c88cf2062094c361893684bf00ec1d683ab148608ce01d815900d309ac134806883c71ad452241c5845e135c83d418b8bde439a09ec6b123450336361912080ff1f1cac7403b8076033428a850f00fe08bc83d407f80760334287851500fe08c483d407f80fe00ec1d2809d0026008408480cd0f521e9428b83a907321c1438086f90e12587c0e28a952e0a115c4f340cd80760e941cc807f0e0a1c0437c826b00261c2401081e32c3e071404e813d021203340c589e7066235e20c5cd870316142c2d840cd813a09ac5068a1313aa033450e413d80fe00ec1d2809d03c61c2437c870507321c04b0f81c504d6134409e9343046604645018a1c846729bc1488a80827b09ac1348e7d1cf604f4163885c838b0e941d48399147a282c51d83150992046404e8a411dd621bca2b81c513b1078ea4a803a819b03b414d8e4a8077033401d81e300fe08cc52183f7125e3d3a119c0cd00fe0e541d08a7304c6295a066c03b0d62078c03f8269097e3b9412f83a107220334221827d147a137cac7840b1962)))) (q (q (ReplayFast.packedGroup 6 0x29a421d89191236241c81b96430fd25ada29ed363033e14e419789a115c60cbc56586bf0a7a0ea43c090b514cd0ea629185270752580229ec32f01be03c412484d714cd14d61c887ae8a430fb485a8245270a128c250810101f614d42908539865e1ac435a8ae28a43037c19785230a52149c2908ae31472299c11586c50f0222d447c85d48a431b0424d852083a707240e9825e8a6b1dcc28a814504ad14b628a82588a43037c08080fb020a147c0a291188a3f148c2938a0f079628c228dc5230a4e29642638abc8a2f417428ac12702420082288c22b0a4e14a435888fe885314a4292842887db0fb419789d10d620cbc4e885250a5214443e796431216247436086d08a2318fca3a89bd0a22521c0f34511865e274436085290a4a145432681c10a21145629485271212228c1158511a30226b2287c127274d126e2948527045623fa21dc5290a4e1b4424d8919092a22d21f6c43b037606dc1f686c12856143c29185290a4e1ac425f88ff093636a46d881f30c4e3662287c1b114462794551450d8d6236dc847449b8a52149c179849b11fd142e76f8418898f1e042ea443b88760fb2240c8d9284d10ee29285290d821934485891d14d10fb61978a0707da28e411586c5036e0cbc21d8ae287db0cbc27d826909ae299c2248acb2042460403a81b107da2ab40ec84811342097c09084ad80a6452a240c32f28da2b8a237c4f304d111b642a9332889313442768268888702a44d04441875a428a210c29b08350cbe1978fd5084207fc4f74421865e3f546de860508822704345842088830cbc7ea8dbd158a181455a85230a4a19cc2208a2323024384b1a8995011e3cdc7928ded008e43ea220cdbd065e3f5456286c50452181455a8673036e1ae41c9440d8a521494206443b8d6a0e4a1e8c5230a4e3b020e1d1bd0d72070a1c9c5290a4a0f42104c08f04110ab634582ac865f0e4c40a81130bfe28c419786e8886340dc43891bd13e2412a197c66907261a2c33f89cb065e2b72214c1c1273621a43264427801a1512156c8150559108640a880b0bfe508c370912b0e9e4b321c9c5ff072644a220fc1b102fe39d483f43938d1607fc30286bb083e27144d3839313c225e220fc67f102a07fc334841f13fe0cbc08989d6883f19fc40a91650cd2107c1978815022620548b2860514520e4c4bf860908d6285426f8d9f1c72173425e8523142a4a7c26f96f31b3e38e46c68fe51fea286c50780df0ef21f0454c90c90c4e46a220fc4bd0c0a14945688a7f0726137c235929f133a5bcc6cf8e391b1a2a5c3048a6301be1de42e686df0f8240041d3805124ea1ed2206c2f725210e4e2f6839287db14a429287d7202a0fb4328440b8f8e117c35a86f6865f1b1419788690d511026235942710d6413a1fbc6bd09ae409c07f8509020e13ec00a43ed921a235a1f5d06f07d3117ca6843e78a824eca1bcc1e106f10f9629185250aa6170c9708feb0a82019a1eec3bb08e64d521e9c55329ed0f4617b89090c990f2e9998781075325b447e85d48727148c293910b0d6e2b5a1c5c22b0a52149c34e888504a10e260d58b5286f71f848b543798fc243921bac26b0c6e1ccc9d943678176087a1b0c4bf045614a429388b5119e25946ea87f5127d0d7e3f08664869b02ec111434b8aa627fa1a4c6b513f10cc625f893f0fd23752197c5290a4a06dc326432b8cf612b2025c31d09460f041ac8f5f0096008218dc6bf00a618ea183c91117490c0e84c8a1885ef149c29488a285d713c48f742d789ae04147af42d588a611642268bce859b12fca40893e846701e44b040b1816208ca165c18f04bd0b261c592a8857f05e483f42bb897e138422882af9dd64102150d1631a91091e01081af01fe091a14ac4d722450a46254907c82ab04b41c1403f82aa44ba009c013007d09be009905e84db004c882426b8026434a00ac013002909a600990dc84c7004c866425f80263742106c0130b45080e009900883c7004c6f041798026400a0a2c013063504f60098eac8267004c7fc411780263eaa084c01306cd032e009877e818b004c7f1409d80263f4a04dc0131f9d019e0098fcc80bb004c7e3405380263f1201dc0131f8100de0098fbc8053004c44a402580261c32010c0130051006e27c84f50579004e01d80250026006c2038067007601741758025058a1c043cb82690df21db42b087a302863b4c04d8f011e0e16ac0628efc8037004c04e8021004a0b142454013807609ac012826910920bac3cb802104da004c234846308da26dc01b89be80270084009801b004a0b1401d80530182050c135826910921c0437c876d0b56158417587a30f2e3e0c7df8fb9018a3ed201bd0290195008601d80250bce0bac01282c500ba1c043cb8117006e09a401d826d2052004c010813302121be43b6809b0b563c1c72682030a4224145a2413384d200ec01287010df200dc162805d0eda02ec08b826d05d61e5c81487a300260084b954117a84200da02ec03b004a09ac13490fe806f027437c87090f9a00dc01d805c813b0bac01d850d0e4500de01b809b804a00ec13582691da63b9c1648de6806f13f401282c5007612142038067004a0b1401d87010df209ac13480bb0eda43fa012c0372c6a00dc04d8025022e00ec37c8709026605e40a286db09aa1f347858611013a) (q (ReplayFast.packedGroup 6 0x4c740fa41c381ae1b0c0bf81c283eb005c265801701ae1acc36185270a5208a4459896f2802005c06b86b30d86149c29482290d3a21e411e82f712361b4c459896f0b9a0d8455e81f509ca2aa436e839283eb005c06b86b30d86149c29482290d3a21e411d88b312de19a41c581b103ea272c110847d072741bc5494361802e035c35986c306c10d36346834c8387005c11485290a4e070a1bdc4bd2a710cbe27a87db102509d630a87be81af0cbc57180d7002e0cbc13a8a832a1a1b5c533433189be555213ac32f28562b2c26f801704ea55544d04275ac6a035e197942b1596005c26586b91472138406b86c515d20f542818d8d1c721dd446887c10f8e1de44388a9d237a02a40bf89a115c61b5c2e68a6722f6516c3019315074e2ab452590b715060a6c7cc40d7802e1ae42938529045222d44b288cf065e50ac56584cb06c2375419883d5081a2ba203dc0d70041005e03d832f140e09d400b8ae90cea27449b18acb15c614e49c290b501be0e4a00bc32f00f6281c35f82750cd2183c00b819f1ba64b943998443228e0decb9e8e3486f70cbc03d8a07002e374c97287330886451c30782750cd245aa00bc07b065e183c13a866913a219f456a837b065e01ec28f8a39045609d44e8867d15aa281c11786bf0c1e1aac3348aad09ca06d422c801709a213bc263817f03562a741d987c7098a0f6c45c88bf118e45cc18987cf096a4e6432f85592175131e03d832f267e281a00bc07b065e2744556845904ea19f456a8a071596005c1e587c1098d005e197807b13a2147c51c8aad08b206d413a867d15aa281c11786bf0c1e1aac33485230a4a06ac243801700a615647894017802e171485c90e51d9614fc135451f80f60cbc13a89d10cfa2b5450383e7845e1afc30786ab23020f9c00780db0a41131e29c82cc88870cbc03d8a0704ea19a42a784428753135c0828248814f02cc4e180a70041095e0338256869717ac369407b8752131c13a86690cee19b44f989ff069617ec30786610396075403d851f0d42170c9d985410041147e2fd831880f7183c33081d503ae52c410580132aae08d403d44c7875209d433d89a687cf1afc0ef806700a60f9a1d4c2750a46149c35883a90d7e518433d89b90a3e423c8a5850912da037c26b88fd1366131c4e5451fa8c21ac433485290a4e26e433b866d211e27144e689650a7a26b411596a28a371f1c16643a984ea0ea43e0851f0d62148c293866d216a4d8c1229385096e037c401896d12e223f446c85d50a3633443c08a5522f6298a1d4c51f0d6219b485a9363270a374c06f8ac514c61e041d4451fa6c62af412284b7033e1ac433485290a4e147c11586c309c20e2c45a81b1119e5c1c110451fa70a037c12284a1216a1ac42cb93a90a3d165e3368adc8b23395c122458d8d7e0a522bcd48d233515c622382cc8a9f06743a8935104be0754050821e8a7b183c0cb81a90a424ee403395830041148630786bf045e096482e918d00cd144626b92d687971afc30783ca89db2a7c3684429845e432c9c885c300a50e4e1d4878114cd0d263418f5a84eb0e4c1a4827487ab0cbc222845308be11ac5568a9d2a4a27421e5c6810c6d09d619783cb15d209d456283d5089228d21f2d635133909d61978ae904ea518454b43cb88520f5421483e509da58d435885230a4e4604810851101be0354033810713360f2c4c34511a29613ec9bb90210c1e4ee402944ed845e25fc35f860f0d56180c2e1939100a61afc35892af0486037c28f444189de205c22043e5885213b41f2942b14450f96358822f0a46149437f8511211e25ac47a84491382163435f860f156a1aac34083e48a2313ec28884d104d1144627d8023151513b6214827509da1114229846b0a221f8427a852124fe286c82389b88a4307840eb89ac8a23518454344ed8d6213b446888d311ae40dc41988cd2c021b543bc85e90bde2a4c28880190f9e1eac3ab87fc8a23202ca438019143513b625f8cd10a06136c40987e1092b008c54342758d62117c13a44298a720cbc24a8a39065e10a456584e1065e518403f8a9c892b0cbc214860f092a26848c081df03b6408412f93b90959125627d832f159602a454e907508771f3c40944298a720cbc26886bf28c209148398a9d13a205fc3e3846525d20ecc8bd8aac881f14a4293822b0d8623fa1f6d60d26650e4e1978a070726275c1eac6c30a210e4e1a489ff072627bc27d832f140e0f5401188d115ce278a1ead17b004e27a21c9c34913fe14948c088172832196c32e900486930cbc294852507da0f5450386c10692103c4f7842913ae13b48c081b10c9a0e4c4848495206e200c3e3935f13c510a61ea840f13de13bc1158349065e281c36083ed0a52149c1c981b1038227a423b840d116a1f3c4b2927f211e278a1c9c3d506920cbc50386c10725103e1ea832f140e1b04207842913d20d2427a84e10a52149419d86d1087606c448c8445120e590c3e78520881f0f544eb83d506920cbc50384fb0d8214a4292843b0da2111448c89072c8619343e781b1081e27a4290d27f08be278a24dc45f0a0d0d261a483d587da148429c819f26c614f4360854f132a126c4bf811309f6006440983d51319153e36085390a46149c2a78abd0bde1b34874891b14b223ec26b936f0ba1153e36085290a4a) (ReplayFast.packedGroup 6 0x82602d81530826005c10482bf1a5a340c654831502320aec29442bf857e51b467042bf874a148ca36836119e508262ff8413002e12fc15f8d2d18a2137c23586bd23e619a48ab8d710812107c10442bf802e1ad4a368c1f19c2137c03f82bf19d5148e25f845109fe233c4689031114e148ca378c72882736e425f85251a5a320435a846b1baa234481b84132c0114966dc83a5002e43ac29288cf195240c408c824d036a14a640a881109ea357a292c6b52166104e3bc85ff09fa205440887b109ea0e84235894c874b138426f8c8082a7054ca158be682a750ac0a940b18162104a131c3a526d1054e131815300b5148e18a8e8482a7312400b8d6b06e603bc43a88530bfe148c047815284c7098c7ea805a86c313d403c426380b64e0402d82631ad617fc00b8d2326d60d8467d4523a2ae359a1b0cc9f102a204427a81e71aaa06d422c8ecf1d9a17b42458d6707423652086ce89021a44cc8f34263a14e016c1318d23002e098c1fb8cfb26d635aa02dc01700b650ac1b085251ade543429145278d724a6a292c3610a3f50ac00b851f1a61148e683946d1aed147e6b780a91a9e137c28ec40b1aed0d86a15805b002e0d845f3851f1792543428e451f89be1ac427d802300fe2f5228ecbbb28da2fc21b0c05b06c2025c00b85ef09f6204c01187cf0cf611ac7ae8d4a89ef0c741c884f704620224a8d84b521161ef421a87e289df137468d44e989ae131e27d8268892b135c134436180b650ac27d8813004619ec3e783611a8111d694f8d40888713ec35888d1206e008c1c9440f89be52e2206d45706e6340a1c5c68f0b250d862328f5c868349ec817405b802e50ac02d8bf51ade32b40548d4f09c22b3c4689037211e1ad46bb405ba8560d841c5805b06810f96228949e80b713e402d802307ab375c5ea4341802e50ac1b0838b07aa33ec1a085ef1ad50d061c886c30d621b4c48d903707ca423c62483411a810f565f383d518922a441f2c6b1123640dc84794611a810e2e27c8c9f173e02243e7838a87a3137464b438b8d62008c646867b20e90d86206801707ca0d8425f80cd07160f6c1e843618d620d84691440d802e327c5cf8ca90bde025a1f2cbe717920f7e25f80cc87b7051c73843d581da1b5c7388d6a87a331240668c2c873b40dc1c9d08f186d0e2e3588a91123640dca30832a86f319ec5c443618232139c33d93d6867f1ac454f8a908657423c68842bf89aa4a9435e9449034e0354a5b8ac704b1035627982bf01aa40f217bc09b009507d627484750e15035e269827f0776391a03cc8151021005e03c8b81002e36e45924079a8562dcc00b8b2509f61ac4011881316c21f3c3e3845f15ee0b345b590472435005e06b80790d862e040fa8017162107d6a158b7309c2132c03c86c317021a4406b8815102217fc40584f516d652fc2298d8d1c721dd43e3877901be2d843d5956b0e923d5203cc0d700f22e040fa8017845e005c5b984ef21264afc40c880f26024cec28e839d067e46641ef427d8996552a0facb1109964e045aa84e728562dccaa5938116aa139c40a8253022a17fc8ef9166838712fc08a82f680f3070c5b980791bae00645b041c3902e01e60e184e700f207d45b984bf04fa0bde1299031023d09f6358807903ea2dcc40884f516d612fc273811512c614bc8af827d0f8217a43348afb023a45a20fac0d709de0e9485140798386139c58884cb0d62035c36c8b7314b6258c297808722be05fc3e085e90ef219a42c986390bbe1eac2f1807927c1070e8b28b5481af035c5c0942b16e62d1c9c08b5521d62344b408b7c81af2d1ca158b730976035c3588dd716c213548af82452435047e467891912ca140c53487f52d6d035e5888b470dae2df200bc01716c24de457d84bf09c211ac6ea88d1035640dc5be86b5100620143e08779102a047ca2d8b79166e19f43ae94710a25005e25f845f1baa234481b908f0d6a2df2004c8bf115e137414d88968007000c81081f501ae070c336800928562b140018017027e29fc1988adc83eb000c27d93a90006070c334837901ae19dc33d942b002e27044de89c51396114c26e8553227225e409785fd0bc9070e00184fb2856035c40987cf03861b040fa8ac50fc22a8c0118a8b089a3d720fac0d703861b0400184fb10261f3c00b86b320ea07d40118a9683eb005c06b86b3000613ec40987cf20ea1f840fa86d5124a2364626849483eb005c06b86b3000613ec40987cf20ea17a417b81f5004639cc097898c85ef000c27d8813002e035c35987cf20ea008c54941c3802e035c35982290a52149c47f409788d60caa004c3e50005001e437891912ca4ae480986d28007070c06b82f7000619b451a400385ee070ca158a2301ae005c001867b189a26b4adc8a1e8007070ca158a23002e035c46888712032233c45f82f70cd212f435982290012001c00185290a4a149c33d86770c1e26b451495b922d6154c5188a1f0f9e4b84a0781b112fe243c2fe80bb031a22d442d86c91076025c71942f7802e070ca158a23097a035c35982f711a2235c4389037119a0ad436a901314610bde0e1801705ee28d4a158a23189a45ec50f42f7802e035c35982290a52149c36088fe83eb005c06b86b30bde0f420e1c01701ae1acc20780170452149c29480d70d661b0c459896f0386))) (q (ReplayFast.packedGroup 6 0x5a2c66443e1894212ac26d835d01be19dc15ec67f0972380c3ba8285221a300a0e8c615090e18443d48efa802300cc3588010806745ec18e808909f20e443ec87dd29ea083404d86888023015c8bd81510cfe12e40e88f4900221f643ee820d01361a247a382bd090a3bb478a8c5d08b6111c3ca967e802300cc00841d18d9217bcb3085f10c3900ce019866282a3015c089917b0bf24084a438115027604d43ec87dd041a0f840a8865b0d0601740e88689090a089c04190d52ba2011c6d68b710b62172a0a8c3e1290e1f743ec820d204204d409d917b0bf2044c33481d10d1205440bdc67716dd054634d84850cd2045435885b102f60174113808302a24b1c427469b8cee34f21f0d4870fba1f6410687cf00ae408409a813b022a1ac48bd85f902260f8432d868300ba07443448485044e020c86a95d1008e36b434d84ef1eba2d7a34dc5cb0be241d46a2465b8a72196c8c043e1a90e1f743ec820d00ae408409a813b0d6245eca8685f9022619a40e886890d3613bc24283e100ba089c86a80470c721f04283971711a107463d485db25c20744350c4870d3b184477d469b8cfe1ac433b905100fd05ee0bd86111e291a261d087670f5d19fe33b8d4518660cc46864673a75e19ae24386111e4514d62fd83190b861a942a990110bca45aca7b87d90fba09ac03a809b0eca14d40a043d38bf6154c1e98067026a430230ed121194515a636186d30c3a24648448b648acf19ac33985670ad119ce79c85811bd919ae7928f2b0aea37aa331c7eb1e89196623f942c8c9b0c7456d464396ca2d6458e864189c22a92277c64109de2cb2320c45b089e2d6231ec7a90f46382a316c76b07421eba29cc4870c223c5a1a8c5fb22550a563619410848f18442438f1480af135c35f943900ae1a0c972819f1ba6175429f824901fe147487292e1228e156429c40578d7e50e426b863f28c244c42848295048e015c2ae917b090e184478e8f130e82154447689490f161dc478d83511df51856877862d0c23185430846339232246c8189037217e18c68478c868c2b0b5430a462f8742202c8b887d9013608343b387ac8c5b43bcb1446278032008c8bd880b1e4645c425587d90916026c312c27f074240a230ac46b08be2f32171c35b06ba0b8c901461185aa2f642328d328bf31e143c3826b290d17de33d8af88bab175497245e78f8e15c229cc4d7033a1d4429c43cba76645141e545d5a5f2374a2e5c8570da914ae7ff894b0a563fa22d8c5f1281916ae33482f28af312e4af3453d924a2364552451d83aa147229cc249072703fc1c9452f83aa1984039821e862f1a1c18b451f88ae4b62022c391063a13e4044917b0fb21f74a7a809b008a083228ec1cb004113be2238b2e87a717ec1e94443897a39ba21acf4f0f423c3a1f4c8a70972137c18a91ff2bf10e4e083802086b31acc3578c508657456475042e789e24cf210bc4350f7a569a0a3c4c3047900e6270840a805b00e401680cd902a4aea01cc0170a5e00e41ac8cad0152353c270851c80730d6429780170d6200e40668217028e13846398c072092117c2d38c8c828f1ac425f850511a240dc0a3916500320e4a0a3c4bf0a0a234443886b120464ae40a38c72842f0c741c88da31e120b9c2708209180e085c1f58c8c85cf0ca400b86b1097e0d8c04389630a0a1c6446885a70a72466c7f0893c819b0d642978017007208bc066832b09c20b9a1acd0a700710b9e358916500320b9c64683e92c010cae04382e7a2ca006425f8347221a053e6eb8d4a819b13e418e839109ae422c0668209086a0222066c31d07224c4c08a84f921164bd426b84bf002e021c282877911aa3d7c1ac885301be041c0a782e728a5029e3b38395014e4f0a01cc51f0a5e00b400b8443065612fc1d2850511a221c404389630e3242d406683290046006427a8f0f1ee20e843b880391df21d0c29e878b221615e2221c01708861ac48c09047036213bc19384fb10261f3c2d5946d00fe352a2d5ccf31d6233aa221c4bf09f6411c277850511a221c42d88443064e442c2d544ef89be13ba2e4c4fb0b630f8c26b962a8657005c25f83a50a0a233c8188087068e44342d840cd897e0e9428288d1206e1ac419580cd00fe32322d8cca9217e34b22d5c3eb1a9514be29795c70a5e005c6b78d6b0bde16ac67d85a30d86429c64f45ab8bde1ac4a868c9f0d861b4c48d9037211e35042d3c4f90045168e35890df0da5098e26782628b3f21c434d459d874257ca187c3a1061d165e310918b274914f66168c410536304a297c02d285614ba29cc871206e0dcc1c9452f802e35bc6918d6b0d6217bc297850b193d14be00b8d230a5e31241b9887912e241bc6a08a37022514be9b590b519f5142e3618837217d054ea3884e108a206d4126888110fe40c445888c3119e142a016c02d00b6054c00b8bf10a5e36e45cf84e10d6a12fc19890b317161de435e88150bfe202c3d588110dc21f3c3ab84f50cd22f7c22985128a5f4e045e4441383d22b1c0bb913e881b250c468402d80b64e0401643d182fa0082104c4e107a100b60a9801700b6104c104840d10e2234440a84bf02260e942824003800600b2294c0032b5d0a7e001829e8017000c0054525800620b2291c0030ddd107e00188b68813000c49342bf800620a215dc0031041) (q (ReplayFast.packedGroup 6 0x521a372c4df09ba3462370c4df09c231fa1f6c0250bd60c64370824707da11ac8bd90510dca1b0c36f46e5a2f61abc63e8c93010e0b3463787c70066322216ac55305a91b8601285eb0632091c3708bc51736021c6eb8bb900662f42370c0250bd20c642f782470dc2004e2a9917b00251b860088aed010e2bba36fc6b10cbd1b6e35884df0cbd1a9e35882e08cf312ec152465f897e0a92317c99711a10d46228843486330fb41238319193a2f946b286790d622e248bd8d528633091c01283ed0b6217ac64d8b6f0bd62f8c548891b206e265c999936d188a33dc3838d3c80270d448d8831920220494009451b97ca17bc57a43ed804a091c1bac5530bd20b568bd835123620c6480880db00271a942a98e590d0201d400983750cbd091e8bd866b048e044a04bc187165100961f68025012e0b54270863c85ab1b0c35886d3124a236448d9037178e12fc2d1880317621f041de8445097e375c6688469177e2f04a278ba2812f1ac41f680250d861b4c49288d921d500961f6802505aa025c5ce42d587da009416a809717250b561f6802505aa137c31e42d5810e0b545c8408789be021a16ac6af22f62e5c01982d50a362e521f6c0250d620fb45e18c7b0d861b4c48c903121da45ec68a43ed8d62009431780112cca1b0c28583ed16e118be8bd86b10d4e18bc08a86bb0c060e9c7e492f713611aee36186b10da6246481886bb123640dc33290ed0d934ccc67746bb97ca43b46a946a78d6200945cc8c9d0cf61b5448d9037266631b41d390370c6219fc3838c008cff134c4a1867f0b3d1a862fe91b08d37300494d8c868cff09fc245466b89f604bc335467388061de4a2645d38b464ccc3c086990ba519ae3018e73102519965f285a3176d198e1b58eec804b58d48bd80248cb71ee461d40878f02021a321c4d30b3d18f625f86338cf611ac5664435897a4fc21f6c5a3168109ee9b68c3084f312ec4b34241897e0fb20d3c03b06b900c626a81a7048100961238011101645c43ec866b07923d3c2fd8f711e1e10d41d787a710be3db41628f65004a1dc439d8711050e1e2c7728947111209e413d8e630062273c6c88dfc8c5f0a54b3f968e848f00642438611048e3bea1e9c4cb04790b8625f82f2848f006400883af058a1e943d4879f0c22121c31783d3021e091c78c8f1b1e3a393c38887830c660b8476a43d380221ea4317912b2022121c30883d3075e0b143d294b70942204ca0a826b0e1e18ce78c8f151e3a50c4774462f890e184400883af058a1e943d4879f0c5e043c1238f191e363c74727873b0f0648bc76a914d1e2118be1e985dd0bef08bcafe43d380321ea42f290a52362184424383d31dd23c5478e836b2cc25b1215cc31d05710cf6852833d0cc100462fb8fc30021167e81b859e8c3b4db45a54615a6da2c6a2fbc8170021179e93991c90856199229bc53727be03022cfd2e70b3d0cf6852833c8bb7133c9b445cb8f661ec42f287250aa6156c3b645bb8a3a58822cec7670049162636190bf21da346215cc2b70572289217bc38d21590ae61e182b905ed15a60eb8e588acf017411343579efe0d5a1afc1d706bd1566392957082fb12bc0be8fba8a73183c9ef80c30a6f01bc03992e08a6b4db463b44efa11e308a21cc55901010f861f0843907860832276cf350c6d12de141830a83b741fc0ed8108859f56dc1ae4195832a3ee2163cf8b058e0b3cabd42c79db60b1c77843fd84fe545c83443e18ece16721e9c611090e3a020f0d08d100d07462c4857d1c5505461c89084826f137426f8b4c8167134ca3340578e9e1d242dd4011802200ce2698019004645c48bd862f101612a43ec820d05161f2c20194df07f900ae89c8d268023015c0088681005614d42fd86810c1e522c2a994b103c219cc12384870c2214e41e985f7001e1504aab85b51e2257443cb89a880570044340853500221a0430785530cbe522c2fd85612a1a52c40f0912d048e121c3088ee907a617bc789911d0056150447585371e2100460a8801100661ac458f8b5b02f6011636184ec806700cc00881510d6216c436a81d1123618cc43890370c6202cc18e801100ae45ec27787a90f3a556c022808909f24bd4a5d84b70fba09ac8459193022a0a0c9eb835b09ca037c11e8c3a8167423c685403380220544b3d86c30cd21ac42d886d30166246418e8391206213e401994bb218a0454ada92e0816719dc64d8d1f0d8618cc369401180ae02cc008815122f61ac409b86c309c21b4449288d90c862a946268b068167054400880b303a245ec1f084ef869218521f0c7a91e061a0c35041d19e861a0c8bd8246816717bc2f88d451bae328a008d17b0cd2054400886b1016617a409b86c30ad259fc36981b1022a249497088d903a20af61c894ba83a34294b5a8a8d074213bc28341379636179c58e40b380221ac48bd80330cee414403f8b5c802345ec3348151002217a435881d1057a0c748b2808909f20e4486287a30fb21f741c294f525ea4b841068115026e59fc28e80130a8602cc31c85670f8232242b88c92857b45ec02b867f057a18bc2429552857b015c0a8917b00221ac415e80df0bd219a43d4879d0f460f8440987d90fba08341ad85cb21920a0c08a85db282a12147c6967f0ace18f463042bd8cee414415e45cbac4a0d6c86487350506) (ReplayFast.packedGroup 6 0x265c8259401128646f495c87c10ef205fc06f85cf03ea0a0c14081a7094a521c3e780cb2c9a1d5c3d787770c0e0e2a0d3c3a709ea0d7418f832102f2032c17181a683eb123492681f51fb5195e49d827a8b7f005cb18847588ea31222d7c6af018e50ac360866f0da224743f6891b10e21a6c009854b1a16061c61340c78b5e031c361942b193d16be357891b10e250ac624929b1a810a6619182988b5b4abc00b45a58d820a9626f82a486ff338436b8c2c814b1afc08284d7074e0292178c42919b904e68748ce681ff2d04a228b0a80970bc41c8831d09e6135c1178f5f01fe0ae425a837f0272012a237c4d708dd16667ad8f4f0d1e16642d285af0b5a15847a08f331bfa3d9439e808d23f6381a2b6c1bb0cf1152e33795cc887b04b44b943638576211a0cbcc0725363232052d4390492065c05280531f764c32052c12b014a05a216bc12b087907d631c86070d1d004e273911e800b1ac400285bf03ea2f9400995cf22ca2f7426e807f00322f4a0fac2d70dda00140fa870908d612fc28188d3106616fc319867b00260d8c31f916501121f3c28987fb0e0a1d5c3e083950f3e122c78d89231e3a195c3b8873b1e261e342b693d90a951c2626e84e119291c1633d86330a2617a43ab87af0ef24efa1f2c4e107c91bb600990a70b7e001464e85bf000a19ec0fa81fb8d622e246a941f3897a1acc36184e103f61b4417981f306751aee25d84bd18391a7626e86de8cf3023422a82068ccb2c8c8768b688cb72c3c94d8b5e8be334dc49d8c3e8a37301494d8c8a85af429c00940058026429c00282d70b7e2e6428d801115d651b45c8451b800a0b5c00985bf1732573c5cb845309ba1a749df8781172110f6052816c85af004c27c86c3000a571cae782d7002210f428d85ef0046375c57842d78026573cae384f90d86001434e843d0bd60b5c3c085f109c24efc01186108be317a400995c705aa2f8a21ec6af0da6199449288d90b46009c5da44178976443216bc5f1177108062f785a283db0e54ace4005800a0044009820103da16fc2f795cf087a31b463584dd0c7907b610080050022004cae38b1f162e12ecae78b1d19a2415c0f64201800a004435786c3040217bc3698919124a40c446c85bf0d8643b400984f92b9e1aec2708acf2b8a008c6724201800a004cae380110d5e573c1bc86c316ca1384100429989e2446a100cb3f0cf22d92002c01305ae07d4376800509f20e6c04487cf171e17ac0988383004617c414c8c93082e3222002c6ed03ea0b5c00285bf0026249446c891b206e13e404487d90fba080432d81310c06008c2f885e5090e184425f865727e23f7c2f58c928b970e6c09885ca8ddb004c2df82d703ea324422c867b09f2022401187cf1eba321a32fc39b09e208bc26b831d020a41e4178d0db2592026a16bc2d70d5e1384361865e85af1b0c00285bf00260224ae787d90fba0bc448c891b206240dc87686c90403026c16b41fb897a08043828dd510de07ec8444201a03212f438282011ba91b96ae28c1889a3122c62e8f2285e31b0c063c6af13f5001617880c70b7e050c009836309a213e409880230c223c7437689511d02212c002437792361c3443883768cb74ccc3f2437788d60dda088d32d02d605b42e1811089a31b0c34e80c700260e6c2df84f909a2246448d903110e219ec876865b08d61c22268c6c30d5e1b4c2f4813109a11a7617880c700260e6c2df8013063a13e4044931307021f74a6986e50d390bc606385bf00260bc4243470d9236249443888d906ee12fc9f88bff288a31aa384c6c30d5e2e24368891b124a21c446c83bd0cb51b9618e94090c4a1e14135808885e30e6c00c82f0818f004c1cd81310c0605b40b585f127264e4402080c68d432e94313c46122b507d6ae78012809f0e5c81581f5063a013a2e5c60326b50bc609886030b963e7417887b28b9704c430185ca8beb4a6ca228c688be304c4350400789961abc0034097836a139404b45bfab8e004a1abc0df06ad13469d8816b02da04460208110879b16fc2fb415b89921e04a2280f510de21d489b88c711560f32027c4d1020a056c0278dc68ba717ac2f78b42887f1154210443d81e210a635785d2802750ac00943ed81e217d21e1c5fd1b650ace3c394a2834f10f421f84af07820f0c15982b10136069a1bacfc913623a6a051c0a302d902060b4808100750c663e581ad2b51091e23289dc804b009407780f1182d009659d8b0480270c641f682470dc2004c313802522f61ac41ba867b08d610a436182e0885317a464a8ca3059a17c43e087c716461afc30784290c76322c86484d50ec2008a0f9c1f315c9189e009831907da12fc35880250bd245ec12386e508d6140c46b88cd0c4e2a44602462788d6140c07586270d861c14179462799164efc00c87791e461eac3d883010915004e18c83ed178e137c25f86b1004a17a48bd824717ba2e742298dd70d8644849df8bd305e62be4313867700262faa004c44f00110dee272837a8e0b1acc76e45e78bce3692380c78729c51a263c386888df7134c98c430789fa0c1a37cc011005900fe036803e85930c7416444eb89e239aa17ec2fd24c10d5e3f7831d09d60e346d184cf06ad1bce2238d848de30d8c74c449989761262377c4e12a6d082e1058f2e8dd711646c146e99ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x3012096c12d064e0b82096c6b1000a013ca1582c900b2246c438929b025a34fa170c6b1000a013ca1582c900b2246c438929b123240c40638d3f0d52146a164cd6b18a207cc654929f064e352a0cbc67b032d0af648394330c9d0ade27287d7111d0a96b188ca882f3143461a40978d86025a04ec50f12e6048404e84ad00a6128c080825f02f2494a104c2731c91012e1c884f309ae08c418e804a814b1fb42b640598d821222027c04f00b21abc0029635025a00b202cc04f0d5e04b4002804f00b2029433d846b054a082436f93bf0d860d1a152c02d0c0613d419788130fbe0a94098938307361cac7ce811d0bca4ec415b96dd0eca1ebc396872f06350a9635783a505c21b0c640808718e502960169315074a180c31e85eb0dbe1b0c0528ca483eb031419788130f5e1f7c2ac820c832f07d4368412d88d6276a02cc197009e12fc357800500b213ec09682bd0d8219bc368891b206e0a948538154857b204c3e786af0cf641d40118c36825b04b486781f589022492096c05909f6204c25f802d03ea0dfc1cd812d0c0652fcad585cb26721e24a3941f588d6137c281862f0c65016625f86af057a0164360866f0da2246448d9031206e1aa40fa405980b2301a15ec4fd0d5e07cc15e90cf12360ddc43884f5004617d215ec1f30dae31ca0aad333182d04b6044812d02aa10dc12c4197800a013c0cb86af0d8219bc368891b206e58043bc891920621aa427e82bd064e008c00c84ab09ea189426842bd8d5e1b0433786d1124a236480a891920621aa448d8871057a13e4a86839121160b2415594510a1a316a15ec6af0d8219bc368891920621aa448d9037057a521c3e782f70db613ba17bc6af0d8219bc368891b206e58043bc891d106621c488582f70c3a11acb2683a70c06592a17bc4bf0b490af636d8534832f00b41d393150c06065c144c0191e1d065e25f86af08d6065ca43812f04b244b414484df06ea140c9df85cd11a21dd41ce4289985a4a7c688419788d612fc1d2850311a2235c43888cd1522065a13dc4d3051104e61d38abe809f09ec15e804f02860014a15802d0cf617bc36a891b206e1b04193936d027109eea15804f057a001435781430df219bc2f786c10d9e247441987ed123640dc27d827b09ae13dc19388130f9e11bca8084870c22050c37c866f2c9a1d5c9b68d33037615b41038cc101060c3a13dc3270d5e050c37c866f0bde1b04367891b206e21c41b9827a857b0af4027942b0d5e050c141866f0bde1b04367891b206e0de427a80230a1a04e215ec04f285600140a182830d8e1abc33785ef0d821b3c48d9037123240c415e8599003218c215ed11f25c6136c08a8023057a1bb2141c0050059013e027800528560e2ca1582f7009e0014141866f0d5e1b04368891b206e031c1bcc6af06f10bde027800528560bdc1c5c38b0d5e1b0433786d1123640dcb1a8622871758d400b43798d924ccc5c48c6c85ef1abc17b86c10cde1b4448d9037009e50ac31186030d8219bc368891b206e246448386ed0c6204c404481b70bca1f3c2a3865285ef013ca1580050507327c67d86c321f107d69998bf8834f07f40fa404f800a013c14186d9034e1c1c01686af05ed069e02782830db21abc00281a7005a0bde5b2866f17120c9c58f41a7864e001498a81a685c70e3c27c8fa9063a134c98992f50246368c01d93e5201d069e35783a705c61b0433781a70da219fc48d42e38d5e35541bc8c9e8507013c35780050db20a0c26b82e30cde4abc5b28b89098e2c7a171c5ad05071abc17b847505061b04337838f0da2246c43882e317122afc34d42f7805a2c2c7968b5a85070a0c23a42e39a6624ec61d42838d5e1b0433786d1123a20cc3f6891b206e21c448c88bf0c2209ec32b8d331a1606ec74a86eb0fae500495c87c3040e00bc0c087c508361dec14142c997fe4a6c642428381ce0a7a027c0c7009d07d62698289063e13d41dd8231251e0a0c20187cb03e90a0e0d6819902f214b20fec4d309ea0eec118928f051607d60659486834f309c0098c00818f13d4011404f8d5e001406381a709ae013c0fa86c10cde1b4448c891d20621fb432f8b5b09ee135c58f92e3022a0b245988461224e152a0fac0050cbe005a027c04f05ee005c08a86c10cde1b4448c891b206240dc971950d0c29069e06386af000a07f40d386c10cde1b4448d887103ea1abc33786c10da2246c438891920620a0c08a812d25c61a6a141c38f297507f606384cf071a368c32687ef084602220d3d315002d031e00281a7018e07f414192af08ca2d6a141c4f5088a0a0c35786c10cde1b4448d903708920e2a141c3a30e1507f617184651a81031e0d380c72856189c5d2846516b61abc360866f0da2247c47b891b206e21c413d929b132e2cac8de92b928021fcc0fe85cf0ef2163c69e86070c59031e00285bf018d069e3578005034e0a0c33c92af169e004c2378b1e8ddb1b0433786d1123640dc31880130a1a342a33cc0171a8219e4b1a8c9e8cf319ec35780448b5f2b9c48d428385061abc224800505c619bc36086d1123640dc1c5c61500261872171c0170507041461441a78d5e00142d785bf0d8219bc368891b10e2069ca1581f596164a6c5ad41a78b5e58c435786c10cde1b4448e8833123640dc438865718620e9c81b88710d8e) (q (ReplayFast.packedGroup 6 0x159a1e7c7c70ff6255c4ac8907206e57aa186c3b30982234418688bb2bc50dbe9c2819f079d0cb635c96051c720cb43ba43398f0203d419c9332861b233c46888c7206e2002163c0ad042a0f4214ec29d06de1cec16d416183a20b1a089c0770bc9038e26c84b480d31e7c089401b875a006c0ae8161074e0eac1cd9161061a038c21787a5091201a2217c48905a50c361d5848509ea12441d5848509ea0e9c1cd80e3003645840ae84a72392204a0e8c30d03a20382186c5770b061614717430186021232163c7e71c75059e8a6830c8037006c1d383ab073610bc16387a70f4a4a9c071848108c63e440b382731a090b1e301842f07360eac1d380e309120b1c92192f2891349cc5d685e48903350c1338488885f120427a842f09231e94408442f8c06120427a844507360eac1d3801b10261f3c217842d091a038c2448491094e4534955821f0cd202c46b684c78f8e256a248c0bb01420564b6e85e481c732d40718cd6891333b46a68d130482350a071c78101c512061d5848484ef07bc246401b8756006c24284f504ed006e1d3862b0ef20eac1cd879b268e038c163801b04ed038e6678cc301c632f223ac103291d116e557820c88b302b4113444f81764f9a221c21d017203421e0c39b1401048e09193b083270f040c9925287d33e8c9b88fd8871b02ec1c6423990e20fa411c426788be099a21bc1b50de504be0e680ad025d10ce1398cc68847048405c819104390c5e135831686ff113c004837e8807257403f40e988e603a21fec12b00410f3e0e9821c85db0eec1764165822a05921e1c131074b17f43cc41cda836446425581c7039a051401d930c825f446409781c7039a00ec0b2439d8d6e110a1cbc3212a150e36346822686ff233c4b3437d81420082074c3bb01d10b5e06f9350834317f416b40958b16017c15d8094832306440d0802084eb09ac13a431f863e4c321bcc68707850dde97d84910ddd0dd667e80f518950d5e229837a84cf11a4661426584ca099c46342e18f020b84999433f88d21402170d46912d9028e09580a285a30b44227909485a32e9c22d8bcc840b081479d8624854b137c15242bd89964182152c44f09fd05ce0b9822d10560632102cebf040a1de42228e38840b09fc83483fd1e9638a20f3c3cf118d012e322942b17d22fcc0f38afd01522f5c10286b50e3e1f1c847946d174215c44b78bbd17c221dc0258a19171908165f48bf303ce2bf40548bd708be12e45e584df09fe234481b94ac83cf079c10286b52a1a2fa45d0871f05c62f5a102c1e707362fa45de84bb0d6a1b5c9998da3171a25c446c8cd117c213c421e8ba10e3e0ef45eb84451c02135427583bb0556462406582870ece0c220f3cbe91796137c0f38205177a0e9c35a82bd17d22f840ba82a5059a1f1c5eb42bd97d20af45c695c1034e2f5a15ecbe90a221c1c0bf849717ad079e5f48bcb174208145de83a70d6a1c7c5eb81e7054b2fa425f8be119a2234433f87071719079e35a8be917421c7c5eb8707171a2fa41d384df0c06031425e8f071e0214142e688d110e2079a102cbe9179607ee26f86b5222107ce065881283cf1adc15a41798c0204bc0b54171807605a2096cf031e0a15f477e40e19fe6401c2bf8e3c814b05c429440978f820e2202dc22f09ae193202cc4331fdd00be027812d012e1b1c002802f00b6016433786c114d22464492903111b20c9c0704059812e0c9c04b9461009e04b43638005005e016c15e81e70cde1b0404b86b100b2246448d903110e219940bc80a508f639e20bccc3f192a4e8c95c858906ae33c2070c66f03f60af480b9015192900be0179461012d00be0a18097009e0014070817903e611640dd86b100b2247441987ed1232241c45f866f0d820814103802f0dd61f5c329964d08361f1415241f3809e04b435880e1000a025c0bc86c1032e354a0bccc51064e07ca070d6310d620014027812d01c2016448e88330fda246c81b88711232241c45f866f0d82050c0f382bd02f22e2460284cb237a200c3eb8459030a1f1420d86532c9a081c152c74700d615d4168928082f30af43588c95002634641cb88171d9103866af867b17120a9204bc04f012e0384002802d025a1b041bc850d0d3a34da070c0e108920b82052c66f171201645918c63014a2472070c04f012e04b400286c700b61ac402c891b10e2196c3588059123a20cc3f6891b206e21c448c88bf0cde1b040bc943f1a6e2a3c0dd84590fae3a54a0092b906fa081c20d964d030206140708085057655d217bc7d71eb9025eb1a8096857b06ec0db8c9483f707ec64e4097812e001402782f705920af42208378857b1b0427086de812f04b402780050d62025c3378059123621c428d8b890be1025e6af8c511952025c6a5412d825a518415e4031a302143c81081d904be00c428a430f8d62580215ec375067e013c0028377005a0de41bf83790cde1b0404487cf061e065c2838693057a233a1c5c8cd14d10dfe360850d0dbe137c68743798a1a34fa1bbc33f013a04b21bac33f089204b219fc12d28c20b82187c46508d634fa17bcca9067e352a170c04f000a50ac17086b100b2246481882c90a1a1aa469f42e19ad6053e0a78ca88593143464541f39ad607cc654412d809e0014a1582c9025a311c0bc86b100b2246481886a9064e) (ReplayFast.packedGroup 6 0x8061a28c40837f1b0c30184bf09be0064011880b09ea52fcad587890f621eac1d587490a3614143f1876d0cd2233c3dd903104a604548ef85e30bca170c2ab8595032218d2040c4df005a021c63983a7285e301c301801900461ec425584f50ef20814b8d404f89be013c5cf86c30102065c5c54081805a021c3838bba800f000c0598133013e327c0df81ef09ce1b0c56086af005a180ca108c490dae001c67d903104c60e9c1298251034a124c08a81b101760d3432c83ef02d211cc85b803b0aae02020dfc04f17cd04ce001802d0166027c6548d6b15b21b0c273813303de06fc1ac8c51097a047c818826304a606943348677022a35c430180190046202c2f191ab09ea431c2c941bfa84204ce0178bf08067021c5fc4003800600cc00286b1097e02cc27386c3023e40c41299017022a06c40d286830c1e45f43ec8cdf0bd2477c09987cb0c6d00ce00286b1000602cc10081bf00660634178868305e6049418786d70cee33da187c67718890bce00c834885e3004458586d7168106fe00286b10d06139c0f78ab9188e06fc1318677024a3592131c4cb0d864f5c19d86d1213202920dfc6c300222dc42cb8cf8831b17bc2854003813e02cc0df8201000600cc0c6425d89a612fc48d89251c82167a11dc8d111ae265cb27418d810e001434184bf09be2fe41988b1707ba31acb318cd11b3e38e446b85cd119a1b5433b812518dd000e002809f016606fc0d2868304021ac426f875103de28b460283dd192a114c71c8e830eea1de43e080df0c72000c63884d30df20e9c23a82b306ba151419083171f75000e25f8cd111a221c48de803509be114c74187c31c721c6446788bf115e08a418a832d0efa03941da818d053e21641b6800308121f5420d4201a84200120dfc09f193a0014a108c010dae00cc63641bd862a4d120ced465202d05c60178be682ab07bc01741258c1e154c2fe80bb0b6e15042dd85c3024a1782059c0b30db20552059c0b3004a027c63b86c314d60c9c0f78d0b09c21ac425f811f2062405c129806102e234443368a77273606fc179891b1a1211142348871196e14a405c836f184505c603084bf14d607bcadc8d0919a2114c0de88d1059a21c43e085291ba6308a0aac02519b6055461186d71a1d055601283270a22009466d809f18ee445c68740b3804a027c63b83271696055466d86f902e2342c0598c230d6629dc48c90312736342423b826282e300945a5815519b61be4336809f18ee1b0c19384e107b6308c26b86b10d4e0cec222845308d206c435f819f1a1232dc12484f50326204c1c987df05620f820aac025013e31dc36182011a1d02ce9b1832680f70eec26a819d26a2074c2214025a856027c193807b0d8608ec27084bf023e40c480b82530362045405986690cda19dca1081a5004a0bc40aa83a704ba0d3405d8171088a2c54616425d8cee12fc358832703de097453a8d17295202920b8c3a707de06941a680bb0c0e19642f3817085e30694239834d07ba34a20aac3270d8612fc270811f2062405c1298535032e309460b84532c91009619386c3097e138408f9031202e094c0d281b103de1be401682211b2611fc1d7852d021e009472640b3897e1b0c270811f2062405c12986b104560c9c0f786d10d4e246c222846910e240dc24f80a5061e1de4a108c0d034a02cc0aa8c2a8477027c193807b0d8608ec334866d0cee133c68f81a50ea234841788c270dae001c66e90310df2196430380bb074e0fc423981d706990fc668a8da509ca094412981b1022a05c621c817085e3153c1f88b4f0df2037c2f782f0847729c404f832700f61b0c35881ef0da2246c43890372842309c265904b0f8208ec2698b011a2a139419d80a527ad08ee66e86d71a4101ee63d807b17f608ec3368c8118fe1b5c0198c6684771ac411d8a770daa32042f48c7f05aa17ac63e423b84761284011407b8d6213540ce86bf07e208ec53b8c810d06183c03d85f2847712fc48d8925206e2364b5b8cd10f822c0463c40a580c2029411d453583de14b603084bf1856346453c8cd1037a2344438852885db09fc176407b8c1e1d44117854f0d7e0fc45198011139e1aac2a0807a899f19b46914327a8560c9a23dc47b29e50c9e04f8327000a00bc5e48b93178e133c357969e8a371ac4b4f44cf8c7e133a288d3631a150c9e5e1804f1a41027ea158511013e0c9c68545158dfa4c92288d635064e027c28a85110db22d6a288c5150db20c9c28a85110b921be404f8c310d6629dc48d887106e634fa28ac515064e027ca158b5a8a2b0c9c04f942b19ce4dac69f4511864e027c287c02f28562f3a277c7d12096306226dd02109f6524480d9486892719b424944d18d92354a04fd635013d133e33d866d179112d626f8cba88470eacb0e40af815e05ba0e7c4f307764eb423981cf24e2143c2114197897a1acc1ce90b30b9a436204fc09f064e1ac425f84b519b61be453b892511b233446849047013e0c9c35884b519b61be43608197177d12d604f83271696129ea368d0e85071b5c5af409f894e0c9c27e81eb003a233c46b8907119a027c27d86ff2302204c01681b10f9e1b0433695b314ed027e19384fd03d6007446b88cd013e0a0a240c4810df110be358842e894f1be4244c4df09031ac436084bf085f19b486843d18d06))) (q (ReplayFast.packedGroup 6 0x4efc818844503390156139846305bd00ce05a81930d66098c01980ff062d00ce0198115016a064c131813f02221b0c08786b3009e21bc43888792062246c4b88253049e1b4436984e509ce06c42f484d122f602fc24984cf022e068c02a40ffa72a03fa131c193016a00cc08a804f0262098c361830f069a337443e92fc84c7064c05a813f022108266a082051a65079e286802c832704fc05a8c010d86306c62385a30bd20eba05ac193016a1b0c019811509c209f41294193827e064c05a8033022a013c0f38c7118d22c5c0778a190bde407a0f3c13f016a064c08786b30066013c131887111a2082408a81e684c74e5432341e784c636ac0f39677072a553419341e78af21acc0f3891b0da61b04016893122f62c72131cb1b191617bc4984209881e126c05941e78d664b1a0c9c0b5097a00cc08a81930d8640d20c9c13f016a00cc09883eb009e31a464596f3016502fe0e48192816b02d43618033022a13841299031119e013c55286e4816b04fc02783e0806704fc027803303ce098c35980b518da2d0467c8ce70d8617bc18140b5827e00cc0f38263021e013c17986c3050603b49d08e430b6217bcb688d3f017e02d4665828f04110a0e36b8b7084c7079c09f80331616306c600810f188e1abc2f7818d01e239546138e630f521e742fd83832c4a0b946da41e7827e00cc02781e70d6612f413183db056e0ad443888d1123600741968c7118d2319c2f7857905061b4a196c6b307b604fc027904908be0fc2141cc6b0d82573c016426383ce1acc019804f04c61b0c1418b45167a088c36985e90ba646c419642838066098c27086c303ce1acc027828304461b4c36885e90cd2477c08e84bd0d660fb4282432d94ee005a131c1e7027e00cc19641e7827e00cc027810f04c60d2c1da84bb221a079a1dacc190d0a30721a5cc05056e17bc7318e4d0f523952131c13f0066013c57f8dd7160d00ce09f804f0066098c36186030d620c3c67c8ce70a1a4db467d896f05aa23341a58cf6861f04fc3618603075e1ac4027830f12361b4436b8d3f0a1a19dc6b582d51ac90ebe0278c311836311c2d1850d0bd6312416a8c44869b40dc187936d19cd0c3e4389037288a4db469f4263806604fc187411185e631b2019c1ef022200cc1d783b508125bcc6eb84bd0d661384361804f149e0d341a484ef04c61b4c80987f50ee9102627095c101650ed6270804f076a180c20495c119d110268ef811d0d661b0c25a840f0cd20fb615e88d0875f00cc088804f075e0ed40fd83ec876b375c05943af809e079e6eb8c348067044409f804f0066079c1f883b50dae319a0f3c13f022200cc25e8229075e013c63f8c8b18e21b8418a840f14b6233c468903703ce200a019cc0500662fea1ffc5430c690d3648c891b206221c41a6901687e32ff463486d7191504461cd860302210f863588bfd0f8e14342b883e087db375c60c43e1980e56e45ff43b589be57021d7c6b30d5e3012092c68302490bee3618efe8447138429e413fa85613ecb1a8231009e204c3e7813f2c221afc0cf802d208e40848c09377270a0f8c80d86c1297e04d40d8804d228e0c6c31c860b0d4a19a432781e31216177c48e85e9076904fe27d8813009e1364810813f09f64ea427d82312302411c0e383ae80ab1a342a080b507c201542de82fb04450f862a08639256201521dac6b10d990ebead5961b1c210c0e18186d2867733e4afc8d2085ef0c54114815a85e319b422682f6843306941c640a5a06222bca3588c6809f086402783c90b4e027c05286b1000e009453b891b124a21c446c840f0eaa5644017404f8792169c04f80a50d62001c0128a771236249481b88d905e21f0402790eb18d9013e05283c90b4e027c0038a77004a246445f802f034a133423e86dd07fe31ac1d887d70a3e013c62b40a58792169c003866d01490866a10802e814b1ac401794210792169c00386c10da2249446c891b206e21c401284e70676246410c802f03de0ebc20780a50f92311a1d7c4e7079200bc0f780a521d6306a052c4cb014908661e485a7000e19b435883c9005e11f426685a7004a139c0d2833b03620ebc10c8443015a028425484af0962403c7128518875f0f242d380070d821b4448d9037004a139c394802f099a4d8c0f783af16021f043e88b031306098a1d7c4e70676070439483af131e098a1d7c4e706761ca40e08b0886fb19b41a2436da8c230021a4c96512de40c443b834886b321c4052434d89c21b0c052811e86930944052d0310456094c13280a4862f306c18b8b40851b11fc26a83bb13860a3474b952700410866113821d0cd2086203dc47300f50d1636186d1123608ac265849f04c50cb658b83278dae2c8a18bc37319f10c3e6368c0105e71b5c64e42f1a0961f445fc42b787da3e9c63842998bde10a2146c235053103fe07f8b70805f0f242d3802e835b06b414696da84df01c4060402fa85600ba102d39b038240c448c92cb14ee1a4c36582b6805f02cc0038489005d080626f8564805f02cc017809f1732001c27386b10cda0cec0e080c717b106fe336851a80271ac40094007a856001a0cbc0a504a104ce056837c810309bc112404f899a11ea003c003005a02cc04f8133000e013c0409421037e180c1d384df0032008c3d884f50ef2080436184df032d) (q (ReplayFast.packedGroup 6 0x1434adc8d66812b375c68f4045804e1b6401383a7004603f43598045031a02cc6448c9b000e137c12e8a76808b008c01383c9008a40848c090470502071c0938121028a1214334805d08b1011664d828918f9008e013931500461b640134025923640dc012906f190d009649288d9022e43ac05940238cee03f4359802703de0e9c0e38023008a0f240038025050603f411f891d1066246c3608677004e190c222847f0402324462f87d72a810116011867701fa1acc0f78045034602540598d3309c60d1204ac6b30d860442022c677038e008c07e8095190e41bc4b788cd10da011204ac0fd0cee02546428c8b0476313204ac677022e1b542f586e10509008e27a80230cee071c07e8143012a19dc07e86b303de1b0c368891b10e207d4059828389ce0d120fac4f5004e0e9c07e86b3028e037c30181f4834703f435986770d861b4449288d903de12f46ea84e108be0d1204ac095190e1434adc8c9e812b02542f581a2812b12f433b86b3045207bc36a891b123e2494438903711ee236480c823d006a045c0598a171916137c14180e72802412c28185cf0b8e56e43f98c8d012a1b0430688fe838f009c1d380fd031a40848c081270242071c0a2803b015a05bc2f481170da903f601383a701fa0a4601b96568513137c142caa520ae4db20d0c45f2cd903f601383a7050a181c05d816f0d621b6408180fd03420a4415a812f074a04541448c01184e312427388e28513045414486c309c2094c818811e8513009c603850d17fa196400c8bad17ee1ec41aa8ddc850b009c1d386d92c6a1ac414282d5188a300c38f828918650a1660282850a36311a16ac0270c060e9c2f58f00859311fc0c886fa850302e41d381392042460427d9047024e04840e38145294e00ec14083871cce0c2a15bc4b926350ad630183a7063a04c49c1810b09e24d6a14cc22307f90a4630b85ba8343113c0d0803a82e300140b8428f89920ce2141c4df067d09f62fd82d4837b138c0de41d18cd2074213ac6f504e901eea17807a835b1f2c0d641cf9816073a131c6b10095089e0598d12800f0f24003402587920092111c0fd063d085e35f83ca823f12fc08f41d7895e085a0c9c4070de1063609c809e82f717bc9cf8372804f50ac013413f82de4c848474117a102246a088c83120dd025604a858e816b118cb4b408787322402040c1cb03ae0f1a019c0b9070e042c0408226804f04fc0278027010e33e46368ce70d5e1b0c0198b410bde16bc3694033804e021c01980b50cda19dc67d814f19ed02d6013804f010e339c9b6896f119a04fc63686c319f21abc36840878066021c05a81170d86064c357817b01e217bc369891b11f619b4088802c82f7013c0198027010e02d4334819f0d7e05ec336818d0059064e05a86690066067c35f8087004e013c3368677005a35940c6c60f079645aa08bc087004e04fc64e8117163d04469728533079a174205ac0b50222045e0788298822302d43578087004e04fc58f86c30da2246c81b8622816b013c09f80270089021e0138033009e021c0cf914b0202044405a8492810f00cc0cf914b0202021c088c14f0ba9021e027813f004e0114358808721e501163588c9d008a34fa05ac6070176067c122914b0d1a0e3425084a5043e074c24283ab0ed610442de914d279a4e0c85240878d821b0c64f4027809e021c05a8111032602d436180870d5e009c08b802d031a088c36985ef0ba615a459f418d89721abc27086c3088e16ac131411789721abc08b40278d5e064c05a86c3010e013c59e85ef031a1b4cb3f80b31232249408a903111b2405ca0e81b1195e09f401680272b9e339213ec087009e02d41028ce508f20aac148943684c71abc27086c3088e15e437788cf11ae06c481888cd04a61b4c08a85e91b66174a0c9c0b5010e00cc6eb8192849f02e41b74193809e12fc27086c3023e40c40cf914b202e06c41318ceb040a19b467286a7017e111412f80a106dd04466eb8ce8816b021c09f804f18e231a435780b50a1a1f1c016857122f631aa05ac087027e31c4357804f18d202d463981110f8e125c637857102fe02ec343907718d5053e0cf92e504c6452c2a080fb0a39044609f8087009e31a40198c710d5e19dc83a87cf2c1e204a05ac087027e31c4357804f18d219b41789075022231aa043c13f009e02d40c9814f010e1b0c20b824f1d8a1902127c5a30bd217ac16a8b5c810f053c0c986af016a00cc09f804f049e0a0c357845f010e1f1c58c82cd2b9e09f2141c0f10bde126c46888d711f6233436986990ba214cc972427da8da2c72131c19f0d06183c122914b0442087c25180fb01420b1a0c9c0b5006604fc027819309c2374c3e08962829f02d40a7803283271ac46458dd30f8256e42b88c94829f067c34192e52296013407d85d50a3a0d9a05ac033027e067c0a781932296037c13186c30169098e0278c8d068e117c0cec4992665064e0a7819d0d5e064a07fc6c101fd064e25d8192816b138499980b512de19a41c5419d829e04fc027819d0a1a093ea368b1a833b053c019819f048a452c25084a501be143417093830165053e09f804f033a053a0d1c6e10d6201fc645419d827e013c16484bb0d62064a08bc66d022d064e336915e822f138417d41118f9e51d207fc66d1dfd02d6999878112ca) (ReplayFast.packedGroup 6 0x1f5cb0c40b580062dfc5b680a78f8e1ad416640558f8e000c053805b005e42d405a809f08be045c66b80551ae6000c02d802f208e32ac27090590ef21a3404485fb2ab6032c3b2810d2709045e3c080f1033902d600184c51a0a117c35a94d11005029e001805b098a2dfc3e386b50006200c4b888d9005e429c0098b272b8a2d2202dc003005e016c6ab90b519fa35b400187c7266a259445f904d0839016e00187c716ea00bc02d8cfd013e333c2318273014e35b202ac67100aa02d4450895e814f131435a87812aee12740f0409f89f20e54155847905d657941c087df0646029c395405b805e18fc02d402fa6c600bc04f811726f2342c5a590b5094e336a08bd363013e36e404f9379005e045c08d90b5097e53b4645936b18d1046e08b809f26f200bc69f9379216a4dac6734117813e4de40178b5b16be027c9bc802f216a2cf49c382e0813f00bc04f9461044d027ea308003013e00bc5b185c919da4dac6a640a9800602a204fd363005e51840018d43000612fc5b194ed191d00be0178db9013d031e12c907f01671284a5b409f8006027c9b18d25016653342058d2e8167411c017409f813e00bc0019181036213f41e490472b9613ec26f84c512ce233c45f88130f9e243c2058d60813f000c01783c9208e4604a158d570362572c27183b30fae10644609037211e1a5435a90b50675013e46188d312cd00be0ff8003005e54cc027807f0d6a32aa027c02f009e1b1400184c50e3e448435a8d2e809f000c0178b57216a4e145a480df05c22dfa017c2ad26c600ba012c003004900be00187c71a4a2dd485a8cfd062a55dc6b6402789be4ffc3ad4025886633d2011c4a120fd004e26b90b1072213c415c80fe802308d40a040058bee00b2001c11b000a013c01784d30006004400984f7013d004e00285a7023602cc00984df000a013c01780030901004e3588013023602cc002804f285600bc00186f90d8219b40118729193a05ec1b64023963e08145b24013818e001601186b1004a009c08d8013013e05540028bd315e200b4a3686c1176605ec27b84d71709009e08d942b004e009608d8013028e027a009c0230236009400981551729004e08b8013023e0014016411f89c21b0c08d942b023e07ac217411f89c21b0c18e839103864c4a08bc0250236143a013c155179d004e08d80b3022e046c0598027004a1be40c1801315e1045e0aa811e804f009408d942b190e2f3c0b8903112322a42012c11b004e1be43608117072252ec08a8189024e1ac40128b1b17fa05ec6454127822e009c008805b845e135c093805a8313045c01383912976045418e92f50df21b04008811b28562d6c3588c87041219b453b93d71236123c81b88050ef202fc0c48c3102f634fa0c4c4d7072641e20c1c11b0311045e08d80b3004e1be408b81830313137c1ef818b1915060e013811b01661be408b81bf1635045e08d942b16b61ac408b8c8682e3046ca158b5b217e321a0a3d50d004d04fe1cb813c800b001400880268237008c08d412789f203fc0eb80888237046c013800503cd047e027802717662f4c5ca8ef515e1046e00881e6822f19b4394401380262c6a088c06f03c903fe1c8908a81fb45849558242812b14749b3802080c30e6c30183c1026217941d28968804b1ac43369652804750ac0018155005e008c5e7850d02e1008e001802f004600140aa806117aa00941028bcc804b00940018061005e055401186c3000a2f5413184e10cda4f5c353811527260c1a030cdd700450096001802f004600140aa83d500060554131802309c200bc030802517a5018601184e1000600bc361815500c202cc0fd8bb30c060e9c33682050d4e2f3418380c5065e1a2422d406180060554131802309c2009625c80fe8047000cb1a8155005e2e54002850d173d001e110822501420172001c0270006001c1c783c28033007c1644007800602ec07e8027004602cc00c84e7000e0e8c1d2811500c1001e01180b30032139c07e86b303de00941be8006804b006401180b3004a0e9c013402589ce000c2fe80fd004e063405d81ef008a009404a827d041102566bd845304fa34e2030c6c30d66094c14a887d0bd221c4a8f816e804b1acc1be4019804e1b6401383a7000617f40138023031a03f43598045004a321c003801914ee246c7e589971939009605986b3004e12f426f80250a06235c4668a77000e09f4646402588a6317432c8c8480470094001802309ce009c1d380030bfa03f436180bb0d6602548374045818a0e5c3d787650279008e2fe802701fa02ec359802302220e8c09f40238d8603f426186b30286138422f80230dde01143ba8115019e06c40308a5b06f2046c0c4818314fa0d8a088c1250a1a348a04ac96512de40c443b825312f6051a012c0270db2000c0129635024a0252012d63501fa0f24359802514ed02566408289193d011626186b301fd000e01393150005008e36184e10341000e01386d9008a1b0c07e80230d6607bc08880950166139c08b863f0006380c69e84cb0caa1bbc08f812186b2234204ac0fd0046011401386d902220e9c36182290986025427381211bae41bc6a8896512e20ecc341860f20620cf4465825306ca0da47cf41219bae14346b3411183de0444adc81178166139c35983450cda001c6a341119bae)))) (q (q (ReplayFast.packedGroup 6 0xa4983404f88d60d5201dc201034207ec0ff401989ea204c3ef87db0419001e02b8007074e0a4400c9315018900661d380370076180c06c816d0146006414c403b8c0605c426983a7052204bc01b800700ae013c111816d02de04c409581030076064480e821d07f6072486490b7039604e40ca8e0b0e96158c4b0857b1c31072e16f81830386547419d4171809e0862096cf651e4637f479982d90b02070a04dc457067100de05d80b90142088c02b8037000e0184062820309a6013c056901d07f6432430183a7039a04cc05f83ef0c2608441f9912b237e04b40fa830f064e0b7c1ab833a800f013c1118007009e088c0ea851d015a0f4202bc04f0746176a027d42b056a0e9c148809b018a11cc222812f08fe04e411982550396180c85b83c903de013c181817106de1b14090404f86ee013c191819d063e0a6c6cf8e390b9a3e62027c37709a61f5c0278363060e257414d839f07d23e846e78f990dee1de40d2868d1012015c2e687c106820d0c732404f86f607040d08421097e013a12ac19305e60ce418b84e303821b143eb8421118a220c12a8115074908ce11981cb0ffd08ce167810303960ad430183a70522026c062847f08e642dc111812b053206441a982332256177c35296cf042617ca167c82303970ad41d38291013603141118133041e0fba0bec19305360ce209cc23b03ae085c10483570409026e04d81d5041e072c01d88228137026c1118683043e04e42ae805c82731a0c970409b844602ec05080ad017204cc8d9821b0ea2185c9b2817d0cc2006c25183c50ab604e404d82cf0f5d04e60af8617015a02849b2817d094604e41ae40078d06001a163c20f058d0e7e0018399897e4c121c8c46904490e3e113819306b239a41b14003800654ca133c00304cd006e001801a8097000c025437580060dd2150c00305410e2e001914e870f000cb0943858006572a0bac00302e90e060018e0086fb000ca704379800652121bbc00329990dce00190a086df000c6b1436d80062e821b4c00316d90d9e0018b5686cb000c67143638006320a1acc00317950d560018b74869f000c56f434d80062dfa1a5c0031a390d1e0018c42868b000c69d433f8006358219dc0031ab90ce60018d56865b000c6834327800635d2192c00319590c8e0018c54863f000c6bb4317800635ba187c003194d0c360018c08860f000c65543038006326217dc003191d0bce0018ca085e3000c59342eb80062fa2172c0031ad90b7e0018d6885ab000c67642c98006353215cc00316c50ade0018bd6855b000c6a742958006350a146c00317190a260018bee850b000c5a44283800633d2140c00318e9098e0018d0484bb000c67e423f80062eba11dc00319b108d60018cc2844b000c65a421780063192104c003198d08160018cce8403000c61041ff8006312a0fac003189d07ae0018c5283cf000c61c41e580062c4a0ebc003182907460018cd6838f000c59c41c3800633520dfc00315f9068e0018d2e8343000c617419d800634c20c9c0031a4906360018d728317000c5bd4189800635220c1c0031a5505ee0018d0082a704640a941718006310c0b88c4102f630ec25f8db9102a2ffcaa392bb170d05ee0018c430bfe206c001906d188505c60018dbd1885058635e9055028d02be1cf80ae82b71cac1c2413fac760dca06cc3a109a611fcaea80d9076e1d8c1df809a818b000c0228d25189604fc0628cfd062a328427382291a86056c6b640c5800632846a18d6f018a355c975904c818b000c6a187c720de25ac419800309ea204c3ed87df0f9e006c0628603041a1ebc344875701d21fe209fc045214e000c00d8d25025e000cb1b8d571a86312c261822919fa0c54a8341398172057cad64045808a45b4b1a813907d6000c22f8c090f8e13844ae86f68273000c61c86d71a9901160b080450006117c8b68c551a0e41bc4b888d90caa32b409c82811a620adc66c404582c201148b696350006117c837897111b2195435c8c7502e2000c00d8603027d05c600194e100fd04fe00184f5017e05c464182b7018a3194344813e82e30c7497a8123004202b40aa4045800645b46108003008a04e482394cd080501160018c090c06000c00d895d211e259445f904d188613d440980450f9e313c338907482c3000c0b0916d1a9d0586001816122da006c6768171191e04e482390210502089c69d8115198612140c941718d8a13840f7812101d2180c0b8412189c21ae425e86550dde04844674171870e042c06f81152572462ca3c4155874e05520b0c003019a30e20aac03b02dd02ce017802d275602cc9d44147828e00bc0168dd3270a38b49724147805e00b4343819f0c1e085c8b5412780063e9208fc4f901120e04192826a81c305840e8811f01c215ec7fb411f8b0e0d3a08dc00319fa585c6a141138006580a074c00304ce350c2318cce816b000c5b1845f16e9029e85281132179021e00182271a5e029c68e405b851a03a2017d461055a00ba02ac4dd00b500be02a8087005e429c9b180031a76323c0e086c50fae350cae58376810f000c02a802f010e350c001805516c651dc009802e80ab4d8c02a405b898a140408f86f680ab1f1c001805b00aa572c05a802f216a429c00184c529c2046c08b86f70a02358408fc6950619046e0018cf518ea) (q (ReplayFast.packedGroup 6 0x2cd40e3829b0eba064413882da826f02f440b800905e2079415c802f06aa138425e850311a221c41a69445050a134c0a8412f89c212f428188cf20621b143548120817b205c00482f106aa1384ae081e48013429ca15835506ce137c05e82850012079425e802f09fe2344438802f06aa570474191bd05721f040bf816c817b50ac017835503ca429c1b384df017a0d32004d42b03ca00240df835506d21374843812f0571002627d81e528560f8c1aa802f00120a1485380d9826e0d9a004d0a70dfe005c8108115230206c41b4835506ce002446781c8801322fc004930b038e036415c41c986aa10d41b44057861a0b1402b81ff088a12fc298832303de4b0a02bc05703ce07fc233830d1df6119c05481e509c20e9c02d810f839207aa02bc1ff08ce0b1418681ef0792043c129825503ca02346f48057019205fc12b85312af245ec19142579d7a06dc19186811d39095612983c903fe119c00d8efa84a70f24162827684a30dd4172424f899610342804249897e132412e412f81520d541b484dd037e114425f824905e206d42988dd5005a233c46888d3206221c481b87ed21da1a441a69333009e4c1414287c10ef2518413e81e5031646f4097817f28b6071a124c0a906aa0da426e81bf08a212fc8c090210362045428088d110e251840f28e39257246f4741877901be00d40c087c50f8609241b3837f038e55ac142877d01ca0a7c9b9424981be51846d780f1050908e68c08075204108ce0878295097a079a087c4b9098607fa012c025068903be0a1810f1c9e03bc0788262842307bc11b81870655080e08a92f71519036e06d861a81db08a425c80ed047108067bc872683fb1f1c78b86291e3d045e0fe81170a0e2344438945703d507f61f5805a83bf0d540edc1ff05ca075626580a9281e551414a41cd81420b1a0e1c51522f1066e94f836c832f08940eb86d703a103d607a8143028e065c14a819b03cd065e0a1814701ea065c0cd81d704e60cd445388d1115222f40a1814701ea065c0cd81d704e613043e3932e83371adc82441978286051c0ff86b7032e572445641978652046c19a40f5828600ba078c0f1069a03d40f240f181e203b40f541278e864712084c30b062210b4a0a40678ec61672028c2890312117416f403d83361afc30782a3007a17742eb86e8807b066c30786bf07ce0a8c2e182312b421bfc01e85d909f6204c135825904ae16cc0d483fe807b183c01e86610cd2199c0cd84490d7e065c1f382a30b8608c4ad086ff009600640a1812704d6096408a813b00a6141c46a885300a204249b284a30492037c899814d0d12023404781c280a31f3c2a18f93063500f60cd860f0d7e0f9c15185c30462568402886ff03be014c03384fb102609ac2d98f350079066ea15819700a21bfc85393af0336079c15b8227068a0a5426584df08a213fc0e5c8d110e2442c164419b8dfe4ebc853819b051a0bac35c837700fd066e94f93af214e07fc1bb840281df03bc078805a832f58d41a6805105721bfc0df819706aa117426286b5211e25c446c90a712ce0d9a0cbc44903ca1bfc0df80510572061c9d783690766112c8d6413784820d32028c05122f61bfca15866b032e02a40df8369050a0d34762901480a345ec37f950d2a0258d4a4385f928561f3c3ec87dd032e02a400c820d026e06fc14584bf0f961c040c5867d0a261d5c3ae8739038e0144433819a839312ec236419b841a0e8425b4197832e58d41aa4197832e049eb1a8355204213ec0ed90a72872049a0cbc1ff01520a5437f929f05d506562388ec28323134cac790b30f8219ca0bac2d122ba2f3a0b9c1730a56252c4f541738a5605cc2bd85631c6d05ce717856f1fd905c61be819309ce0bca0b6c1fd2db609ea09cc7c7009f12fc1de86ef009e2342097c67d077104ae27095c081e751e4aa386c5032d02d613686bd0596066c28b405b80b62fe427d80790401016e100881500b62e0c95d820080b7080440a820100b64d0460f405b849650ac5fc90831835016685382fa80af3a846f4926b279500461188010809f1a44977403188d200640178c0b09e20e6c22280312b9e027c022823b0246085c1dd82e30d8a3a5c11281912c0a40c41298251022a06c4989927f094a12cc9838fee8063006401784450cbe016c127826680330064025402f803200bc09582ea805f04bc2038019088a00c402b83c9015200bc11484bd08d21ae41c5809f06ce137c0278285062a5814207958f118e23443e18871257246f4079817280af04bc01880b504ce051c04f805700b20cc422f82c8805f0f74054802d005e0792018c12f208e04bcadc812f0062051c17981ff052a03a41aa83170d8a027c0c986212a0621f2097c38500620e1422980a906d104ae0df845f01520ada02cc45f044d015e22f81e6809f134c176403181520d5200cc46b08ca0a54054804f08d607bc0ba8465052a0eec2228019087a00c41c0823109ea521c19787df00ae4094014c2e504ba1b5c0ff401983de0e041d5817509ea11ac23282950776111400c8029032500660f7817522f611ac0f7817507020c5c301812b12ca016412e8689003104ae17990312c65016699982e4805350dcae7933d1b961294259802880af0eec86183ab0ece0a1c161830880530eac1dd82ab286e13acae780590706) (ReplayFast.packedGroup 6 0x40c057406380c6049a0b0c14302c105a60a1814682a71c0c13a41518d720af209fc4c503c10046008825a80d701ac44c82a8826f119c090c45d08a232fa07cc2d102ea2ea2043c087044d039e003825c81c337cc7a281491d15023e047801c81b303842de801c81af18643c94099814223a2049c4bf00b60a0427081ef0d721c7c16a8093044a0e4474185030f82234409086c5034a0cb4301826322f6183c3418125132e0a0c2e5833d0c6e18e400e836522561d7414d91911f5d024e35c871f05aa11fc049828307ba0cb41d584e10c0602643b4876b027a1ebc2e08779022a500443d947881331ae438f82d508fe024c14184f510260f7419686c509c2180c1ee81ef034a0d2482587c11602166c62c85de81271c7c16a845306f60b3419687c12a6206943418125080901fe33a824680b350ac02c40798396375202cc0a9052a01e426f84e100b2089a03cc0a9052a5554164405f8126007201cc5b902e60072015c0a9001300aca3080088063194c34b8650805700ac01884e9001100c6a15835505720bc438f86b5069900ae015942b06aa0ae40048147037e117425c803105e239a46ea802d119e22fc0048147037e0ae404495cf0f9e39741b44031a14e00ae142942b06aa0ae40048147037e117406c401da85600ac00e82df006207d45b7401d805650ac16f8361003900c6a15802b028600e200ec01d285600ac16f87d701ae2f8c70286750062326c02f814300f1017e015942b03d900c6015942b006204dc35c81bb229206040c2807f09962ac412586c5273604fc43e887f16de21c43f688c31216511411e82070ca633dc073805f262a0aec68f883b087e026206bc031026e50ac01582df01ae04fc8b68b6e81af50ac0158db905bd01fea15802b1ac900e603c82de806300c401c807980561b9c03c403981f200c6015942b05bd00ae06b803900620624015813702c2012c23581691b7231f465186b509be1bdc03f87c10712322206bc031031200ac09b8161009600b433a803901ae11ac0b48db918fa328c26f84bf0d6a509ca3686f7260a01fc4698c6f0f821de464481ab0fda516c630856d031500e606b8031031200ac09b8161009600e4841802c8073012c01c846b00622054877817b003900e60258169006220540a88d270072343206bc031031200ac09b8161009611ac0b48b511b72205459080d716ba12e421b8531003a43bc01640d781ae00ae015818902d22d445bb81fb1686137cae08b5d0d6e00c440a84bd09fa0e7487590b32b1e037c46887790b9e1f0421888712ad600b48de8b3301e605fc2348b21032205b495d90c909163f72015c02b003a0d84018402b897a1374229802b02a613fc468887122160fac35c89fd257246f47418d4519fe037c0bf87c1080a0642015c45309ba05a401541538062054c345804a82a712f426e845309fe2344438910b006220540a98db9194503ce28288cf0452099435c83eb11a221c481880f283170d8400e41899e7a00c20bdc4bf07ca1a4404b82cc82d34e0401840d7a8c204da028c47101ad00c60b480310542062400e83b309ba062c0548147051212e44aa88cf117e3aac193803d117e00c41508189003a0ecc27e818b015205a40a38051051212e41878e5d036a1f3c20a817a831345ec018818b02d213f405481470312014414481838d1e4f3c78b417b8112060a0b4c16909be13840c190a7061d05a609b80312b820a82018c031003a08340bd84bf031a3342018c20d02f613f425f8169061e138412981830062140c0c6c8d1206e4ccc0c64253841a05ec0fd818c82d358e40b4420d800e05a614484bf2c6a0c3c106917b2c6a0a240b48137003a137422886b90eea037c1a888cf20620c3c0da824d022a063436b860302f60e9c0b541698512007422884dd097e58d418793f1036a0f9446788d10d2240c481b824d2c0204543bc818d266605ec30183a7020a0d6c3d781690bc90836aa3832682d30bf40b4418989fa51840a38289090e0624106830f22f639a4016420d89fa51840a391812c4e521a0fad3571acd07b6b1a8b6e827f359409f8c9a83cb115469941c98392119c23082948393081422e8234838f138422982ae83371b140db867508ca0f3a0a8d0ef02a6007209bc64503e9007600e8f3d0675007600e942b1aa100765b38d590d6a12fc19d93811a2e4144198801d2b1e30f403f88cf0f8204dc69a903117b636e41c49213192651746ad413782c20cea097c1ed02b5021e1e4942b025e04dc1c7819d22f6021a09bc137010f50ac0c9845f0792021a09bd3af2856064c097835908be1f1c0ce8675026e257c3fd87cf290d04dea15819308be533a097d42b0326117c3e383c9026e03c449f897111b205442c8812e82a3064c0d080450caa1bfc1b1413787920d9c0a381a120de25bc43b8a19034504bea158193000601fc078c6b5034502f617d819b0619005e0548009a85602f400482f103ca0d5401780f1002e12f42708f230a620d5c0df836908e6570415c40f186aa079400482f109c200bc35c877501be3a0c3e08e390ef2570415c80bd22e2217c0788275050a204410684ab2abd02f600482f103ca205c1aa802f09c212f428188d111aa21c481b889f017a0ae409b83670d7238e482592b9237a1de43e080df02fe04bc01680f122f609f414283690316))) (q (ReplayFast.packedGroup 6 0x79c0cc819481ef029402d8091000e50ac07a828d00ae075a07ad637012350ac0ff80f5061a0024054809103cd03d6a1581ff001202a40f390a7021e0682052c0f503ce03e41a3942b03fe00ac05281a12b9e429c191830d01ee420c14640f781ea079c07c8347005602940d095cf00c10296b1a830d070e0034a1581ff062a03e41a384f501ea079c1dd84bb01ee11a4222801903ae4d5405c83230d8a07ac99982e112ca037c0b280a481ef50ac07b81fe81eb0f2407c8347285607fc25d811d0342573c191845f214e0c3429880ff051a002404f80f503d50476a1581ff021f137c20140ff879250ac0ff8323008a39a414640f9a85607fc22984dd021d03de12081ea80ab1f1c02a40a589ce0292078c05903cd0376b1a800881a3004c172404f809e0a9a067c26305aa0d9435a95d8819702a40b440bb811e37f204bc0f9012e33142258cc0812f45740f2409192ba1c7a027c89112660622000d29900020242013c73d0e2a23c449c8188802f004c00684fd214e068c20790b311a221c41e991bd02fe00f418f87b70096073c75d932b00f2004c118832909f6136c7bf8efa8027013c009833f002e114c26e84bf09fa140c01588d1074e1c1c0f58643128609fc003848a802f114c26e84bf05921f1c28195c10ae223440f586ad1176135c96a8cb28027013c013801703d6004cae082c88027013c00b81eb012e013c0098009002e07ac05d81a309a60f24114895d004e0e9c20384bf069e11a44b386f70732233c46888d50f821f143e18779115e21c444f8b010096093c3ba91bd04e2037c0c2818106ba0c4c463829d045a209c422841f01ee1dc406783708177004c98a8008812f01440e8402789c2137c18390a70345005e00992af0011004e27e8143005e004c0d18017097e11bc183802722f60c7a009c013002f050c0f583eb002e0b22027c263009e36e4638404f84c602ec467903101961aa4681846b11a210c402d917b19e206d4093804f012e33a2066c4e101e5032e02580cd04c502ee13180bb168a141c2358453009633c40b090470d7656ec63840bb9e7a098a049cde91e2e07e475e403b9bc6052473d401d803a023c11f403782721ff200dc307050209041b1400d875658d41cd83ad003651841d38197001a00640258029097e00dc1838531063e04ac8bd827d0f4a122c09c8f18806f00a400c850711a2000c01d807d0162265c301917b09163c52006c3a7075a006ca30839b001a1a0c01b80bb00fa024c12e40bb87ba05c201bc60f05ca1aec0d1830704c607ac37094b9062a23440a8860322f6477c19f8115038d00361d383ad003651841cd800d006d02c612e832d0502016c25f80f280fb0924999878112da25c445588d9297201f201bc0790492257407f803726661e044b6839f115601f60c98251266d00de12e8283065a0a041bd805a801b00dc00d81a5074e51840cb83bb08e613d40588401249218e4346800d2b620874065807d007100361d3924909ea006c23983bb07360a4c00680bb00fa032c248803881971ea43d3812c817713d41dd82008163006c23981a507360e9c10c87cb077602c408e9151001a51d43ef876d0abe2adc3d4803881631f2c1fa947518b21f7c3b68ab705a61ea49158427007100de00d81a5074e05640ae8037017602c41dd80bf01a204cc25280dd0b8a166ca3a87cb019502c601b815d02c6006c0d2839b075a51841d3817100f209244ae80ff01e21f04200924927d602c2078c6f704ba064c18a80f082570b04791407986f201e4102411d87764924914922c81ff05c40e882e5067e068c183831f0d8a03fa08bc23b0a62085a07fc1c12a560a92078c25d05ca1e0407882d7251503c612e82e504a25a1204dc573256a3dd203cc379013500de01b821b038900de01b9047088a00dc239847701e202ec0a38233001203fc14a82fb00f2079a07fc03708e611dc07880bb028e002407f81ff09ea20440ea837281ff0fac07880bb0012111410d803708e611dc0a38233061a13d408e802d004e0684044842d01fe045a08ec55306bd03c601b95b9006e11dc050802d08e6051c107821b042a03c41028139052a05cc7538f510ad63b641eb81c31ead03c60b9918101e208d40eb812b042d03c627a81391ea23c0c0e187a50c72362440640a1806e45ec01b84730036028423b8215017e04cc05680c509e2048a056c25f229500de0c5800901e211f436c80370436085408e8639015a481c0be40ad842a086c31c80ad01764804a7e417da486006c87f411d806e03c436c847d2486062c004851529fa006c05d81c321fd03c60c58009000e062c00485cb0316002405d8037041e111404180f1067209740c9817d04920c5409c82dd113a22bc0de918105e60454271822b118e0ec4301811d0bc6170c0e640f1841e00dc0c5800901761114041818d01e206440c740f186ca03c41cc87810345064614d818d097e140446a889f02720b720c7c2830696090419f418ba856062a0c6d18106f9062e0548484806f083ca1584850716028401b905526a2097c34f96ce806f50ac242838b006e065a0c4c5610ebd02462b0854c803b024400e417b8bda00720bac67d003905ce338801c82db15bc00e41398eba0072097c395025d049e22f813880d71d1c035410383de1a8205ac18f0169011627e8044815f) (q (ReplayFast.packedGroup 6 0x37b4a098dd8807701a402585fb0f5202ea018c031028601a4054804b005e021404785fb0ed603846c08395010e00ec0a48f151e920ba4331403b9b020b147408e871d1e121c17482f500761cec2038e7d0e2e013a018c143015200bc6f48ddb1bce0ba41ca8de5010e0dac6fb401b80d202a400d802b090d006e034804b0036050c0178ea1006201240218e4f1bd2023c0a585fb1e2900c60a1802f00d202a4025801b1d4206bc077832900ae050c01795dd2bc2034200ac0690152012c0a1802f0062121c01e91811ea6005402b821101e10056036803100d200f48c09487047207a40bb902109f609a426b801480db01a4018803d028600bc054848723023d4c02593cf0d1e023c4338e22802b01a40548031007a52fc8a395ab090e1afc11890a700da00543b585fb0d7e54042ef86a50b2618ec2d4816680d302a4034406d8bba078a034c06d02d2015c0a1802f0a0e23444388069065205a402b910b01a101b60b481da80d3515c1f582d480cf04440db8ebc80bf00bc791404d809a05ba02dc05d0d06087c995808101c5014e10e9253026500e60da82f2806350ac853902100565184043809d001200c4172936b08de0972018c02b013a411c0259461002a4ebc01686bf00720ca409d813500a600c41214039805651842798495019d00c6004802f0a0e235442988d1114e233c48388d7022a016c08994870f9e08c406f814d0106023c04580850ed6017c3d780cf2bfe04346ff80390cd2151c06b87930bba00c439c860b03c607c40d9864b0ede542c34c831301a60ccc19b82610e3a0afc292894f11ce4a6475b8eb50e761e2a02fc069052e042202dc5e90bf6023c41a405980f600aa01fc00d02de01843d7862b052e029c185403581720282011c0032b9e0df200ec009019200746f44015802a00d485a86bd016602d489f8509020203ec0a28022806b0054065859100110056a30804b006a005401f809f0286016422480df1bce016c279903d20fe07dc08a81b10cd2053442887ed00be081a02dc4831bd204dc04b403f889200d400a804b0392016c2418067011a37a401f902080cf016c11a81d10892081410484dd0815016e0258449039200d40a1801500b6019c6f4808d040a07448c081d903ba0e4ca36822480cf00fc9d3912e80b711242464035802a012c224805b001a01b408291610202429c006844900ce03540418483006a3bea02dc0150096112402d8107091a017c22485551df5016e004801501aa01fc4e7805b22661484209407f87ee0022033c10522c2040485384490d7a035403384831bd200d604d8121012d005603f913f006a1af405185e9002a1b8a051c0a30bfe3c02051d0270892155204fc605011d02460a58e4e80ff163422480350aaa112402581c9207d00d60258449001a00d4036c1c91df658dc2414067807e057c8a182590416142202fc4490205016e35e80c6802b06a495284a10d7a417489f823101b6005202cc05900de363c897913e80b3096483f806d09424a32022c11b1da61afc07e401b8036015a005c02d001a08dc15686431d7e002c245403582f200360068609102a41b4006402b89ea00ac006800b000e00d48bd804508e6204c3ef87db208e02fc02881311cfe0c640ad405180ae000c05884bd20d60c1c079831e805700d402b8009005600bc028850711a221c488581a301a203b4164405180ae002c01a802b07d6553cadc802d097a033417d403583be00d4005805700a245ec0624051852a41bc4b588bd0f8e132c00684f50c06027c0748123017e04cc028825d02360f6424e828f05c90146006831d25ea055201ac03500160f7403040358016411c179819305ca139c003807d04b9002e00590a7006a006405e95cf0466015c028804b0caa234443885310a4e0ab2028c2eb253e0a5201ac00b0056573c98a804b214e015c01480190a0e233c8188035065a1b5c18f40358d520a0436b8306802f0a04841832c8017006400580570d7200d400b805106da1c7c15b4051806a015c005801700061ae48bd80eb05f6420c15640178d720bcc8bd8016806b58dc0258057001200d402c9181275e21cc0d8802d0fda01fa01ad1bd0096006e0c38058802f0bac0c9829513ea0c5a005c02b001a015c02884cb00b6006c025917b00160d9419684df0cea38e43bc8603290e1f3cb2585128017015c00586d70345002e02b86b9009645ec1e484070452137cb79831504f2233c468890704ca231c43891bd257200d40c080e5002e0c7cac78e390cd21f143e1877d1082209c291800b0fa615240dc80308037016c001805700a200ac8bd801b0c06132c28188d110e2233c818800d1c724ae43bc80df0f5e05bc0b592a1022a3aeca3c832c80b700a4028c02b00b601440d382f280a3016c175819309ce015c015800d00a208148bd8317036e507c33a887d10fe21c43f692b9040e037c04193e700bd016e015805b06b2069c1b1908322f6067202dc0570d72137c269802b001a13d471c87750ef2037c1ae82b3064207ca02bc0912c6a029402d8091000e0a34051830d285607fc1a38451097e00349f8853107ca23441918691262a015c81b82cd0342075c40287c1086e1de40f3839702a6180c03387ae8147028c30180908147024400680a500b603d407b80a3044602bc010830d22f60244052805b01fe) (ReplayFast.packedGroup 6 0x5000641b40004005902a0002001c5ff000350ac00780030052000c00382eb001e015c005800505e64a7c14a80150672139400080090c06003498a81930cfe21f4101824c801f518400080090882000c14a800f0d6a0b92007c00300160004004844106720ecc262800705d6005400282f309ca08ac00c86bf211e4bfc4b2817f117e231c1d4841904ba1f3c18a80890325001e00080090c06002c0018005000e015c220938528c24abc179833904920b9412280fb02020e1414a825d0456139435a87812666128c3e383b3027e25944b888cb023622fc18a810b209a064c0948095062d001ea15800700161ae4000800900060014179833905ca0e1414a84e507664bfc837817f12ca22fc82683170d06003c0d884190f9e02240c982f701cd003e0008009044200d410f40078002002411b800700060004004959105ca002c19c800505e6180c006825d266625944b590311066003c18b87d71422045408583a5040a01e40b98036801f00040049591000609740058339000a0bcc27282e5034a00343a8860f0d0614bc995807d09f20fe409194f5232600840d6811e8017002c001800100120034a15802b001e01640cf82452296011425180fb03a611e4029400f800650ac0159461052a0bac27a800f22f60c5a007c00505e610ec0cd400b8db2000400492af0055000e00080090016001c00584fd00020024001800f058a172c0008009001a00ac05f8245033e02b425292f4801f003c001800100120184005400f80020024301800b0022015c0a785d5001e4b92008c00309f2204c3ec83f90002002400586830c1e003409184fd046e065c05c80110026047c097872b00ee017427686a300b5004e00080090c0600343b387af0e5e0362008c683034a4caa001c0010012180c005801b0022001400184bf0a0a23442299037002500460058011000200243018017034a015c35c801b000a000c27e800d0dee0e643e087790f5e01443078683067a049431b8639225648142119190802f000400486030016006c04384fd070a008c12080ce8023002c00080090c06006c9c2819f2842004408582450942128c08080fb0d7e003400e801f24a6005a011c4fd070a034419f80550591007e005821300ea204c010861309d9007600580010012180c00d9385033e508400880b9021613f41c28245094603ec0068033071a3ee40298e150d0601d40b6803f12c23eda008c001010e13f41c28009001a45842428ed32c2a00943a68010803713f40008009001a00ac05f819f002f0264056400b8002002430184fd0032001400684bf0036012c00e86b5003e005c98a80030a06234481b96010ef21ebc3ab80230a621c7c156870700ae367c06f800a804712fc00280030a06234c41988d1206e13f40008009064a423c33a82fb0ffa1c1c01587d70605007ea689332802f001400b401d800a0c1c298831e803745ec00080090c060014011801b09fa006425f850311a221c40008009001a015c77d81572572122c3bc80df0f5e0c140b7401b89fa00040048019001a58bc77d4015800a00e419c401385064ccc19f4011844a09040e8400f801a011c026400581ba0006a15801100360014000800f008212b2000c0690152050c00a801b003a0004243801105fe004c0438005018617ec177830505f208bc780925d226a05048a585c30c3e39347828ed31dce3c2452f8efc802739fc89884a505cd0016002801d0022000417f8069009602ac9e7868f1e0500160008069015245ec2434001802a001413e801d0022001405580b70002050c00d8069002a012c017802d036e3af4088913b003e44c429d914a800b050c034804b005e060c008814300361afc0348539028600bc008801b00d202a433480051e2a05ec17282c900260ca4afd81fd229500160a1802f003a0b14008801b00d20012000c143005e00741628011003601a4025800102ea3c5c34780271e2a001631f86bf045e001492885c30bb23c4c78e8e810e8201942a888f31136018c77480711d4612b2013c01502f60c1a000c01d058a00440a18069009600bc3b58f19006200b433a8f170b4216a47898f110e7a009c38a818921220002018c01d0ed617ec0a180a9005e1a0449191251cb219748a285b4803b00440a1801b0d7e01a4054802f091a0074018860f0d0214da018c015028600bc034804b00361afc00880a9091a007401882f305f649ac01681110cea3af478b85a11e2619242634031828649ac0188067005900c60a1863f0c1e1a049ef80c12b2a09bc039806f1d023ba47898ebd023206d40354011828601a400a80a9009600bc008848d003a37a42fd808d1e2a08d41028217029212e42708dd5022e233c34090312212024a008c06900960044047803b1bcd004601d8031028601a405485fb0ed6387c00882970f5d0046188830b090e109415582b10856004201dc2c500d202a4025803d010a023c3b5803b0086121c17482f5080e3b9477c8f650e2e1cfc02740438286017a01dc069009600f4047876b0076050c00a801b074200c41ca8fd10d7e02a4017879f226652dc8a584a52a16010c0488f148087121c17a813d0a7e1ce431480d8807b00ec0a1801500d200c41ca82c5015200bc6f48def06020ba417a8df31bca378c38b8dfd0f3e37dc6fa92870f06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41444 : (runProg 6 (evenMask 217) (s41444,get4 s41444 0) p41444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7775 u64 64),(R u1 Z3 1)⟩,⟨Z581,Z4168,Z581,Z581⟩,⟨Z1357,Z5062,Z1357,Z1357⟩,⟨(R u103 Z2065 103),(R Z6794 u24 24),(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z139,Z3464,Z139,Z139⟩,⟨Z921,Z4402,Z921,Z921⟩,⟨Z1456,Z5229,Z1456,Z1456⟩,⟨(R u106 Z2270 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z284,Z3690,Z284,Z284⟩,⟨Z1033,Z4752,Z1033,Z1033⟩,⟨(R (R Z1628 u24 24) u64 64),Z5468,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,⟨(R Z1196 u119 119),Z4889,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1834,Z6010,Z1834,Z1834⟩,⟨(R u62 Z2754 62),(R Z7500 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z614 u80 80),Z4210,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1389,Z5097,Z1389,Z1389⟩,⟨(R u106 Z2174 106),(R (R Z6828 u24 24) u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩⟩,⟨⟨Z172,Z3515,Z172,Z172⟩,⟨Z954,Z4470,Z954,Z954⟩,⟨(R u93 Z1484 93),Z5263,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨(R u93 Z1077 93),Z4774,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1658 u80 80),(R Z5533 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z499,Z4031,Z499,Z499⟩,⟨(R u120 Z1240 120),Z4932,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1853,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1853,Z1853⟩,⟨(R u120 Z2882 120),(R Z7576 u24 24),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3368,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z718 u80 80),Z4266,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1411,Z5132,Z1411,Z1411⟩,⟨Z2197,(R Z6868 u64 64),Z2197,Z2197⟩⟩,⟨⟨Z188,Z3574,Z188,Z188⟩,⟨Z986,Z4529,Z986,Z986⟩,⟨(R u29 Z1505 29),Z5341,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z347,Z3813,Z347,Z347⟩,⟨Z1125,Z4802,Z1125,Z1125⟩,⟨(R u106 Z1753 106),Z5602,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2587 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,⟨(R u93 Z1292 93),Z4967,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,(R (R Z7639 u24 24) u119 119),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4346,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1427,Z5198,Z1427,Z1427⟩,⟨(R Z2237 u111 111),(R (R Z6944 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z249,Z3635,Z249,Z249⟩,⟨Z1016,(R Z4602 u102 102),Z1016,Z1016⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u111 111),(R (R Z7408 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z395,Z3866,Z395,Z395⟩,⟨Z1147,Z4832,Z1147,Z1147⟩,⟨Z1818,(R Z5675 u102 102),Z1818,Z1818⟩,⟨(R u120 Z2660 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,⟨Z1337,Z4997,Z1337,Z1337⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6764 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z3044 127),Z7706,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3244 127),Z7798,(R u1 Z16 1)⟩,⟨(R Z591 u16 16),Z4172,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1362,Z5068,Z1362,Z1362⟩,⟨(R u120 Z2076 120),(R Z6805 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩⟩,⟨⟨Z148,Z3489,Z148,Z148⟩,⟨Z926,Z4426,Z926,Z926⟩,⟨(R Z1463 u124 124),Z5237,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u106 Z2279 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z294,Z3718,Z294,Z294⟩,⟨Z1037,Z4756,Z1037,Z1037⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5509,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z476,Z3994,Z476,Z476⟩,⟨(R Z1200 u119 119),Z4911,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1838,Z6046,Z1838,Z1838⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7509 u24 24),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4215,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨(R u106 Z2178 106),Z6839,(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨Z176,Z3530,Z176,Z176⟩,⟨Z962,(R Z4479 u102 102),Z962,Z962⟩,⟨(R u93 Z1489 93),(R Z5279 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z332,Z3767,Z332,Z332⟩,⟨Z1095,Z4784,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4052,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u120 Z1245 120),Z4941,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1859,(R (R Z6309 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u120 Z2886 120),Z7583,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z722,Z4294,Z722,Z722⟩,⟨Z1415,Z5142,Z1415,Z1415⟩,⟨Z2209,(R (R Z6932 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z192,Z3591,Z192,Z192⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5363,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2440,(R (R Z7342 u24 24) u64 64),Z2440,Z2440⟩⟩,⟨⟨Z360,Z3821,Z360,Z360⟩,⟨Z1132,Z4808,Z1132,Z1132⟩,⟨Z1785,Z5612,Z1785,Z1785⟩,⟨(R u113 Z2603 113),(R (R (R Z7464 u16 16) u80 80) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,(R Z4086 u102 102),Z541,Z541⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨Z1936,Z6382,Z1936,Z1936⟩,⟨(R u106 Z2982 106),(R (R Z7663 u24 24) u119 119),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1431 60),Z5209,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2242,(R Z6975 u24 24),Z2242,Z2242⟩⟩,⟨⟨Z258,Z3642,Z258,Z258⟩,⟨Z1020,Z4675,Z1020,Z1020⟩,⟨(R u93 Z1580 93),(R Z5434 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7412 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z402,Z3875,Z402,Z402⟩,⟨Z1164,(R Z4840 u102 102),Z1164,Z1164⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2670,(R (R Z7480 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z562,Z4143,Z562,Z562⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨Z2030,(R (R Z6782 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u60 Z3056 60),Z7733,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z600,Z4196,Z600,Z600⟩,⟨Z1374,(R Z5079 u102 102),Z1374,Z1374⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6812,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z931,(R Z4434 u102 102),Z931,Z931⟩,⟨(R u29 Z1469 29),Z5247,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1041,Z4762,Z1041,Z1041⟩,⟨Z1643,Z5515,Z1643,Z1643⟩,⟨(R u49 Z2523 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z488,Z4002,Z488,Z488⟩,⟨(R u120 Z1231 120),Z4922,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1845,Z6078,Z1845,Z1845⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7521 u64 64),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3331,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4219 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨(R u106 Z2182 106),(R Z6847 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨Z180,Z3540,Z180,Z180⟩,⟨Z970,Z4513,Z970,Z970⟩,⟨(R u93 Z1494 93),Z5316,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u103 Z336 103),Z3774,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1115,Z4788,Z1115,Z1115⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨Z1863,(R (R Z6321 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u120 (R Z2890 u119 119) 120),Z7609,(R u120 (R Z2890 u119 119) 120),(R u120 (R Z2890 u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1419,(R Z5159 u102 102),Z1419,Z1419⟩,⟨Z2213,(R (R Z6936 u16 16) u80 80),Z2213,Z2213⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z999,Z4567,Z999,Z999⟩,⟨(R u93 Z1529 93),(R Z5373 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7398 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3825,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1137,Z4816,Z1137,Z1137⟩,⟨(R Z1791 u39 39),Z5653,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,⟨Z1321,Z4981,Z1321,Z1321⟩,⟨Z1946,Z6430,Z1946,Z1946⟩,⟨(R u60 Z3003 60),(R (R Z7669 u24 24) u119 119),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z4377,Z883,Z883⟩,⟨Z1441,(R Z5213 u102 102),Z1441,Z1441⟩,⟨(R u60 Z2250 60),Z7009,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z263,Z3649,Z263,Z263⟩,⟨Z1024,Z4738,Z1024,Z1024⟩,⟨(R u93 Z1590 93),(R Z5445 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1172 u24 24),(R Z4850 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1826,(R Z5755 u102 102),Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,Z4150,Z567,Z567⟩,⟨Z1349,(R Z5023 u102 102),Z1349,Z1349⟩,⟨Z2048,(R (R Z6786 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z3066 60),Z7741,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3300 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z607,Z4202,Z607,Z607⟩,⟨Z1383,Z5089,Z1383,Z1383⟩,⟨(R u106 Z2165 106),(R Z6820 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩⟩,⟨⟨Z164,Z3505,Z164,Z164⟩,⟨Z936,Z4449,Z936,Z936⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R Z7107 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,⟨(R u29 Z1057 29),Z4770,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1653 u80 80),(R Z5523 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4014 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u120 Z1236 120),Z4926,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1849,(R (R Z6173 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u120 Z2878 120),(R Z7570 u24 24),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z692 u16 16),Z4235,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨(R u106 Z2186 106),(R Z6855 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨Z184,Z3563,Z184,Z184⟩,⟨Z980,(R Z4517 u102 102),Z980,Z980⟩,⟨(R u29 Z1501 29),Z5329,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1120,Z4794,Z1120,Z1120⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨Z2574,(R (R Z7455 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,⟨Z1278,Z4956,Z1278,Z1278⟩,⟨Z1867,(R (R (R Z6334 u16 16) u80 80) u119 119),Z1867,Z1867⟩,⟨(R u113 Z2921 113),(R Z7635 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4327,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u60 Z1423 60),Z5194,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2224,(R (R Z6940 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1009,(R Z4597 u102 102),Z1009,Z1009⟩,⟨(R Z1552 u126 126),Z5403,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2472,(R (R Z7404 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z385,Z3859,Z385,Z385⟩,⟨Z1143,Z4826,Z1143,Z1143⟩,⟨Z1800,(R Z5663 u102 102),Z1800,Z1800⟩,⟨(R u60 Z2637 60),(R (R Z7472 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z550,Z4126,Z550,Z550⟩,⟨Z1329,Z4991,Z1329,Z1329⟩,⟨(R u103 Z2007 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 Z3037 127),(R (R Z7687 u24 24) u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,(R Z4385 u102 102),Z906,Z906⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨Z2260,(R (R Z7053 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z273,Z3671,Z273,Z273⟩,⟨Z1029,(R Z4742 u102 102),Z1029,Z1029⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5455 u102 102),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2510 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3975,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1179,Z4862,Z1179,Z1179⟩,⟨Z1830,Z5954,Z1830,Z1830⟩,⟨Z2734,(R Z7489 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z574,(R Z4155 u102 102),Z574,Z574⟩,⟨Z1353,Z5058,Z1353,Z1353⟩,⟨(R u103 Z2061 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7749,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7776,(R u1 Z7 1)⟩,⟨Z585,Z4169,Z585,Z585⟩,⟨Z1358,Z5063,Z1358,Z1358⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6795,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩⟩,⟨⟨Z141,Z3465,Z141,Z141⟩,⟨Z922,Z4403,Z922,Z922⟩,⟨Z1460,Z5230,Z1460,Z1460⟩,⟨(R u106 Z2272 106),(R (R Z7072 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨Z1034,Z4753,Z1034,Z1034⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5475 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z465,Z3989,Z465,Z465⟩,⟨(R Z1197 u119 119),Z4906,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1835,(R Z6014 u119 119),Z1835,Z1835⟩,⟨(R Z2757 u56 56),(R Z7501 u24 24),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z615,Z4211,Z615,Z615⟩,⟨Z1390,Z5102,Z1390,Z1390⟩,⟨(R u106 Z2175 106),Z6832,(R u106 Z2175 106),(R u106 Z2175 106)⟩⟩,⟨⟨Z173,Z3525,Z173,Z173⟩,⟨Z957,Z4471,Z957,Z957⟩,⟨(R u93 Z1485 93),(R Z5268 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z329,Z3763,Z329,Z329⟩,⟨(R u93 Z1082 93),(R Z4775 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4032,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1241,Z4938,Z1241,Z1241⟩,⟨Z1854,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1854,Z1854⟩,⟨(R u120 Z2883 120),(R (R Z7577 u24 24) u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z719 u80 80),Z4270,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1412,Z5133,Z1412,Z1412⟩,⟨Z2198,(R (R Z6886 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z189,Z3575,Z189,Z189⟩,⟨Z988,Z4530,Z988,Z988⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1127,Z4803,Z1127,Z1127⟩,⟨(R u106 Z1758 106),Z5603,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2588 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z533,Z4082,Z533,Z533⟩,⟨(R u93 Z1293 93),Z4968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7641 u24 24),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4347,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1428 60),(R Z5199 u102 102),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2238 u111 111),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z250,Z3637,Z250,Z250⟩,⟨Z1017,(R Z4603 u102 102),Z1017,Z1017⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7409 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z398,Z3868,Z398,Z398⟩,⟨Z1148,Z4833,Z1148,Z1148⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R u120 Z2661 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z559,Z4139,Z559,Z559⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R Z6779 u16 16) u80 80),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,⟨(R Z3049 u124 124),(R Z7708 u119 119),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),Z7805,(R u1 Z18 1)⟩,⟨Z593,Z4190,Z593,Z593⟩,⟨Z1368,Z5073,Z1368,Z1368⟩,⟨Z2083,(R Z6806 u24 24),Z2083,Z2083⟩⟩,⟨⟨Z152,Z3491,Z152,Z152⟩,⟨Z927,Z4427,Z927,Z927⟩,⟨(R Z1464 u124 124),(R Z5238 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u106 Z2281 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1038,Z4757,Z1038,Z1038⟩,⟨Z1637,Z5510,Z1637,Z1637⟩,⟨(R u113 Z2520 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z480,Z3998,Z480,Z480⟩,⟨Z1228,Z4915,Z1228,Z1228⟩,⟨Z1839,Z6050,Z1839,Z1839⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z7511 u24 24) u64 64),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R u45 (R u29 Z634 29) 45),Z4216,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1394,(R Z5106 u102 102),Z1394,Z1394⟩,⟨(R u106 Z2179 106),Z6840,(R u106 Z2179 106),(R u106 Z2179 106)⟩⟩,⟨⟨Z177,Z3531,Z177,Z177⟩,⟨Z967,Z4494,Z967,Z967⟩,⟨(R u93 Z1490 93),(R Z5280 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7197 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u103 Z333 103),Z3769,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1102,Z4785,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4054,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u120 Z1246 120),Z4942,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u120 (R Z2887 u119 119) 120),(R Z7584 u119 119),(R u120 (R Z2887 u119 119) 120),(R u120 (R Z2887 u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z724,Z4295,Z724,Z724⟩,⟨Z1416,Z5143,Z1416,Z1416⟩,⟨Z2210,(R (R Z6933 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z193,Z3596,Z193,Z193⟩,⟨Z993,Z4535,Z993,Z993⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5364 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2446,Z7343,Z2446,Z2446⟩⟩,⟨⟨Z366,Z3822,Z366,Z366⟩,⟨Z1133,Z4813,Z1133,Z1133⟩,⟨(R Z1786 u39 39),(R Z5619 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,(R Z4087 u102 102),Z542,Z542⟩,⟨Z1315,Z4974,Z1315,Z1315⟩,⟨Z1937,(R Z6386 u119 119),Z1937,Z1937⟩,⟨(R u106 Z2992 106),(R (R Z7666 u24 24) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4369,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1432 60),Z5210,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2247,(R Z6979 u24 24),Z2247,Z2247⟩⟩,⟨⟨Z259,Z3644,Z259,Z259⟩,⟨Z1021,Z4734,Z1021,Z1021⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3876,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1167,Z4843,Z1167,Z1167⟩,⟨Z1823,(R Z5719 u102 102),Z1823,Z1823⟩,⟨(R u120 Z2673 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z563,Z4144,Z563,Z563⟩,⟨Z1346,(R Z5012 u102 102),Z1346,Z1346⟩,⟨Z2041,(R (R Z6783 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u60 Z3060 60),Z7734,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z601,Z4198,Z601,Z601⟩,⟨Z1380,Z5082,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6817 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z932,(R Z4435 u102 102),Z932,Z932⟩,⟨(R u29 Z1470 29),Z5248,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z299 u102 102),Z3739,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1042,Z4763,Z1042,Z1042⟩,⟨Z1645,Z5516,Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4006,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1232,Z4923,Z1232,Z1232⟩,⟨Z1846,Z6082,Z1846,Z1846⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7546,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4220 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,Z5117,Z1402,Z1402⟩,⟨(R u106 Z2183 106),Z6848,(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨Z181,Z3559,Z181,Z181⟩,⟨Z971,Z4514,Z971,Z971⟩,⟨(R u93 Z1496 93),(R Z5318 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z7231 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨(R Z1116 u24 24),Z4789,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1864,(R (R Z6322 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 (R Z2891 u119 119) 120),Z7612,(R u120 (R Z2891 u119 119) 120),(R u120 (R Z2891 u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1420 60),(R Z5160 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2214,(R (R Z6937 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z218,Z3616,Z218,Z218⟩,⟨Z1003,Z4568,Z1003,Z1003⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3830,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1139,(R Z4817 u102 102),Z1139,Z1139⟩,⟨(R u103 Z1796 103),(R Z5654 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,⟨Z1322,(R Z4982 u102 102),Z1322,Z1322⟩,⟨Z1948,(R Z6449 u24 24),Z1948,Z1948⟩,⟨(R u60 Z3007 60),(R Z7671 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z894,Z4378,Z894,Z894⟩,⟨Z1442,Z5216,Z1442,Z1442⟩,⟨Z2251,(R Z7015 u64 64),Z2251,Z2251⟩⟩,⟨⟨Z264,Z3651,Z264,Z264⟩,⟨Z1025,Z4739,Z1025,Z1025⟩,⟨(R u93 Z1591 93),Z5448,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1173 u24 24),Z4853,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1827,(R Z5756 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2688 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z568,Z4151,Z568,Z568⟩,⟨Z1350,(R Z5024 u102 102),Z1350,Z1350⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z6787 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u60 Z3067 60),Z7742,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3310 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z611,Z4203,Z611,Z611⟩,⟨Z1384,Z5091,Z1384,Z1384⟩,⟨(R u106 Z2166 106),(R Z6821 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z165,Z3506,Z165,Z165⟩,⟨Z941,Z4450,Z941,Z941⟩,⟨(R u29 Z1475 29),Z5258,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R Z7110 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1065,Z4771,Z1065,Z1065⟩,⟨(R Z1655 u80 80),Z5526,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z496,(R Z4015 u102 102),Z496,Z496⟩,⟨(R u120 Z1237 120),Z4927,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1850,(R (R Z6234 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u120 Z2879 120),(R Z7571 u24 24),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z694 u16 16),Z4254,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨(R u106 Z2187 106),Z6856,(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z185,Z3564,Z185,Z185⟩,⟨Z983,(R Z4518 u102 102),Z983,Z983⟩,⟨(R u29 Z1502 29),Z5330,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1121 u24 24),Z4799,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1736 u42 42),Z5593,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,⟨(R u93 Z1281 93),Z4960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1869,(R (R Z6337 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2933 113),(R Z7636 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4330,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1424,Z5195,Z1424,Z1424⟩,⟨Z2225,(R (R Z6941 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1011 u24 24),(R Z4598 u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨Z2473,(R (R Z7405 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z389,Z3860,Z389,Z389⟩,⟨Z1144,Z4827,Z1144,Z1144⟩,⟨(R u103 Z1808 103),Z5666,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2643 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,⟨Z1330,Z4992,Z1330,Z1330⟩,⟨(R u103 Z2010 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z3038 127),Z7689,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z907,(R Z4386 u102 102),Z907,Z907⟩,⟨Z1450,Z5224,Z1450,Z1450⟩,⟨(R u60 Z2261 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z275,Z3672,Z275,Z275⟩,⟨Z1030,Z4745,Z1030,Z1030⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5458,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2511 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1180,Z4863,Z1180,Z1180⟩,⟨Z1831,(R (R Z5970 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u62 Z2742 62),Z7490,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z575,(R Z4156 u102 102),Z575,Z575⟩,⟨Z1354,Z5059,Z1354,Z1354⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6791 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7753 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7781 u64 64),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),Z4170,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1359,(R Z5064 u102 102),Z1359,Z1359⟩,⟨(R u120 Z2073 120),Z6799,(R u120 Z2073 120),(R u120 Z2073 120)⟩⟩,⟨⟨Z146,Z3467,Z146,Z146⟩,⟨Z923,Z4422,Z923,Z923⟩,⟨(R Z1461 u124 124),Z5235,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2275,(R (R Z7073 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z287,Z3694,Z287,Z287⟩,⟨Z1035,Z4754,Z1035,Z1035⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5476 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,⟨(R Z1198 u119 119),Z4908,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,⟨(R u120 Z2764 120),(R Z7505 u24 24),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z616 u80 80),Z4212,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨(R u106 Z2176 106),Z6833,(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨Z174,Z3527,Z174,Z174⟩,⟨Z959,Z4472,Z959,Z959⟩,⟨(R u93 Z1486 93),Z5271,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3764,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1083 93),Z4778,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4050,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u120 Z1242 120),Z4939,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1855,(R (R Z6305 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u120 Z2884 120),Z7579,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z720 u80 80),(R Z4278 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2199,(R (R Z6902 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z190,Z3578,Z190,Z190⟩,⟨Z989,Z4531,Z989,Z989⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5352,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z354,Z3818,Z354,Z354⟩,⟨Z1128,(R Z4804 u102 102),Z1128,Z1128⟩,⟨(R Z1761 u102 102),(R Z5608 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2590 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z536,Z4083,Z536,Z536⟩,⟨(R u93 Z1299 93),Z4969,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z1917 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7645 u24 24),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4350,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1429 60),Z5203,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2240 u111 111),(R Z6959 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z255,Z3639,Z255,Z255⟩,⟨Z1018,(R Z4604 u102 102),Z1018,Z1018⟩,⟨(R u29 Z1565 29),Z5431,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z400 u80 80),Z3873,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1160,Z4838,Z1160,Z1160⟩,⟨Z1820,(R Z5708 u102 102),Z1820,Z1820⟩,⟨(R u120 Z2666 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨Z1342,(R Z5003 u102 102),Z1342,Z1342⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R Z6780 u16 16) u80 80),(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,⟨(R u60 Z3054 60),(R Z7711 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R Z7811 u64 64),(R u65 Z19 65)⟩,⟨Z594,Z4194,Z594,Z594⟩,⟨Z1369,Z5074,Z1369,Z1369⟩,⟨(R u45 Z2096 45),Z6807,(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z929,Z4428,Z929,Z929⟩,⟨(R Z1465 u124 124),Z5241,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u106 Z2283 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R Z296 u102 102),Z3722,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1039,Z4758,Z1039,Z1039⟩,⟨Z1639,Z5511,Z1639,Z1639⟩,⟨(R u113 Z2521 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3999,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1229,Z4916,Z1229,Z1229⟩,⟨Z1840,Z6062,Z1840,Z1840⟩,⟨(R (R Z2809 u56 56) u63 63),Z7516,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4217 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1395,Z5109,Z1395,Z1395⟩,⟨(R u106 Z2180 106),Z6841,(R u106 Z2180 106),(R u106 Z2180 106)⟩⟩,⟨⟨Z178,Z3533,Z178,Z178⟩,⟨Z968,Z4495,Z968,Z968⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R (R Z7199 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨Z1105,Z4786,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5553 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4055,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u120 Z1247 120),Z4946,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1861,(R (R Z6314 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u120 (R Z2888 u119 119) 120),(R Z7587 u64 64),(R u120 (R Z2888 u119 119) 120),(R u120 (R Z2888 u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z745 u16 16),Z4314,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1417 60),(R Z5148 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨Z997,Z4536,Z997,Z997⟩,⟨(R u93 Z1527 93),Z5367,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),(R Z7352 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3823,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1134,Z4814,Z1134,Z1134⟩,⟨(R Z1788 u39 39),(R Z5620 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,Z4099,Z543,Z543⟩,⟨Z1316,Z4979,Z1316,Z1316⟩,⟨Z1940,(R Z6398 u64 64),Z1940,Z1940⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7667 u24 24),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1433 60),Z5211,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2248 60),(R Z6991 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z261,Z3645,Z261,Z261⟩,⟨Z1022,Z4736,Z1022,Z1022⟩,⟨(R u93 Z1582 93),Z5438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3877,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1169 u24 24),Z4844,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1824,(R Z5720 u102 102),Z1824,Z1824⟩,⟨(R Z2678 u124 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,⟨Z1347,Z5015,Z1347,Z1347⟩,⟨Z2043,(R (R Z6784 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u60 Z3061 60),Z7735,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u120 Z3298 120) 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z605,Z4199,Z605,Z605⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨(R u109 Z2121 109),(R Z6818 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z933,Z4446,Z933,Z933⟩,⟨(R u29 Z1471 29),(R Z5249 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z300,Z3741,Z300,Z300⟩,⟨(R u29 Z1044 29),Z4768,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1647,Z5521,Z1647,Z1647⟩,⟨(R u49 Z2525 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,⟨(R u120 Z1234 120),Z4924,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1847,(R Z6086 u119 119),Z1847,Z1847⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7567 u24 24),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4231,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,(R Z5118 u102 102),Z1404,Z1404⟩,⟨(R u106 Z2184 106),Z6849,(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨Z182,Z3560,Z182,Z182⟩,⟨Z972,Z4515,Z972,Z972⟩,⟨(R (R u93 Z1499 93) u125 125),Z5322,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7251,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1118 u24 24),(R Z4790 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1733 u42 42),Z5588,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2557 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z4066,Z518,Z518⟩,⟨(R u29 Z1266 29),Z4954,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1865,(R (R Z6326 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u120 Z2892 120),(R Z7633 u24 24),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨Z87,Z3397,Z87,Z87⟩,⟨Z750,Z4323,Z750,Z750⟩,⟨Z1421,Z5178,Z1421,Z1421⟩,⟨Z2217,(R (R Z6938 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,Z4571,Z1004,Z1004⟩,⟨(R u93 Z1532 93),Z5377,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7400 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1140,Z4820,Z1140,Z1140⟩,⟨(R u103 Z1797 103),Z5657,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2626 u119 119),(R (R (R Z7470 u16 16) u80 80) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,⟨Z1323,Z4985,Z1323,Z1323⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,⟨(R u60 Z3008 60),(R Z7676 u24 24),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z904,Z4381,Z904,Z904⟩,⟨Z1444,Z5217,Z1444,Z1444⟩,⟨(R u60 Z2252 60),Z7017,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z267,Z3654,Z267,Z267⟩,⟨Z1026,Z4740,Z1026,Z1026⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5449,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2508 113),(R (R (R Z7419 u16 16) u80 80) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3923,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1175,Z4854,Z1175,Z1175⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z4152,Z569,Z569⟩,⟨Z1351,Z5042,Z1351,Z1351⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6788 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3068 60),(R Z7747 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z612 u80 80),Z4206,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1385,(R Z5093 u102 102),Z1385,Z1385⟩,⟨(R u106 Z2170 106),(R Z6822 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩⟩,⟨⟨Z166,Z3508,Z166,Z166⟩,⟨Z943,Z4451,Z943,Z943⟩,⟨(R u29 Z1477 29),(R Z5259 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7173 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z324 u39 39),Z3760,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1070 93),Z4772,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1656 u80 80),Z5527,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,⟨Z1238,(R Z4928 u102 102),Z1238,Z1238⟩,⟨Z1851,(R (R Z6294 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u120 Z2880 120),(R Z7572 u24 24),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z695 u16 16),Z4258,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨(R u106 Z2188 106),Z6857,(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨Z186,Z3566,Z186,Z186⟩,⟨Z984,(R Z4519 u102 102),Z984,Z984⟩,⟨(R u29 Z1503 29),Z5335,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3810,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1122,Z4800,Z1122,Z1122⟩,⟨(R Z1737 u42 42),Z5598,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1870,(R (R Z6338 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2934 113),(R Z7637 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4334 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1425,Z5196,Z1425,Z1425⟩,⟨Z2235,(R (R (R Z6942 u16 16) u80 80) u119 119),Z2235,Z2235⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨(R Z1014 u24 24),(R Z4599 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u29 Z1554 29),Z5420,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,(R (R Z7406 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1145,Z4828,Z1145,Z1145⟩,⟨(R u103 Z1809 103),Z5667,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2648 60),(R (R Z7474 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z555,Z4132,Z555,Z555⟩,⟨Z1335,(R Z4993 u102 102),Z1335,Z1335⟩,⟨(R u103 Z2016 103),Z6737,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3042 127),(R Z7696 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,Z4397,Z908,Z908⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨(R u60 Z2262 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1031,Z4746,Z1031,Z1031⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,⟨Z1186,(R Z4870 u102 102),Z1186,Z1186⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,⟨(R u62 Z2743 62),Z7494,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z579,Z4166,Z579,Z579⟩,⟨Z1355,Z5060,Z1355,Z1355⟩,⟨(R u103 Z2063 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7769,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u62 (R Z3183 u61 61) 62),Z7797,(R u1 Z11 1)⟩,⟨(R Z590 u16 16),Z4171,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1360,Z5067,Z1360,Z1360⟩,⟨(R u120 Z2075 120),Z6800,(R u120 Z2075 120),(R u120 Z2075 120)⟩⟩,⟨⟨Z147,Z3488,Z147,Z147⟩,⟨Z924,Z4423,Z924,Z924⟩,⟨(R Z1462 u124 124),Z5236,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,(R (R Z7074 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,⟨Z1036,Z4755,Z1036,Z1036⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,⟨(R Z1199 u119 119),Z4909,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1837,(R (R Z6042 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u120 Z2773 120),(R Z7506 u24 24),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z617 u80 80),Z4214,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1392,Z5104,Z1392,Z1392⟩,⟨(R u106 Z2177 106),(R Z6838 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨Z175,Z3528,Z175,Z175⟩,⟨Z960,(R Z4478 u102 102),Z960,Z960⟩,⟨(R u93 Z1487 93),Z5272,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨Z1091,Z4779,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,Z4051,Z502,Z502⟩,⟨(R u120 Z1243 120),Z4940,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1857,(R (R Z6306 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u120 Z2885 120),Z7582,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z721 u80 80),Z4290,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1414,(R Z5139 u102 102),Z1414,Z1414⟩,⟨Z2204,Z6907,Z2204,Z2204⟩⟩,⟨⟨Z191,Z3589,Z191,Z191⟩,⟨Z991,Z4533,Z991,Z991⟩,⟨(R u29 Z1508 29),Z5358,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R Z7305 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z357,Z3820,Z357,Z357⟩,⟨Z1131,Z4807,Z1131,Z1131⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z539,Z4084,Z539,Z539⟩,⟨Z1304,(R Z4970 u102 102),Z1304,Z1304⟩,⟨Z1934,Z6362,Z1934,Z1934⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7660 u24 24),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3433,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4351,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1430,Z5208,Z1430,Z1430⟩,⟨(R Z2241 u111 111),(R Z6971 u24 24),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z256,Z3641,Z256,Z256⟩,⟨Z1019,Z4674,Z1019,Z1019⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R Z401 u80 80),Z3874,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1161,Z4839,Z1161,Z1161⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u120 Z2667 120),(R (R (R Z7479 u16 16) u80 80) u119 119),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z561,Z4142,Z561,Z561⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u60 Z3055 60),(R Z7726 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7822 u64 64),(R u65 Z20 65)⟩,⟨Z599,Z4195,Z599,Z599⟩,⟨Z1370,Z5078,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6811,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z159,Z3496,Z159,Z159⟩,⟨Z930,(R Z4433 u102 102),Z930,Z930⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),(R (R (R Z7078 u16 16) u80 80) u119 119),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1040,(R Z4759 u102 102),Z1040,Z1040⟩,⟨Z1641,(R Z5512 u102 102),Z1641,Z1641⟩,⟨Z2522,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,⟨Z1230,Z4921,Z1230,Z1230⟩,⟨Z1844,Z6070,Z1844,Z1844⟩,⟨(R (R Z2810 u39 39) u56 56),Z7519,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4218 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,Z5110,Z1396,Z1396⟩,⟨(R u106 Z2181 106),Z6842,(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨Z179,Z3536,Z179,Z179⟩,⟨Z969,Z4496,Z969,Z969⟩,⟨(R u93 Z1493 93),Z5314,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3773,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1114,Z4787,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5554 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,⟨Z1248,Z4947,Z1248,Z1248⟩,⟨Z1862,(R (R Z6318 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u120 (R Z2889 u119 119) 120),Z7606,(R u120 (R Z2889 u119 119) 120),(R u120 (R Z2889 u119 119) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),Z4317,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1418,Z5152,Z1418,Z1418⟩,⟨Z2212,(R (R Z6935 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,(R Z4556 u102 102),Z998,Z998⟩,⟨(R u93 Z1528 93),Z5368,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),(R Z7376 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3824,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1135,Z4815,Z1135,Z1135⟩,⟨Z1789,Z5638,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,⟨Z1317,Z4980,Z1317,Z1317⟩,⟨Z1943,(R Z6402 u24 24),Z1943,Z1943⟩,⟨Z2999,(R Z7668 u24 24),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4374,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1440,Z5212,Z1440,Z1440⟩,⟨Z2249,Z6994,Z2249,Z2249⟩⟩,⟨⟨Z262,Z3647,Z262,Z262⟩,⟨Z1023,Z4737,Z1023,Z1023⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5443,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3878,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1170 u24 24),Z4849,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨Z2681,(R (R (R Z7484 u16 16) u80 80) u119 119),Z2681,Z2681⟩⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,⟨Z1348,Z5016,Z1348,Z1348⟩,⟨Z2045,(R (R Z6785 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u60 Z3062 60),(R Z7740 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u120 Z3299 120) 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z606,Z4201,Z606,Z606⟩,⟨Z1382,Z5088,Z1382,Z1382⟩,⟨(R u109 Z2122 109),(R Z6819 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z163,Z3503,Z163,Z163⟩,⟨Z934,Z4447,Z934,Z934⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z7105,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z302,Z3756,Z302,Z302⟩,⟨(R u29 Z1056 29),Z4769,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1650,Z5522,Z1650,Z1650⟩,⟨(R u49 Z2526 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4012,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1235,Z4925,Z1235,Z1235⟩,⟨Z1848,(R (R Z6110 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u120 Z2877 120),(R Z7568 u24 24),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z671,Z4234,Z671,Z671⟩,⟨Z1406,Z5121,Z1406,Z1406⟩,⟨(R u106 Z2185 106),Z6850,(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨Z183,Z3561,Z183,Z183⟩,⟨Z979,Z4516,Z979,Z979⟩,⟨Z1500,Z5327,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z7253 u119 119),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3795,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1119 u24 24),Z4793,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1734 u42 42),(R Z5589 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2558 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,⟨(R u29 Z1267 29),Z4955,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1866,(R (R Z6330 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2902 49),(R Z7634 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z88,Z88⟩,⟨(R Z771 u80 80),Z4326,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1422 60),Z5193,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2223,(R (R Z6939 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,Z4572,Z1005,Z1005⟩,⟨(R u93 Z1534 93),(R Z5385 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7403 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨(R u103 Z1798 103),Z5658,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R (R Z7471 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,⟨Z1327,Z4986,Z1327,Z1327⟩,⟨(R u103 Z2004 103),Z6654,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z3009 60),(R (R Z7686 u24 24) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z905,Z4382,Z905,Z905⟩,⟨Z1445,Z5222,Z1445,Z1445⟩,⟨(R u60 Z2259 60),(R (R Z7038 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z270,Z3656,Z270,Z270⟩,⟨Z1027,Z4741,Z1027,Z1027⟩,⟨(R u93 Z1593 93),Z5454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1177,(R Z4859 u102 102),Z1177,Z1177⟩,⟨Z1829,(R Z5802 u102 102),Z1829,Z1829⟩,⟨(R (R Z2731 u119 119) u125 125),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z573,(R Z4154 u102 102),Z573,Z573⟩,⟨Z1352,Z5057,Z1352,Z1352⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z6789 u16 16) u80 80) u119 119),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3072 60),Z7748,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z4207,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1388,Z5096,Z1388,Z1388⟩,⟨(R u106 Z2171 106),(R Z6823 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z167,Z3512,Z167,Z167⟩,⟨Z953,Z4452,Z953,Z953⟩,⟨(R (R u29 Z1483 29) u61 61),Z5262,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3761,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1076 93),Z4773,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1657 u80 80),Z5532,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4030,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1239,Z4931,Z1239,Z1239⟩,⟨Z1852,(R (R Z6298 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u120 Z2881 120),(R (R Z7574 u24 24) u119 119),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z714,Z4262,Z714,Z714⟩,⟨Z1410,(R Z5129 u102 102),Z1410,Z1410⟩,⟨Z2189,Z6863,Z2189,Z2189⟩⟩,⟨⟨Z187,Z3572,Z187,Z187⟩,⟨Z985,(R Z4520 u102 102),Z985,Z985⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5340,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3811,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1124,Z4801,Z1124,Z1124⟩,⟨(R u106 Z1752 106),(R Z5599 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2579 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,⟨(R u93 Z1287 93),Z4966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1871,(R (R Z6341 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2942 u125 125),(R Z7638 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z830,(R Z4336 u102 102),Z830,Z830⟩,⟨(R u60 Z1426 60),Z5197,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2236 u111 111),(R (R Z6943 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨(R Z1015 u24 24),(R Z4601 u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1555 29),(R Z5422 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,(R (R (R Z7407 u16 16) u80 80) u119 119),Z2478,Z2478⟩⟩,⟨⟨Z392,Z3864,Z392,Z392⟩,⟨Z1146,(R Z4829 u102 102),Z1146,Z1146⟩,⟨Z1815,(R Z5674 u102 102),Z1815,Z1815⟩,⟨(R Z2651 u56 56),(R (R (R Z7475 u16 16) u80 80) u119 119),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,⟨Z1336,Z4996,Z1336,Z1336⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R Z6749 u16 16) u80 80),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨(R u127 Z3043 127),Z7705,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4399,Z920,Z920⟩,⟨Z1453,(R Z5226 u102 102),Z1453,Z1453⟩,⟨(R u106 Z2269 106),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z281,Z3689,Z281,Z281⟩,⟨Z1032,Z4751,Z1032,Z1032⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5464 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,⟨Z1195,(R Z4871 u102 102),Z1195,Z1195⟩,⟨Z1833,Z5990,Z1833,Z1833⟩,⟨(R u62 Z2751 62),Z7495,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z580,Z4167,Z580,Z580⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6793,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7770,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41444 ok41444)
